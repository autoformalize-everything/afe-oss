/* mutator_diff: the PNG mutator (ffi/png_mutator.c) against the oracle's own CRC.

   Input: any bytes, none skipped. The first four, little-endian (a byte past the end reads as 0,
   unit.h), are the `seed` the mutator is given, and the whole input is the datastream as it is
   (so the datastream's first bytes are the seed: a corpus of PNG files gives the signature's
   seed, and the fuzzer varies it by changing them). `max_size` for png_mutate_idat is the
   input's size in one case in four, and 0 to 16383 bytes more otherwise, from a hash of the
   seed and the size. The fuzzer's own `-max_len` bounds the size of an input.

   Two tests, each on its own copy of the input:

   1. png_mutate_fix_crcs(data, size), and png_mutate_fix_crcs_in_steps(data, size, step) with a
      `step` of 1 to 16 bytes from the seed, both with `size` writable bytes (`png_mutator.c:75-77`).
      The stepped call gives zlib's crc32 a chunk in pieces. Each call returns `size` and writes
      only the CRC fields, using the CRC that Png.Oracle.Chunk.crc32
      (Png.Ffi.Unit.Mutator.chunks, the Lean side, which walks the chunks by itself) computes
      over the type and the data of every chunk that lies inside the data: all 12 + length
      bytes do, the length field read as an unsigned 32-bit number, stopping at the first that
      does not (png_mutator.h: the walk does not hold the length to the standard's 2^31 - 1).

   2. png_mutate_idat_report(data, size, max_size, seed, &report) on a buffer of exactly
      `max_size` writable bytes with the datastream in the first `size` bytes. The mutator
      reads the input in place (`png_mutator.c:465-481`) and copies the result back into the
      same buffer (`png_mutator.c:518-519`). The result is at most `max_size`
      bytes, and either the input unchanged (report.mutated is 0, and it is when the input has no
      IDAT chunk) or a datastream whose IDAT chunks all have the CRC the oracle computes, which
      are at the place of the first IDAT chunk of the input, whose other chunks are the input's,
      byte for byte and in order, followed by the input's last bytes (those that are not a chunk
      that lies inside), and whose IDAT data inflates (zlib, to the end of the stream, using all
      of the data, Adler-32 checked) to exactly the `report.filtered` bytes.

   LLVMFuzzerInitialize also runs test 2 on a 2048 by 2048 8-bit greyscale image of zeros with
   4,196,352 filtered bytes (`png-3.md §7.2`, `png-3.md §7.3`), with seeds 0 to 2 and 8 MiB of
   room. It requires mutation to succeed. A 1 by 1 image must keep its seeded IDAT split with
   extra room and use one chunk under a tight budget. A four-byte inflate window checks refills.

   The Lean side is given and returns ByteArrays (Png.Ffi.Unit.Bytes): png_mutator_lean_chunks
   takes the datastream and returns four words per complete chunk: the low and high words of
   the offset, then the length and the CRC. */
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

#include "png_mutator.h"
#include "unit.h"

extern lean_object *initialize_libpng_Png_Ffi_Unit_Mutator(uint8_t builtin);
extern lean_object *png_mutator_lean_chunks(lean_object *data);

/* What the Lean walk found in a datastream. */
typedef struct {
    lean_object *words; /* four words per chunk: offset (low, high), length, CRC */
    size_t count;
} chunk_list;

static chunk_list chunks_of(const uint8_t *data, size_t size)
{
    chunk_list c;

    c.words = png_mutator_lean_chunks(unit_bytes(data, size));
    c.count = unit_size(c.words) / 16;
    return c;
}

static size_t chunk_offset(const chunk_list *c, size_t i)
{
    uint64_t lo = unit_word(c->words, 4 * i), hi = unit_word(c->words, 4 * i + 1);

    return (size_t)((hi << 32) | lo);
}

static size_t chunk_length(const chunk_list *c, size_t i) { return unit_word(c->words, 4 * i + 2); }
static uint32_t chunk_crc(const chunk_list *c, size_t i) { return unit_word(c->words, 4 * i + 3); }

static uint32_t stored_crc(const uint8_t *data, const chunk_list *c, size_t i)
{
    const uint8_t *p = data + chunk_offset(c, i) + 8 + chunk_length(c, i);

    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static int is_idat(const uint8_t *data, const chunk_list *c, size_t i)
{
    return memcmp(data + chunk_offset(c, i) + 4, "IDAT", 4) == 0;
}

/* The end of the last chunk of `c`, 8 (the signature) if there is none. */
static size_t chunks_end(const chunk_list *c)
{
    return c->count == 0 ? 8 : chunk_offset(c, c->count - 1) + 12 + chunk_length(c, c->count - 1);
}

/* ---- test 1: png_mutate_fix_crcs ---- */

/* The details of a disagreement in test 1, then unit_fail. */
static void crcs_fail(const char *what, const char *call, const uint8_t *input, size_t size,
                      const uint8_t *data, size_t returned)
{
    fprintf(stderr, "%s: returned %zu, input size %zu\n", call, returned, size);
    unit_show("input", input, size);
    unit_show("output", data, size);
    unit_fail(what);
}

/* Runs `call` (png_mutate_fix_crcs, or the version in steps) on a copy of the input and checks
   its result against the oracle's CRCs. */
static void test_fix_crcs(const uint8_t *input, size_t size, size_t step)
{
    uint8_t *data = malloc(size ? size : 1);
    uint8_t *crc_field = calloc(size ? size : 1, 1);
    const char *call = step == 0 ? "png_mutate_fix_crcs" : "png_mutate_fix_crcs_in_steps";
    size_t returned;
    chunk_list c;

    if (size != 0)
        memcpy(data, input, size);
    returned = step == 0 ? png_mutate_fix_crcs(data, size)
                         : png_mutate_fix_crcs_in_steps(data, size, step);
    if (returned != size)
        crcs_fail("mutator: png_mutate_fix_crcs returned another size", call, input, size, data,
                  returned);
    c = chunks_of(data, size);
    for (size_t i = 0; i < c.count; i++) {
        uint32_t want = chunk_crc(&c, i), have = stored_crc(data, &c, i);

        if (want != have) {
            fprintf(stderr, "%s, step %zu: chunk %zu at %zu: oracle crc32 %08x, written %08x\n",
                    call, step, i, chunk_offset(&c, i), want, have);
            crcs_fail("mutator: a chunk's CRC contradicts the oracle's crc32 after "
                      "png_mutate_fix_crcs", call, input, size, data, returned);
        }
        memset(crc_field + chunk_offset(&c, i) + 8 + chunk_length(&c, i), 1, 4);
    }
    for (size_t i = 0; i < size; i++)
        if (!crc_field[i] && data[i] != input[i]) {
            fprintf(stderr, "%s: byte %zu: input %02x, output %02x\n", call, i, input[i],
                    data[i]);
            crcs_fail("mutator: png_mutate_fix_crcs changed a byte that is not a CRC", call,
                      input, size, data, returned);
        }
    lean_dec(c.words);
    free(crc_field);
    free(data);
}

/* ---- test 2: png_mutate_idat ---- */

/* One run of png_mutate_idat_report: what it was given and what it gave. */
typedef struct {
    const uint8_t *input;
    size_t size, max_size;
    unsigned seed;
    const uint8_t *data; /* the max_size bytes of the buffer */
    size_t returned;
    png_idat_report rep;
} idat_run;

/* The details of a disagreement in test 2 (the call, its result and its report), then
   unit_fail. */
static void idat_fail(const idat_run *t, const char *what)
{
    fprintf(stderr, "png_mutate_idat_report: seed %u, size %zu, max_size %zu: returned %zu\n",
            t->seed, t->size, t->max_size, t->returned);
    fprintf(stderr, "report: mutated %d, filtered %s, filtered_size %zu\n", t->rep.mutated,
            t->rep.filtered == NULL ? "NULL" : "set", t->rep.filtered_size);
    unit_show("input", t->input, t->size);
    unit_show("output", t->data, t->returned < t->max_size ? t->returned : t->max_size);
    if (t->rep.filtered != NULL)
        unit_show("reported filtered bytes", t->rep.filtered, t->rep.filtered_size);
    unit_fail(what);
}

/* Inflates idat[0..n) to the end and compares with the reported bytes. A small `window`
   exercises the same refill logic as the uInt limit on large streams. */
static void check_inflates(const idat_run *t, const uint8_t *idat, size_t n, uInt window)
{
    size_t want = t->rep.filtered_size, used = 0, have = 0;
    uint8_t *out = malloc(want + 1);
    z_stream z;
    int ret;

    memset(&z, 0, sizeof z);
    if (inflateInit(&z) != Z_OK)
        unit_fail("unit: inflateInit failed");
    z.next_in = (Bytef *)idat;
    z.next_out = out;
    do {
        size_t in_left = n - used;
        size_t out_left = want + 1 - have;

        if (z.avail_in == 0)
            z.avail_in = (uInt)(in_left < window ? in_left : window);
        if (z.avail_out == 0)
            z.avail_out = (uInt)(out_left < window ? out_left : window);
        ret = inflate(&z, Z_NO_FLUSH);
        used = (size_t)(z.next_in - idat);
        have = (size_t)(z.next_out - out);
    } while (ret == Z_OK && have <= want && (z.avail_out == 0 || (z.avail_in == 0 && used < n)));
    if (ret != Z_STREAM_END || used != n) {
        fprintf(stderr, "inflate: return %d, %zu of %zu bytes used, %zu bytes out\n", ret,
                used, n, have);
        unit_show("IDAT data", idat, n);
        idat_fail(t, "mutator: the IDAT data does not inflate to the end of its zlib stream");
    }
    if (have != want || (want != 0 && memcmp(out, t->rep.filtered, want) != 0)) {
        if (have != want) {
            fprintf(stderr, "inflated length: %zu\nreported length: %zu\n", have, want);
        } else {
            size_t i = 0;

            while (out[i] == t->rep.filtered[i])
                i++;
            fprintf(stderr, "inflated byte at %zu: %02x\nreported byte at %zu: %02x\n",
                    i, out[i], i, t->rep.filtered[i]);
        }
        unit_show("inflated", out, have);
        idat_fail(t, "mutator: the IDAT data does not inflate to the mutated filtered bytes");
    }
    inflateEnd(&z);
    free(out);
}

/* Test 2 on the input with `max_size`; returns the number of replacement IDAT chunks. */
static size_t test_idat(const uint8_t *input, size_t size, unsigned seed, size_t max_size,
                        uInt window)
{
    uint8_t *data = malloc(max_size ? max_size : 1);
    uint8_t *idat = malloc(max_size ? max_size : 1);
    size_t idat_size = 0, idat_count = 0, first_in = 0;
    idat_run t;
    chunk_list in, out;

    if (size != 0)
        memcpy(data, input, size);
    t.input = input;
    t.size = size;
    t.max_size = max_size;
    t.seed = seed;
    t.data = data;
    t.returned = png_mutate_idat_report(data, size, max_size, seed, &t.rep);
    if (t.returned > max_size)
        idat_fail(&t, "mutator: png_mutate_idat wrote more than max_size");
    in = chunks_of(input, size);
    for (size_t i = 0; i < in.count; i++)
        if (is_idat(input, &in, i)) {
            first_in = chunk_offset(&in, i);
            break;
        }
    if (!t.rep.mutated) {
        if (t.rep.filtered != NULL || t.rep.filtered_size != 0)
            idat_fail(&t, "mutator: png_mutate_idat reports bytes for an unchanged input");
        if (t.returned != size || (size != 0 && memcmp(data, input, size) != 0))
            idat_fail(&t, "mutator: png_mutate_idat changed an input it reports unchanged");
        goto done;
    }
    if (first_in == 0)
        idat_fail(&t, "mutator: png_mutate_idat mutated an input without an IDAT chunk");
    out = chunks_of(data, t.returned);
    /* Everything before the first IDAT chunk is the input's. */
    if (t.returned < first_in || memcmp(data, input, first_in) != 0)
        idat_fail(&t, "mutator: png_mutate_idat changed the bytes before the first IDAT chunk");
    /* The IDAT chunks: correct CRCs; their data in order. */
    for (size_t i = 0; i < out.count; i++) {
        if (!is_idat(data, &out, i))
            continue;
        if (chunk_crc(&out, i) != stored_crc(data, &out, i)) {
            fprintf(stderr, "chunk %zu at %zu: oracle crc32 %08x, written %08x\n", i,
                    chunk_offset(&out, i), chunk_crc(&out, i), stored_crc(data, &out, i));
            idat_fail(&t, "mutator: an IDAT chunk's CRC contradicts the oracle's crc32 after "
                          "png_mutate_idat");
        }
        memcpy(idat + idat_size, data + chunk_offset(&out, i) + 8, chunk_length(&out, i));
        idat_size += chunk_length(&out, i);
        idat_count++;
    }
    /* The first chunk at first_in is an IDAT chunk. */
    {
        size_t at = 0;

        while (at < out.count && chunk_offset(&out, at) != first_in)
            at++;
        if (at == out.count || !is_idat(data, &out, at))
            idat_fail(&t, "mutator: png_mutate_idat did not put its IDAT chunk at the first "
                          "one's place");
    }
    /* The other chunks from there on, byte for byte and in order, and no others. */
    {
        size_t j = 0;

        for (size_t i = 0; i < in.count; i++) {
            if (is_idat(input, &in, i) || chunk_offset(&in, i) < first_in)
                continue;
            while (j < out.count && (is_idat(data, &out, j) || chunk_offset(&out, j) < first_in))
                j++;
            if (j == out.count || chunk_length(&out, j) != chunk_length(&in, i) ||
                memcmp(data + chunk_offset(&out, j), input + chunk_offset(&in, i),
                       12 + chunk_length(&in, i)) != 0) {
                fprintf(stderr, "input chunk %zu at %zu has no copy\n", i, chunk_offset(&in, i));
                idat_fail(&t, "mutator: png_mutate_idat did not copy the other chunks as they "
                              "are");
            }
            j++;
        }
        for (; j < out.count; j++)
            if (!is_idat(data, &out, j) && chunk_offset(&out, j) >= first_in) {
                fprintf(stderr, "output chunk %zu at %zu is not the input's\n", j,
                        chunk_offset(&out, j));
                idat_fail(&t, "mutator: png_mutate_idat wrote a chunk that is not the input's");
            }
    }
    if (t.returned - chunks_end(&out) != size - chunks_end(&in) ||
        memcmp(data + chunks_end(&out), input + chunks_end(&in), size - chunks_end(&in)) != 0) {
        fprintf(stderr, "last bytes: input from %zu, output from %zu\n", chunks_end(&in),
                chunks_end(&out));
        idat_fail(&t, "mutator: png_mutate_idat did not copy the bytes after the last chunk");
    }
    check_inflates(&t, idat, idat_size, window);
    lean_dec(out.words);
done:
    lean_dec(in.words);
    free(t.rep.filtered);
    free(idat);
    free(data);
    return idat_count;
}

/* ---- the regression checks of LLVMFuzzerInitialize ---- */

/* Appends a chunk of `type` holding `data[0..n)`, with zlib's CRC, at `out`; returns its end. */
static uint8_t *put_chunk(uint8_t *out, const char *type, const uint8_t *data, size_t n)
{
    uLong crc = crc32(0L, Z_NULL, 0);

    out[0] = (uint8_t)(n >> 24);
    out[1] = (uint8_t)(n >> 16);
    out[2] = (uint8_t)(n >> 8);
    out[3] = (uint8_t)n;
    memcpy(out + 4, type, 4);
    if (n != 0)
        memcpy(out + 8, data, n);
    crc = crc32(crc, out + 4, (uInt)(4 + n));
    out[8 + n] = (uint8_t)(crc >> 24);
    out[9 + n] = (uint8_t)(crc >> 16);
    out[10 + n] = (uint8_t)(crc >> 8);
    out[11 + n] = (uint8_t)crc;
    return out + 12 + n;
}

/* A 1 by 1 greyscale PNG whose stored IDAT stream expands to two zero bytes. Seed 19 splits
   the replacement into six chunks with room, and fits in the original 70 bytes with one. */
static void check_split_budget(void)
{
    static const uint8_t sig[8] = {137, 80, 78, 71, 13, 10, 26, 10};
    static const uint8_t ihdr[13] = {0, 0, 0, 1, 0, 0, 0, 1, 8, 0, 0, 0, 0};
    static const uint8_t packed[] = {0x78, 1, 1, 2, 0, 0xfd, 0xff, 0, 0, 0, 2, 0, 1};
    uint8_t png[8 + 12 + sizeof ihdr + 12 + sizeof packed + 12];
    uint8_t *end;
    size_t roomy, tight;

    memcpy(png, sig, sizeof sig);
    end = put_chunk(png + sizeof sig, "IHDR", ihdr, sizeof ihdr);
    end = put_chunk(end, "IDAT", packed, sizeof packed);
    put_chunk(end, "IEND", NULL, 0);
    roomy = test_idat(png, sizeof png, 19, sizeof png + 64, UINT_MAX);
    tight = test_idat(png, sizeof png, 19, sizeof png, 4);
    if (roomy != 6 || tight != 1) {
        fprintf(stderr, "roomy IDAT count: %zu, expected 6\ntight IDAT count: %zu, expected 1\n",
                roomy, tight);
        unit_fail("mutator: png_mutate_idat did not fit its split to the buffer");
    }
}

/* A 2048 by 2048 8-bit greyscale PNG of zeros, its IDAT data deflated at level 9: a few KiB
   that inflate to 2048 rows of a filter byte and 2048 samples. Then test 2 on it, which must
   mutate it. */
static void check_large_image(void)
{
    static const uint8_t sig[8] = {137, 80, 78, 71, 13, 10, 26, 10};
    static const uint8_t ihdr[13] = {0, 0, 8, 0, 0, 0, 8, 0, 8, 0, 0, 0, 0};
    size_t filtered_size = (size_t)2048 * 2049;
    uint8_t *filtered = calloc(filtered_size, 1);
    uLongf packed_size = compressBound((uLong)filtered_size);
    uint8_t *packed = malloc(packed_size), *png, *end;

    if (filtered == NULL || packed == NULL ||
        compress2(packed, &packed_size, filtered, (uLong)filtered_size, 9) != Z_OK)
        unit_fail("unit: could not build the large image");
    png = malloc(8 + 12 + 13 + 12 + packed_size + 12);
    memcpy(png, sig, 8);
    end = put_chunk(png + 8, "IHDR", ihdr, 13);
    end = put_chunk(end, "IDAT", packed, packed_size);
    end = put_chunk(end, "IEND", NULL, 0);
    for (unsigned seed = 0; seed < 3; seed++)
        if (!test_idat(png, (size_t)(end - png), seed, (size_t)8 << 20, UINT_MAX)) {
            fprintf(stderr, "seed %u: a %zu-byte PNG whose IDAT data inflates to %zu bytes\n",
                    seed, (size_t)(end - png), filtered_size);
            unit_fail("mutator: png_mutate_idat left an image with a valid IDAT stream "
                      "unchanged");
        }
    free(png);
    free(packed);
    free(filtered);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Mutator);
    check_split_budget();
    check_large_image();
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    unsigned seed = unit_u32(&in);
    uint32_t h = (seed ^ (uint32_t)size * 40503u) * 2654435761u;

    h ^= h >> 15;
    h *= 2246822519u;
    h ^= h >> 13;
    test_fix_crcs(data, size, 0);
    test_fix_crcs(data, size, 1 + seed % 16);
    test_idat(data, size, seed, (h >> 30) == 0 ? size : size + (h >> 8) % 16384, UINT_MAX);
    return 0;
}

/* What the harness's own fuzzing uses: the mutator under test. */
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    return png_custom_mutate(data, size, max_size, seed);
}
