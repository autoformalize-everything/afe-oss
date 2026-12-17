/* mutator_diff: the PNG mutator (ffi/png_mutator.c) against the oracle's own CRC.

   Input: any bytes. The first four, little-endian, are the `seed` the mutator is given (so the
   input is a datastream whose first bytes the seed shares: a corpus of PNG files gives the
   signature's seed, and the fuzzer varies it by changing them); the input is the datastream
   as it is. An input of fewer than 8 bytes, which has no chunk, is skipped, and so is one of more
   than 128 KiB (keeps each execution fast and the buffers small). `max_size` for
   png_mutate_idat is the input's size in one case in four, and 0 to 16383 bytes more
   otherwise, from a hash of the seed and the size.

   Two tests, each on its own copy of the input:

   1. png_mutate_fix_crcs(data, size) returns size, changes no byte but the CRC fields, and
      leaves in each the CRC that Png.Oracle.Chunk.crc32 (Png.Ffi.Unit.Mutator.chunks, the Lean
      side, which walks the chunks by itself) computes over the type and the data of every chunk
      that lies inside the data: all 12 + length bytes do, the length an unsigned 32-bit number
      (png-3.md §5.3), stopping at the first that does not.

   2. png_mutate_idat_report(data, size, max_size, seed, &report) on a buffer of exactly
      `max_size` bytes (png_mutate_idat's precondition, png_mutator.h:51-53: the buffer holds
      `max_size` bytes, and `size` of them are the datastream; it comes from
      png_mutator.c:442-447, where the result, up to `max_size` bytes, is copied into `data`,
      so ASan sees a write past a shorter buffer). The result is at most
      `max_size` bytes, and either the input unchanged (report.mutated is 0, and it is when
      the input has no IDAT chunk) or a datastream whose IDAT chunks all have the CRC the
      oracle computes, which are at the place of the first IDAT chunk of the input, whose
      other chunks are the input's, byte for byte and in order, followed by the input's last
      bytes (those that are not a chunk that lies inside), and whose IDAT data inflates (zlib,
      to the end of the stream, using all of the data, Adler-32 checked) to exactly the
      `report.filtered` bytes.

   The Lean side is given and returns ByteArrays (Png.Ffi.Unit.Bytes): png_mutator_lean_chunks
   takes the datastream and returns three words per chunk that lies inside, the offset, the
   length and the CRC. */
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
    lean_object *words; /* three words per chunk: offset, length, CRC */
    size_t count;
} chunk_list;

static chunk_list chunks_of(const uint8_t *data, size_t size)
{
    chunk_list c;

    c.words = png_mutator_lean_chunks(unit_bytes(data, size));
    c.count = unit_size(c.words) / 12;
    return c;
}

static size_t chunk_offset(const chunk_list *c, size_t i) { return unit_word(c->words, 3 * i); }
static size_t chunk_length(const chunk_list *c, size_t i) { return unit_word(c->words, 3 * i + 1); }
static uint32_t chunk_crc(const chunk_list *c, size_t i) { return unit_word(c->words, 3 * i + 2); }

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

static void fail(const char *what, const uint8_t *input, size_t size, const uint8_t *output,
                 size_t out_size)
{
    unit_show("input", input, size);
    if (output != NULL)
        unit_show("output", output, out_size);
    unit_fail(what);
}

static void test_fix_crcs(const uint8_t *input, size_t size)
{
    uint8_t *data = malloc(size);
    uint8_t *crc_field = calloc(size, 1);
    chunk_list c;

    memcpy(data, input, size);
    if (png_mutate_fix_crcs(data, size) != size)
        fail("mutator: png_mutate_fix_crcs returned another size", input, size, data, size);
    c = chunks_of(data, size);
    for (size_t i = 0; i < c.count; i++) {
        uint32_t want = chunk_crc(&c, i), have = stored_crc(data, &c, i);

        if (want != have) {
            fprintf(stderr, "chunk %zu at %zu: oracle crc32 %08x, written %08x\n", i,
                    chunk_offset(&c, i), want, have);
            fail("mutator: a chunk's CRC contradicts the oracle's crc32 after png_mutate_fix_crcs",
                 input, size, data, size);
        }
        memset(crc_field + chunk_offset(&c, i) + 8 + chunk_length(&c, i), 1, 4);
    }
    for (size_t i = 0; i < size; i++)
        if (!crc_field[i] && data[i] != input[i])
            fail("mutator: png_mutate_fix_crcs changed a byte that is not a CRC", input, size,
                 data, size);
    lean_dec(c.words);
    free(crc_field);
    free(data);
}

/* Inflates data[0..n) as one zlib stream, to its end, and compares with `want`. */
static void check_inflates(const uint8_t *idat, size_t n, const png_idat_report *rep,
                           const uint8_t *input, size_t size)
{
    z_stream z;
    uint8_t *out = malloc(rep->filtered_size + 1);
    int ret;

    memset(&z, 0, sizeof z);
    if (inflateInit(&z) != Z_OK)
        unit_fail("unit: inflateInit failed");
    z.next_in = (Bytef *)idat;
    z.avail_in = (uInt)n;
    z.next_out = out;
    z.avail_out = (uInt)rep->filtered_size + 1;
    ret = inflate(&z, Z_FINISH);
    if (ret != Z_STREAM_END || z.avail_in != 0) {
        fprintf(stderr, "inflate: return %d, input left %u\n", ret, z.avail_in);
        fail("mutator: the IDAT data does not inflate to the end of its zlib stream", input, size,
             idat, n);
    }
    if (!(z.total_out == rep->filtered_size &&
          (rep->filtered_size == 0 || memcmp(out, rep->filtered, rep->filtered_size) == 0))) {
        unit_show("inflated", out, z.total_out);
        unit_show("reported", rep->filtered, rep->filtered_size);
        fail("mutator: the IDAT data does not inflate to the mutated filtered bytes", input, size,
             idat, n);
    }
    inflateEnd(&z);
    free(out);
}

static void test_idat(const uint8_t *input, size_t size, unsigned seed)
{
    uint32_t h = (seed ^ (uint32_t)size * 40503u) * 2654435761u;
    h ^= h >> 15;
    h *= 2246822519u;
    h ^= h >> 13;
    size_t max_size = (h >> 30) == 0 ? size : size + (h >> 8) % 16384;
    uint8_t *data = malloc(max_size ? max_size : 1);
    uint8_t *idat = malloc(max_size ? max_size : 1);
    size_t n, idat_size = 0, first_in = 0;
    png_idat_report rep;
    chunk_list in, out;

    memcpy(data, input, size);
    n = png_mutate_idat_report(data, size, max_size, seed, &rep);
    in = chunks_of(input, size);
    if (n > max_size)
        fail("mutator: png_mutate_idat wrote more than max_size", input, size, data, max_size);
    for (size_t i = 0; i < in.count; i++)
        if (is_idat(input, &in, i)) {
            first_in = chunk_offset(&in, i);
            break;
        }
    if (!rep.mutated) {
        if (rep.filtered != NULL || rep.filtered_size != 0)
            fail("mutator: png_mutate_idat reports bytes for an unchanged input", input, size,
                 data, n);
        if (n != size || memcmp(data, input, size) != 0)
            fail("mutator: png_mutate_idat changed an input it reports unchanged", input, size,
                 data, n);
        goto done;
    }
    if (first_in == 0)
        fail("mutator: png_mutate_idat mutated an input without an IDAT chunk", input, size, data,
             n);
    out = chunks_of(data, n);
    /* Everything before the first IDAT chunk is the input's. */
    if (n < first_in || memcmp(data, input, first_in) != 0)
        fail("mutator: png_mutate_idat changed the bytes before the first IDAT chunk", input,
             size, data, n);
    /* The IDAT chunks: correct CRCs, in a run at first_in; the data in order. */
    for (size_t i = 0; i < out.count; i++) {
        if (!is_idat(data, &out, i))
            continue;
        if (chunk_crc(&out, i) != stored_crc(data, &out, i)) {
            fprintf(stderr, "chunk %zu at %zu: oracle crc32 %08x, written %08x\n", i,
                    chunk_offset(&out, i), chunk_crc(&out, i), stored_crc(data, &out, i));
            fail("mutator: an IDAT chunk's CRC contradicts the oracle's crc32 after "
                 "png_mutate_idat", input, size, data, n);
        }
        memcpy(idat + idat_size, data + chunk_offset(&out, i) + 8, chunk_length(&out, i));
        idat_size += chunk_length(&out, i);
    }
    /* The first chunk at first_in is an IDAT chunk. */
    {
        size_t at = 0;

        while (at < out.count && chunk_offset(&out, at) != first_in)
            at++;
        if (at == out.count || !is_idat(data, &out, at))
            fail("mutator: png_mutate_idat did not put its IDAT chunk at the first one's place",
                 input, size, data, n);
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
                       12 + chunk_length(&in, i)) != 0)
                fail("mutator: png_mutate_idat did not copy the other chunks as they are", input,
                     size, data, n);
            j++;
        }
        for (; j < out.count; j++)
            if (!is_idat(data, &out, j) && chunk_offset(&out, j) >= first_in)
                fail("mutator: png_mutate_idat wrote a chunk that is not the input's", input, size,
                     data, n);
    }
    if (n - chunks_end(&out) != size - chunks_end(&in) ||
        memcmp(data + chunks_end(&out), input + chunks_end(&in), size - chunks_end(&in)) != 0)
        fail("mutator: png_mutate_idat did not copy the bytes after the last chunk", input, size,
             data, n);
    check_inflates(idat, idat_size, &rep, input, size);
    lean_dec(out.words);
done:
    lean_dec(in.words);
    free(rep.filtered);
    free(idat);
    free(data);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Mutator);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    unsigned seed;

    if (size < 8 || size > ((size_t)1 << 17))
        return 0;
    seed = unit_u32(&in);
    test_fix_crcs(data, size);
    test_idat(data, size, seed);
    return 0;
}

/* What the harness's own fuzzing uses: the mutator under test. */
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    return png_custom_mutate(data, size, max_size, seed);
}
