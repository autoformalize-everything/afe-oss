/* The structure-aware PNG mutator: see png_mutator.h for what each function does and the layout
   it works on (`png-3.md §5.3` for the chunks, `png-3.md §5.5` for their CRC). */
#include "png_mutator.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

#define SIGNATURE_SIZE 8
#define CHUNK_OVERHEAD 12 /* length, type, CRC */
/* The largest chunk length the standard allows, 2^31 - 1 (`png-3.md §5.3`); the IDAT chunks
   png_mutate_idat writes are no longer. */
#define CHUNK_MAX ((size_t)0x7fffffff)
/* The most bytes one zlib call is given: its counts are uInt. */
#define ZLIB_MAX ((size_t)UINT_MAX)

static uint32_t get_u32(const uint8_t *p)
{
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | (uint32_t)p[3];
}

static void put_u32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

static size_t min_size(size_t a, size_t b)
{
    return a < b ? a : b;
}

/* Whether a chunk starts at `pos` and lies inside `data[0..size)`: all of its 12 + length
   bytes do, the length being the 4-byte field read as an unsigned 32-bit number. Sets
   `*length`. */
static int chunk_inside(const uint8_t *data, size_t size, size_t pos, size_t *length)
{
    if (pos > size || size - pos < CHUNK_OVERHEAD)
        return 0;
    *length = get_u32(data + pos);
    return *length <= size - pos - CHUNK_OVERHEAD;
}

/* zlib's crc32 of `crc` continued over `p[0..n)`, at most `step` bytes a call (0 or more than
   a uInt holds: as many as a uInt holds), the loop of libpng's own `png_calculate_crc`
   (`png.c:174-195`). */
static uint32_t crc_update(uint32_t crc, const uint8_t *p, size_t n, size_t step)
{
    if (step == 0 || step > ZLIB_MAX)
        step = ZLIB_MAX;
    while (n != 0) {
        size_t piece = min_size(n, step);

        crc = (uint32_t)crc32(crc, p, (uInt)piece);
        p += piece;
        n -= piece;
    }
    return crc;
}

/* The CRC of a chunk: zlib's crc32 over the 4 bytes of the type and the `length` of the data
   that follow the length field at `pos`. */
static uint32_t chunk_crc(const uint8_t *data, size_t pos, size_t length, size_t step)
{
    return crc_update((uint32_t)crc32(0L, Z_NULL, 0), data + pos + 4, 4 + length, step);
}

size_t png_mutate_fix_crcs_in_steps(uint8_t *data, size_t size, size_t step)
{
    size_t pos = SIGNATURE_SIZE, length;

    while (chunk_inside(data, size, pos, &length)) {
        put_u32(data + pos + 8 + length, chunk_crc(data, pos, length, step));
        pos += CHUNK_OVERHEAD + length;
    }
    return size;
}

size_t png_mutate_fix_crcs(uint8_t *data, size_t size)
{
    return png_mutate_fix_crcs_in_steps(data, size, 0);
}

/* ---- the seeded choices: splitmix64 ---- */

typedef struct {
    uint64_t state;
} rng;

static uint64_t rng_next(rng *r)
{
    uint64_t z = (r->state += 0x9e3779b97f4a7c15ull);

    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

/* A number below `n` (n > 0). */
static size_t rng_below(rng *r, size_t n)
{
    return (size_t)(rng_next(r) % n);
}

/* ---- a growable byte buffer: it grows as far as memory allows ---- */

typedef struct {
    uint8_t *p;
    size_t n, cap;
} buf;

static int buf_reserve(buf *b, size_t extra)
{
    size_t want = b->n + extra;
    uint8_t *q;

    if (want < b->n)
        return 0;
    if (want <= b->cap)
        return 1;
    if (b->cap <= SIZE_MAX / 2 && b->cap * 2 > want)
        want = b->cap * 2;
    q = realloc(b->p, want ? want : 1);
    if (q == NULL)
        return 0;
    b->p = q;
    b->cap = want;
    return 1;
}

static int buf_append(buf *b, const void *src, size_t n)
{
    if (!buf_reserve(b, n))
        return 0;
    if (n != 0)
        memcpy(b->p + b->n, src, n);
    b->n += n;
    return 1;
}

/* ---- where the mutations aim: the rows the IHDR suggests ---- */

/* The fields of the first IHDR chunk that lies inside the input with at least 13 bytes of data,
   read where `png-3.md §11.2.1` puts them; `seen` is 0 when there is none. Nothing else is
   checked: the length may be more than 13 (the default progressive reader requires exactly
   13, `pngpread.c:242-243`), and the fields may be any values. */
typedef struct {
    int seen;
    uint32_t width, height;
    unsigned bit_depth, color_type, interlace;
} ihdr;

/* The rows of the first `n` filtered bytes, as the IHDR suggests them. Pass p (0 for a
   non-interlaced image) has `count[p]` rows that start before `n`, of `len[p]` bytes each, the
   first at `start[p]`. */
typedef struct {
    size_t n, total;
    size_t start[7], len[7], count[7];
} rows;

/* The samples of a pixel by colour type (`png-3.md §11.2.1`, Table 12): 0 for any other type. */
static unsigned channels(unsigned color_type)
{
    switch (color_type) {
    case 0: return 1;
    case 2: return 3;
    case 3: return 1;
    case 4: return 2;
    case 6: return 4;
    default: return 0;
    }
}

/* A guess at the rows of the filtered image, used only to aim the mutations (the stream written
   is correct whatever the guess): a filter byte and the bytes of a scanline of `width` pixels of
   `bit_depth` times channels(color_type) bits (`png-3.md §7.2`, `png-3.md §7.3`), in the order
   of the datastream; with an `interlace` field of 1 the seven passes of Adam7 (`png-3.md §8.1`:
   pass i holds every dx-th pixel from x0 of every dy-th line from y0, and an empty pass has no
   rows), with any other value one image. Only the rows that start before `n` count, and row_at
   cuts the last of them at `n`. No rows without an IHDR, or when the bits per pixel come to 0 (a colour
   type outside Table 12 or a bit depth of 0). */
static void rows_of(const ihdr *h, size_t n, rows *out)
{
    static const unsigned x0[7] = {0, 4, 0, 2, 0, 1, 0}, dx[7] = {8, 8, 4, 4, 2, 2, 1};
    static const unsigned y0[7] = {0, 0, 4, 0, 2, 0, 1}, dy[7] = {8, 8, 8, 4, 4, 2, 2};
    int passes = h->interlace == 1 ? 7 : 1;
    uint64_t bits = (uint64_t)h->bit_depth * channels(h->color_type);
    size_t off = 0;

    memset(out, 0, sizeof *out);
    out->n = n;
    if (!h->seen || bits == 0)
        return;
    for (int p = 0; p < passes && off < n; p++) {
        uint64_t w = h->width, ht = h->height, row_bytes;
        size_t left = n - off, here;

        if (passes == 7) {
            w = w > x0[p] ? (w - x0[p] + dx[p] - 1) / dx[p] : 0;
            ht = ht > y0[p] ? (ht - y0[p] + dy[p] - 1) / dy[p] : 0;
        }
        if (w == 0 || ht == 0)
            continue;
        /* w < 2^32 and bits <= 255 * 4, so this does not overflow */
        row_bytes = (w * bits + 7) / 8 + 1;
        if (row_bytes >= left) {
            here = 1;
        } else {
            uint64_t fit = (left + row_bytes - 1) / row_bytes; /* rows that start before n */
            here = (size_t)(fit < ht ? fit : ht);
        }
        out->start[p] = off;
        out->len[p] = (size_t)(row_bytes < left ? row_bytes : left);
        out->count[p] = here;
        out->total += here;
        off = here == 1 && row_bytes >= left ? n : off + here * (size_t)row_bytes;
    }
}

/* Row `i` (below rs->total) as its offset and its length cut at `n`. */
static void row_at(const rows *rs, size_t i, size_t *off, size_t *len)
{
    int p = 0;

    while (i >= rs->count[p]) {
        i -= rs->count[p];
        p++;
    }
    *off = rs->start[p] + i * rs->len[p];
    *len = min_size(rs->len[p], rs->n - *off);
}

/* ---- the mutations of the filtered bytes ---- */

/* One mutation of `b` by `r`; returns 0 when it ran out of memory. */
static int mutate_once(buf *b, const ihdr *h, rng *r)
{
    rows rs;
    size_t off, len;

    rows_of(h, b->n, &rs);
    switch (rng_below(r, 5)) {
    case 0: /* flip a bit */
        if (b->n != 0)
            b->p[rng_below(r, b->n)] ^= (uint8_t)(1u << rng_below(r, 8));
        break;
    case 1: /* the filter byte of a row to 0..5; the first byte when there are no rows */
        if (rs.total != 0) {
            row_at(&rs, rng_below(r, rs.total), &off, &len);
            b->p[off] = (uint8_t)rng_below(r, 6);
        } else if (b->n != 0) {
            b->p[0] = (uint8_t)rng_below(r, 6);
        }
        break;
    case 2: /* truncate: at the start of a row half the time there are rows */
        if (rs.total != 0 && (rng_next(r) & 1) != 0) {
            row_at(&rs, rng_below(r, rs.total), &off, &len);
            b->n = off;
        } else if (b->n != 0) {
            b->n = rng_below(r, b->n);
        }
        break;
    case 3: { /* extend by 1 to 64 bytes, or to 64 plus the first row's length when there are
                 rows: zeros, copies of the last byte, or random bytes */
        size_t more, i;
        uint8_t last;

        if (rs.total != 0)
            row_at(&rs, 0, &off, &len);
        else
            len = 0;
        more = 1 + rng_below(r, len + 64);
        if (!buf_reserve(b, more))
            return 0;
        last = b->n != 0 ? b->p[b->n - 1] : 0;
        switch (rng_below(r, 3)) {
        case 0:
            memset(b->p + b->n, 0, more);
            break;
        case 1:
            memset(b->p + b->n, last, more);
            break;
        default:
            for (i = 0; i < more; i++)
                b->p[b->n + i] = (uint8_t)rng_next(r);
        }
        b->n += more;
        break;
    }
    default: /* duplicate a row (as far as it lies in the bytes), in place after itself */
        if (rs.total != 0) {
            row_at(&rs, rng_below(r, rs.total), &off, &len);
            if (!buf_reserve(b, len))
                return 0;
            memmove(b->p + off + len, b->p + off, b->n - off);
            b->n += len;
        }
        break;
    }
    return 1;
}

/* ---- the IDAT data in, the new IDAT chunks out ---- */

/* Inflates `in[0..n)` as a zlib stream into `out`, which grows as needed (any stream zlib
   inflates expands at most 1032 times, two bits for each 258-byte match, so `out` stays below
   1032 times `n` plus a little). Returns 1 when it produced at least one byte or reached the end
   of the stream, 0 when there is nothing to mutate (an error before any output, a preset
   dictionary, or no memory). A stream that breaks after some output keeps what was inflated. */
static int inflate_all(const uint8_t *in, size_t n, buf *out)
{
    z_stream z;
    int ret;

    memset(&z, 0, sizeof z);
    if (inflateInit(&z) != Z_OK)
        return 0;
    z.next_in = (Bytef *)in;
    do {
        if (z.avail_in == 0 && n != 0) {
            z.avail_in = (uInt)min_size(n, ZLIB_MAX);
            n -= z.avail_in;
        }
        if (!buf_reserve(out, 65536)) {
            inflateEnd(&z);
            return 0;
        }
        z.next_out = out->p + out->n;
        z.avail_out = (uInt)min_size(out->cap - out->n, ZLIB_MAX);
        ret = inflate(&z, Z_NO_FLUSH);
        out->n = (size_t)(z.next_out - out->p);
    } while (ret == Z_OK && (z.avail_in != 0 || n != 0 || z.avail_out == 0));
    /* Z_OK with no input left, or Z_BUF_ERROR, is a truncated stream; Z_NEED_DICT is not one
       this mutator can use. */
    inflateEnd(&z);
    return ret != Z_NEED_DICT && (out->n != 0 || ret == Z_STREAM_END);
}

/* Deflates `in[0..n)` into `out` with the level, memory level and strategy that `r` chooses
   (level 0 being stored blocks); `retry` uses level 9 and the default strategy. Returns 1 when
   the whole stream, with its Adler-32, is written in at most `limit` bytes. */
static int deflate_all(const uint8_t *in, size_t n, buf *out, size_t limit, rng *r, int retry)
{
    static const int strategies[5] = {Z_DEFAULT_STRATEGY, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE,
                                      Z_FIXED};
    int level = (int)rng_below(r, 10);
    int mem_level = 1 + (int)rng_below(r, 9);
    int strategy = strategies[rng_below(r, 5)];
    z_stream z;
    int ret;

    if (retry) {
        level = 9;
        strategy = Z_DEFAULT_STRATEGY;
    }
    memset(&z, 0, sizeof z);
    if (deflateInit2(&z, level, Z_DEFLATED, 15, mem_level, strategy) != Z_OK)
        return 0;
    out->n = 0;
    z.next_in = (Bytef *)in;
    do {
        if (z.avail_in == 0 && n != 0) {
            z.avail_in = (uInt)min_size(n, ZLIB_MAX);
            n -= z.avail_in;
        }
        if (!buf_reserve(out, 65536)) {
            deflateEnd(&z);
            return 0;
        }
        z.next_out = out->p + out->n;
        z.avail_out = (uInt)min_size(out->cap - out->n, ZLIB_MAX);
        ret = deflate(&z, n == 0 ? Z_FINISH : Z_NO_FLUSH);
        out->n = (size_t)(z.next_out - out->p);
    } while (ret == Z_OK && out->n <= limit);
    deflateEnd(&z);
    return ret == Z_STREAM_END && out->n <= limit;
}

/* Appends to `out` an IDAT chunk holding `data[0..n)` (n <= CHUNK_MAX) with its CRC. */
static int append_idat(buf *out, const uint8_t *data, size_t n)
{
    uint8_t head[8] = {0, 0, 0, 0, 'I', 'D', 'A', 'T'}, tail[4];
    uint32_t crc;

    put_u32(head, (uint32_t)n);
    crc = crc_update((uint32_t)crc32(0L, Z_NULL, 0), head + 4, 4, 0);
    put_u32(tail, crc_update(crc, data, n, 0));
    return buf_append(out, head, 8) && buf_append(out, data, n) && buf_append(out, tail, 4);
}

/* Appends `data[0..n)` as IDAT chunks of at most CHUNK_MAX bytes: one when n is at most that. */
static int append_idats(buf *out, const uint8_t *data, size_t n)
{
    do {
        size_t piece = min_size(n, CHUNK_MAX);

        if (!append_idat(out, data, piece))
            return 0;
        data += piece;
        n -= piece;
    } while (n != 0);
    return 1;
}

/* The number of chunks append_idats writes, including one for an empty piece. */
static size_t idat_chunk_count(size_t n)
{
    return n == 0 ? 1 : 1 + (n - 1) / CHUNK_MAX;
}

/* Appends `z[0..n)` with a seeded split when the framing fits in `budget - n` bytes.
   Each piece can be empty or require multiple chunks (`png-3.md §5.3`, `png-3.md §10.2`). */
static int append_idat_split(buf *out, const uint8_t *z, size_t n, size_t budget, rng *r)
{
    size_t chunk_limit = (budget - n) / CHUNK_OVERHEAD;
    size_t pieces = 1, from = 0, chunks = 0, ends[8];

    if (idat_chunk_count(n) > chunk_limit)
        return 0;
    if (rng_below(r, 3) != 0)
        pieces = 1 + rng_below(r, 8);
    for (size_t i = 1; i < pieces; i++) {
        size_t cut = from + rng_below(r, n - from + 1);

        ends[i - 1] = cut;
        chunks += idat_chunk_count(cut - from);
        from = cut;
    }
    ends[pieces - 1] = n;
    chunks += idat_chunk_count(n - from);
    if (chunks > chunk_limit)
        return append_idats(out, z, n);

    from = 0;
    for (size_t i = 0; i < pieces; i++) {
        if (!append_idats(out, z + from, ends[i] - from))
            return 0;
        from = ends[i];
    }
    return 1;
}

static int is_type(const uint8_t *data, size_t pos, const char *type)
{
    return memcmp(data + pos + 4, type, 4) == 0;
}

size_t png_mutate_idat_report(uint8_t *data, size_t size, size_t max_size, unsigned seed,
                              png_idat_report *report)
{
    size_t pos = SIGNATURE_SIZE, length, first_idat = 0, rest, result = size;
    size_t copied = size, idat_budget;
    int have_idat = 0;
    ihdr h = {0, 0, 0, 0, 0, 0};
    buf filtered = {0}, packed = {0}, idat = {0}, out = {0};
    rng r = {seed};

    if (report != NULL)
        memset(report, 0, sizeof *report);

    /* The IDAT data in order, the IHDR, and the place of the first IDAT chunk. */
    while (chunk_inside(data, size, pos, &length)) {
        if (is_type(data, pos, "IDAT")) {
            if (!have_idat)
                first_idat = pos;
            have_idat = 1;
            copied -= CHUNK_OVERHEAD + length;
            if (!buf_append(&idat, data + pos + 8, length))
                goto done;
        } else if (is_type(data, pos, "IHDR") && !h.seen && length >= 13) {
            h.seen = 1;
            h.width = get_u32(data + pos + 8);
            h.height = get_u32(data + pos + 12);
            h.bit_depth = data[pos + 16];
            h.color_type = data[pos + 17];
            h.interlace = data[pos + 20];
        }
        pos += CHUNK_OVERHEAD + length;
    }
    rest = pos; /* the bytes from here on are not a chunk that lies inside */
    if (!have_idat || copied > max_size || max_size - copied < CHUNK_OVERHEAD)
        goto done;
    idat_budget = max_size - copied;
    if (!inflate_all(idat.p, idat.n, &filtered))
        goto done;

    for (size_t i = 1 + rng_below(&r, 4); i != 0; i--)
        if (!mutate_once(&filtered, &h, &r))
            goto done;

    /* The new datastream: everything before the first IDAT chunk, the new IDAT chunks, then the
       other chunks and the tail. Another try at level 9 if the first does not fit. */
    for (int retry = 0; retry < 2; retry++) {
        size_t at = first_idat;
        rng again = r;

        out.n = 0;
        if (deflate_all(filtered.p, filtered.n, &packed, idat_budget - CHUNK_OVERHEAD,
                        &again, retry) &&
            buf_append(&out, data, first_idat) &&
            append_idat_split(&out, packed.p, packed.n, idat_budget, &again)) {
            while (chunk_inside(data, rest, at, &length)) {
                if (!is_type(data, at, "IDAT") &&
                    !buf_append(&out, data + at, CHUNK_OVERHEAD + length))
                    goto done;
                at += CHUNK_OVERHEAD + length;
            }
            if (!buf_append(&out, data + rest, size - rest))
                goto done;
            break;
        }
        if (retry == 1)
            goto done;
    }
    memcpy(data, out.p, out.n);
    result = out.n;
    if (report != NULL) {
        report->mutated = 1;
        report->filtered = filtered.p;
        report->filtered_size = filtered.n;
        filtered.p = NULL;
    }
done:
    free(filtered.p);
    free(packed.p);
    free(idat.p);
    free(out.p);
    return result;
}

size_t png_mutate_idat(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    return png_mutate_idat_report(data, size, max_size, seed, NULL);
}
