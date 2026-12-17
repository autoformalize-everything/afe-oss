/* The structure-aware PNG mutator: see png_mutator.h for what each function does and the layout
   it works on (png-3.md §5.3 chunks, §5.5 CRC). */
#include "png_mutator.h"

#include <stdlib.h>
#include <string.h>
#include <zlib.h>

/* The most the mutator inflates or builds: the IDAT data of a fuzz input is small, and a
   compressed stream can expand a thousandfold. */
#define MUTATOR_CAP ((size_t)1 << 22)

#define SIGNATURE_SIZE 8
#define CHUNK_OVERHEAD 12 /* length, type, CRC */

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

/* Whether a chunk starts at `pos` and lies inside `data[0..size)`: all of its 12 + length
   bytes do, the length being an unsigned 32-bit number (png-3.md §5.3). Sets `*length`. */
static int chunk_inside(const uint8_t *data, size_t size, size_t pos, size_t *length)
{
    if (pos > size || size - pos < CHUNK_OVERHEAD)
        return 0;
    *length = get_u32(data + pos);
    return *length <= size - pos - CHUNK_OVERHEAD;
}

/* zlib's crc32 over the `4 + length` bytes of the type and the data of the chunk at `pos`. */
static uint32_t chunk_crc(const uint8_t *data, size_t pos, size_t length)
{
    uint32_t crc = (uint32_t)crc32(0L, Z_NULL, 0);

    return (uint32_t)crc32(crc, data + pos + 4, (uInt)(length + 4));
}

size_t png_mutate_fix_crcs(uint8_t *data, size_t size)
{
    size_t pos = SIGNATURE_SIZE, length;

    while (chunk_inside(data, size, pos, &length)) {
        put_u32(data + pos + 8 + length, chunk_crc(data, pos, length));
        pos += CHUNK_OVERHEAD + length;
    }
    return size;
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

/* ---- a growable byte buffer ---- */

typedef struct {
    uint8_t *p;
    size_t n, cap;
} buf;

static int buf_reserve(buf *b, size_t extra)
{
    size_t want = b->n + extra;
    uint8_t *q;

    if (want < b->n || want > MUTATOR_CAP + CHUNK_OVERHEAD * 16)
        return 0;
    if (want <= b->cap)
        return 1;
    if (b->cap * 2 > want)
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

/* ---- the rows of the filtered bytes, from the IHDR ---- */

typedef struct {
    int valid;
    uint32_t width, height;
    unsigned bit_depth, color_type, interlace;
} ihdr;

typedef struct {
    size_t *off, *len; /* row i is [off[i], off[i] + len[i]) of the first `n` bytes */
    size_t count;
} rows;

/* The samples of a pixel by colour type (png-3.md §11.2.1, Table 12): 0 for an invalid type. */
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

/* The rows of a filtered image of `n` bytes: a filter byte and the bytes of the scanline
   (png-3.md §7.2, §7.3), in the order of the datastream, the seven passes of Adam7 (png-3.md
   §8.1: pass i holds every dx-th pixel from x0 of every dy-th line from y0, and an empty pass
   has no rows) if the interlace method is 1, the one image otherwise. The rows that start at or
   after `n` are left out and the last one is cut at `n`. No rows when the IHDR is not valid. */
static void rows_of(const ihdr *h, size_t n, rows *out)
{
    static const unsigned x0[7] = {0, 4, 0, 2, 0, 1, 0}, dx[7] = {8, 8, 4, 4, 2, 2, 1};
    static const unsigned y0[7] = {0, 0, 4, 0, 2, 0, 1}, dy[7] = {8, 8, 8, 4, 4, 2, 2};
    int passes = h->interlace == 1 ? 7 : 1;
    unsigned bits = h->bit_depth * channels(h->color_type);
    size_t off = 0;

    out->count = 0;
    out->off = out->len = NULL;
    if (!h->valid || bits == 0 || n == 0)
        return;
    out->off = malloc(n * sizeof(size_t));
    out->len = malloc(n * sizeof(size_t));
    if (out->off == NULL || out->len == NULL) {
        free(out->off);
        free(out->len);
        out->off = out->len = NULL;
        return;
    }
    for (int p = 0; p < passes; p++) {
        uint64_t w = h->width, ht = h->height;

        if (passes == 7) {
            w = w > x0[p] ? (w - x0[p] + dx[p] - 1) / dx[p] : 0;
            ht = ht > y0[p] ? (ht - y0[p] + dy[p] - 1) / dy[p] : 0;
        }
        if (w == 0 || ht == 0)
            continue;
        size_t row_len = (size_t)((w * bits + 7) / 8) + 1;

        for (uint64_t r = 0; r < ht; r++) {
            if (off >= n)
                return;
            out->off[out->count] = off;
            out->len[out->count] = row_len < n - off ? row_len : n - off;
            out->count++;
            off += row_len;
        }
    }
}

static void rows_free(rows *r)
{
    free(r->off);
    free(r->len);
}

/* ---- the mutations of the filtered bytes ---- */

/* One mutation of `b` by `r`; returns 0 when it ran out of memory or room. */
static int mutate_once(buf *b, const ihdr *h, rng *r)
{
    rows rs;
    int ok = 1;

    switch (rng_below(r, 5)) {
    case 0: /* flip a bit */
        if (b->n != 0)
            b->p[rng_below(r, b->n)] ^= (uint8_t)(1u << rng_below(r, 8));
        break;
    case 1: /* the filter byte of a row to 0..5 */
        rows_of(h, b->n, &rs);
        if (rs.count != 0)
            b->p[rs.off[rng_below(r, rs.count)]] = (uint8_t)rng_below(r, 6);
        else if (b->n != 0)
            b->p[0] = (uint8_t)rng_below(r, 6);
        rows_free(&rs);
        break;
    case 2: /* truncate: at a row boundary half the time */
        rows_of(h, b->n, &rs);
        if (rs.count != 0 && (rng_next(r) & 1) != 0)
            b->n = rs.off[rng_below(r, rs.count)];
        else if (b->n != 0)
            b->n = rng_below(r, b->n);
        rows_free(&rs);
        break;
    case 3: { /* extend by up to a row (at least 64 bytes) */
        size_t more, i, last;

        rows_of(h, b->n, &rs);
        more = 1 + rng_below(r, rs.count != 0 ? rs.len[0] + 64 : 64);
        rows_free(&rs);
        if (!buf_reserve(b, more))
            return 0;
        last = b->n != 0 ? b->p[b->n - 1] : 0;
        switch (rng_below(r, 3)) {
        case 0:
            memset(b->p + b->n, 0, more);
            break;
        case 1:
            memset(b->p + b->n, (int)last, more);
            break;
        default:
            for (i = 0; i < more; i++)
                b->p[b->n + i] = (uint8_t)rng_next(r);
        }
        b->n += more;
        break;
    }
    default: { /* duplicate a row, in place after itself */
        size_t i, len;

        rows_of(h, b->n, &rs);
        if (rs.count != 0) {
            i = rng_below(r, rs.count);
            len = rs.len[i];
            if (buf_reserve(b, len)) {
                memmove(b->p + rs.off[i] + len, b->p + rs.off[i], b->n - rs.off[i]);
                b->n += len;
            } else {
                ok = 0;
            }
        }
        rows_free(&rs);
        break;
    }
    }
    return ok;
}

/* ---- the IDAT data in, the new IDAT chunks out ---- */

/* Inflates `in[0..n)` as a zlib stream into `out` (up to MUTATOR_CAP bytes). Returns 1 when it
   produced at least one byte or reached the end of the stream, 0 when there is nothing to
   mutate (an error before any output, a preset dictionary, or the cap). A stream that breaks
   after some output keeps what was inflated. */
static int inflate_all(const uint8_t *in, size_t n, buf *out)
{
    z_stream z;
    int ret;

    memset(&z, 0, sizeof z);
    if (inflateInit(&z) != Z_OK)
        return 0;
    z.next_in = (Bytef *)in;
    z.avail_in = (uInt)n;
    do {
        if (!buf_reserve(out, 4096)) {
            inflateEnd(&z);
            return 0;
        }
        z.next_out = out->p + out->n;
        z.avail_out = (uInt)(out->cap - out->n < MUTATOR_CAP ? out->cap - out->n : MUTATOR_CAP);
        ret = inflate(&z, Z_NO_FLUSH);
        out->n = (size_t)(z.next_out - out->p);
        if (out->n > MUTATOR_CAP) {
            inflateEnd(&z);
            return 0;
        }
    } while (ret == Z_OK && (z.avail_in != 0 || z.avail_out == 0));
    /* Z_OK with no input left, or Z_BUF_ERROR, is a truncated stream; Z_NEED_DICT is not one
       this mutator can use. */
    inflateEnd(&z);
    return ret != Z_NEED_DICT && (out->n != 0 || ret == Z_STREAM_END);
}

/* Deflates `in[0..n)` into `out` with the level, memory level and strategy that `r` chooses
   (level 0 being stored blocks); `retry` uses level 9 and the default strategy. Returns 1 on
   success. */
static int deflate_all(const uint8_t *in, size_t n, buf *out, rng *r, int retry)
{
    static const int strategies[5] = {Z_DEFAULT_STRATEGY, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE,
                                      Z_FIXED};
    int level = (int)rng_below(r, 10);
    int mem_level = 1 + (int)rng_below(r, 9);
    int strategy = strategies[rng_below(r, 5)];
    z_stream z;
    uLong bound;
    int ret;

    if (retry) {
        level = 9;
        strategy = Z_DEFAULT_STRATEGY;
    }
    memset(&z, 0, sizeof z);
    if (deflateInit2(&z, level, Z_DEFLATED, 15, mem_level, strategy) != Z_OK)
        return 0;
    bound = deflateBound(&z, (uLong)n);
    out->n = 0;
    if (!buf_reserve(out, (size_t)bound + 16)) {
        deflateEnd(&z);
        return 0;
    }
    z.next_in = (Bytef *)in;
    z.avail_in = (uInt)n;
    z.next_out = out->p;
    z.avail_out = (uInt)(out->cap < (size_t)bound + 16 ? out->cap : (size_t)bound + 16);
    ret = deflate(&z, Z_FINISH);
    out->n = (size_t)(z.next_out - out->p);
    deflateEnd(&z);
    return ret == Z_STREAM_END;
}

/* Appends to `out` an IDAT chunk holding `data[0..n)` with its CRC. */
static int append_idat(buf *out, const uint8_t *data, size_t n)
{
    uint8_t head[8] = {0, 0, 0, 0, 'I', 'D', 'A', 'T'}, tail[4];
    uint32_t crc;

    put_u32(head, (uint32_t)n);
    crc = (uint32_t)crc32(0L, Z_NULL, 0);
    crc = (uint32_t)crc32(crc, head + 4, 4);
    crc = (uint32_t)crc32(crc, data, (uInt)n);
    put_u32(tail, crc);
    return buf_append(out, head, 8) && buf_append(out, data, n) && buf_append(out, tail, 4);
}

/* The new IDAT chunks for the deflated stream `z[0..n)`: one, or a seeded split into two to
   eight (empty chunks allowed). */
static int append_idat_split(buf *out, const uint8_t *z, size_t n, rng *r)
{
    size_t pieces = 1, from = 0;

    if (rng_below(r, 3) != 0)
        pieces = 1 + rng_below(r, 8);
    for (size_t i = 1; i < pieces; i++) {
        size_t cut = from + rng_below(r, n - from + 1);

        if (!append_idat(out, z + from, cut - from))
            return 0;
        from = cut;
    }
    return append_idat(out, z + from, n - from);
}

static int is_type(const uint8_t *data, size_t pos, const char *type)
{
    return memcmp(data + pos + 4, type, 4) == 0;
}

size_t png_mutate_idat_report(uint8_t *data, size_t size, size_t max_size, unsigned seed,
                              png_idat_report *report)
{
    size_t pos = SIGNATURE_SIZE, length, first_idat = 0, idat_total = 0, rest, result = size;
    int have_idat = 0, have_ihdr = 0;
    ihdr h = {0, 0, 0, 0, 0, 0};
    buf filtered = {0}, packed = {0}, idat = {0}, out = {0};
    rng r = {seed};

    if (report != NULL)
        memset(report, 0, sizeof *report);
    if (size < SIGNATURE_SIZE || size > MUTATOR_CAP)
        return size;

    /* The IDAT data in order, the IHDR, and the place of the first IDAT chunk. */
    while (chunk_inside(data, size, pos, &length)) {
        if (is_type(data, pos, "IDAT")) {
            if (!have_idat)
                first_idat = pos;
            have_idat = 1;
            if (!buf_append(&idat, data + pos + 8, length))
                goto done;
            idat_total += length;
        } else if (is_type(data, pos, "IHDR") && !have_ihdr) {
            have_ihdr = 1;
            if (length >= 13) {
                h.valid = 1;
                h.width = get_u32(data + pos + 8);
                h.height = get_u32(data + pos + 12);
                h.bit_depth = data[pos + 16];
                h.color_type = data[pos + 17];
                h.interlace = data[pos + 20];
            }
        }
        pos += CHUNK_OVERHEAD + length;
    }
    rest = pos; /* the bytes from here on are not a chunk that lies inside */
    if (!have_idat || !inflate_all(idat.p, idat_total, &filtered))
        goto done;

    for (size_t i = 1 + rng_below(&r, 4); i != 0; i--)
        if (!mutate_once(&filtered, &h, &r))
            goto done;

    /* The new datastream: everything before the first IDAT chunk, the new IDAT chunks, then the
       other chunks and the tail. Another try at level 9 if the first does not fit. */
    for (int retry = 0; retry < 2; retry++) {
        size_t at = first_idat;
        rng again = r;

        if (!deflate_all(filtered.p, filtered.n, &packed, &again, retry))
            goto done;
        out.n = 0;
        if (!buf_append(&out, data, first_idat))
            goto done;
        if (!append_idat_split(&out, packed.p, packed.n, &again))
            goto done;
        while (chunk_inside(data, rest, at, &length)) {
            if (!is_type(data, at, "IDAT") &&
                !buf_append(&out, data + at, CHUNK_OVERHEAD + length))
                goto done;
            at += CHUNK_OVERHEAD + length;
        }
        if (!buf_append(&out, data + rest, size - rest))
            goto done;
        if (out.n <= max_size)
            break;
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
