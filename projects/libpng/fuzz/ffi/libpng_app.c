/* The reference application over libpng: see libpng_app.h for what it returns and docs/PLAN.md
   ("The reference application") for why it is what defines libpng's outcome.

   libpng is driven as the PLAN says:

   1. A read struct and an info struct in the default configuration, so that benign errors are
      warnings (pngread.c:61-62, pngerror.c:308-319). The error function jumps back to
      libpng_app_decode. The warning function counts warnings for this decode. They do not
      affect the outcome. The progressive reader gets the whole input in one png_process_data
      call (pngpread.c:49-62).
   2. The info callback, the first time it runs (a late IDAT makes libpng call it again,
      pngpread.c:269-278, and a second png_start_read_image is an error: png_app_error,
      pngread.c:209-215, is a warning only after png_set_benign_errors, which this application
      does not call: pngset.c:1936-1938, pngerror.c:350-361): png_get_IHDR, then
      png_start_read_image once. No png_set_* transform is called, so rows arrive as stored, in
      the compact form of their pass for an interlaced image (png_push_process_row,
      pngpread.c:654-661, pngpread.c:830-835, expands them only under PNG_INTERLACE, which
      png_set_interlace_handling sets in pngtrans.c:127-134).
   3. The row callback: a row with `new_row` NULL is ignored (libpng gives NULL only for the rows
      png_set_interlace_handling asks it to expand: pngpread.c:654-829); any other row is kept.
   4. The end callback (IEND, pngpread.c:249-256): png_get_PLTE and png_get_tRNS.
   5. The outcome is an image only if libpng did not raise an error, the info and end callbacks
      ran and every row of the image arrived.

   The rows of the image come in one order: the rows of the image for a non-interlaced one, and
   for an interlaced one the rows of pass 0, then pass 1, up to pass 6, skipping the passes with
   no pixel (png_read_push_finish_row, pngpread.c:838-881). The application checks each row
   against that order and keeps the rows back to back, so that it needs no table of rows and
   allocates nothing by the header's claim. A row out of order, which libpng does not produce,
   ends the run like an error (it is the application's check, and it cannot be mistaken for an
   image). */

#include "libpng_app.h"

#include <png.h>
#include <setjmp.h>
#include <stdlib.h>
#include <string.h>

/* Adam7 (png-3.md §8.1): pass p (0 to 6) holds the pixels x = X0[p] + i * DX[p] of the rows
   y = Y0[p] + j * DY[p] of the image, the same values as libpng's tables (pngpread.c:37-44). */
static const unsigned X0[7] = {0, 4, 0, 2, 0, 1, 0};
static const unsigned DX[7] = {8, 8, 4, 4, 2, 2, 1};
static const unsigned Y0[7] = {0, 0, 4, 0, 2, 0, 1};
static const unsigned DY[7] = {8, 8, 8, 4, 4, 2, 2};

/* The pass after the last: every row has arrived. */
#define DONE_PASS 7

/* What the callbacks record, passed to libpng as its progressive pointer. */
typedef struct {
    int have_info; /* the info callback has run */
    int have_end;  /* the end callback has run */
    int failed;    /* the application failed (out of memory): there is no outcome to give */
    size_t warnings;

    /* The header, as png_get_IHDR gave it at the first info callback. */
    png_uint_32 width, height;
    int bit_depth, color_type, interlace_type;
    unsigned channels;    /* samples per pixel */
    unsigned pixel_depth; /* bits per pixel */

    /* The next row expected: pass 0 to 6 (always 0 when not interlaced) and the row within it,
       or DONE_PASS when the image is complete. */
    int pass;
    png_uint_32 row;

    /* The rows kept, back to back. */
    uint8_t *rows;
    size_t rows_size, rows_cap;

    /* What the end callback read of the info struct. */
    unsigned num_palette;
    uint8_t palette[3 * 256];
    int has_trns;
    size_t trns_size;
    uint8_t trns[256]; /* an alpha value per palette entry, or the 2 or 6 bytes of a colour */
} app_state;

/* The columns of pass `pass`: the pixels of a row of it (png_read_start_row,
   pngrutil.c:4423-4442). */
static png_uint_32 pass_cols(const app_state *a, int pass)
{
    if (a->interlace_type == PNG_INTERLACE_NONE)
        return a->width;
    return (png_uint_32)((a->width + DX[pass] - 1 - X0[pass]) / DX[pass]);
}

/* The rows of pass `pass`. */
static png_uint_32 pass_rows(const app_state *a, int pass)
{
    if (a->interlace_type == PNG_INTERLACE_NONE)
        return a->height;
    return (png_uint_32)((a->height + DY[pass] - 1 - Y0[pass]) / DY[pass]);
}

/* The bytes of `cols` pixels of `pixel_depth` bits, the last byte padded: PNG_ROWBYTES
   (pngpriv.h:754-757). */
static size_t row_bytes(unsigned pixel_depth, png_uint_32 cols)
{
    if (pixel_depth >= 8)
        return (size_t)cols * (pixel_depth >> 3);
    return ((size_t)cols * pixel_depth + 7) >> 3;
}

/* The first pass from `pass` on that has rows to deliver, or DONE_PASS. libpng skips a pass
   with no column or no row (png_read_push_finish_row, pngpread.c:851-878). */
static int next_pass(const app_state *a, int pass)
{
    int last = a->interlace_type == PNG_INTERLACE_NONE ? 0 : 6;
    for (; pass <= last; pass++)
        if (pass_cols(a, pass) != 0 && pass_rows(a, pass) != 0)
            return pass;
    return DONE_PASS;
}

static void app_error(png_structp png_ptr, png_const_charp message)
{
    (void)message;
    png_longjmp(png_ptr, 1);
}

static void app_warning(png_structp png_ptr, png_const_charp message)
{
    app_state *a = png_get_error_ptr(png_ptr);
    (void)message;
    a->warnings++;
}

/* Samples per pixel (png-3.md §11.2.1, pngrutil.c:943-963). Invalid types claim no samples
   for the skip check. png_check_IHDR rejects them (png.c:2051-2056, png.c:2120-2121). */
static unsigned channels_of(int color_type)
{
    switch (color_type) {
    case PNG_COLOR_TYPE_GRAY:
    case PNG_COLOR_TYPE_PALETTE: return 1;
    case PNG_COLOR_TYPE_RGB: return 3;
    case PNG_COLOR_TYPE_GRAY_ALPHA: return 2;
    case PNG_COLOR_TYPE_RGB_ALPHA: return 4;
    default: return 0;
    }
}

static void info_callback(png_structp png_ptr, png_infop info_ptr)
{
    app_state *a = png_get_progressive_ptr(png_ptr);
    png_uint_32 width, height;
    int bit_depth, color_type, interlace_type;

    if (a->have_info)
        return;
    a->have_info = 1;
    png_get_IHDR(png_ptr, info_ptr, &width, &height, &bit_depth, &color_type, &interlace_type,
                 NULL, NULL);
    a->channels = channels_of(color_type);
    if (a->channels == 0)
        png_error(png_ptr, "colour type");
    a->width = width;
    a->height = height;
    a->bit_depth = bit_depth;
    a->color_type = color_type;
    a->interlace_type = interlace_type;
    a->pixel_depth = a->channels * (unsigned)bit_depth;
    a->pass = next_pass(a, 0);
    a->row = 0;
    png_start_read_image(png_ptr);
}

static void row_callback(png_structp png_ptr, png_bytep new_row, png_uint_32 row_num, int pass)
{
    app_state *a = png_get_progressive_ptr(png_ptr);
    size_t n;

    if (new_row == NULL)
        return;
    if (!a->have_info || a->pass == DONE_PASS || pass != a->pass || row_num != a->row)
        png_error(png_ptr, "row out of order");
    n = row_bytes(a->pixel_depth, pass_cols(a, pass));
    if (n > a->rows_cap - a->rows_size) {
        size_t cap = a->rows_cap ? a->rows_cap : 4096;
        uint8_t *rows;
        while (n > cap - a->rows_size) {
            if (cap > SIZE_MAX / 2) {
                a->failed = 1;
                png_error(png_ptr, "out of memory");
            }
            cap *= 2;
        }
        rows = realloc(a->rows, cap);
        if (rows == NULL) {
            a->failed = 1;
            png_error(png_ptr, "out of memory");
        }
        a->rows = rows;
        a->rows_cap = cap;
    }
    memcpy(a->rows + a->rows_size, new_row, n);
    a->rows_size += n;
    if (++a->row == pass_rows(a, pass)) {
        a->row = 0;
        a->pass = next_pass(a, pass + 1);
    }
}

static void end_callback(png_structp png_ptr, png_infop info_ptr)
{
    app_state *a = png_get_progressive_ptr(png_ptr);
    png_colorp palette = NULL;
    int num_palette = 0;
    png_bytep trans_alpha = NULL;
    int num_trans = 0;
    png_color_16p trans_color = NULL;

    if (png_get_PLTE(png_ptr, info_ptr, &palette, &num_palette) != 0 && palette != NULL &&
        num_palette > 0 && num_palette <= 256) {
        a->num_palette = (unsigned)num_palette;
        for (int i = 0; i < num_palette; i++) {
            a->palette[3 * i] = palette[i].red;
            a->palette[3 * i + 1] = palette[i].green;
            a->palette[3 * i + 2] = palette[i].blue;
        }
    }
    /* png_get_tRNS returns palette alpha values or a grey or truecolour key
       (pngget.c:1211-1254). For images with an alpha channel, png_handle_tRNS
       discards the chunk (pngrutil.c:1758-1763). */
    if (png_get_tRNS(png_ptr, info_ptr, &trans_alpha, &num_trans, &trans_color) != 0) {
        if (a->color_type == PNG_COLOR_TYPE_PALETTE) {
            if (trans_alpha != NULL && num_trans > 0 && num_trans <= 256) {
                a->has_trns = 1;
                a->trns_size = (size_t)num_trans;
                memcpy(a->trns, trans_alpha, a->trns_size);
            }
        } else if (trans_color != NULL && a->color_type == PNG_COLOR_TYPE_GRAY) {
            a->has_trns = 1;
            a->trns_size = 2;
            a->trns[0] = (uint8_t)(trans_color->gray >> 8);
            a->trns[1] = (uint8_t)trans_color->gray;
        } else if (trans_color != NULL && a->color_type == PNG_COLOR_TYPE_RGB) {
            a->has_trns = 1;
            a->trns_size = 6;
            a->trns[0] = (uint8_t)(trans_color->red >> 8);
            a->trns[1] = (uint8_t)trans_color->red;
            a->trns[2] = (uint8_t)(trans_color->green >> 8);
            a->trns[3] = (uint8_t)trans_color->green;
            a->trns[4] = (uint8_t)(trans_color->blue >> 8);
            a->trns[5] = (uint8_t)trans_color->blue;
        }
    }
    a->have_end = 1;
}

static void put32(uint8_t *p, uint32_t v)
{
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

/* Sample `k` of a row packed from the most significant bit (png-3.md §7.2). */
static unsigned sample_of(const uint8_t *row, size_t k, int bit_depth)
{
    if (bit_depth == 16)
        return (unsigned)row[2 * k] << 8 | row[2 * k + 1];
    if (bit_depth == 8)
        return row[k];
    size_t bit = k * (size_t)bit_depth;
    return (row[bit >> 3] >> (8 - bit_depth - (int)(bit & 7))) & ((1u << bit_depth) - 1);
}

/* The canonical outcome of a complete run, malloc'd (NULL when out of memory). All the rows
   have arrived, so the header's claim has been paid for: the output holds 2 bytes per sample,
   and the rows kept at least 1 bit per sample, so it is at most 16 times the rows. */
static uint8_t *build_image(const app_state *a, size_t *size)
{
    uint64_t samples = (uint64_t)a->width * a->height * a->channels;
    size_t head = 1 + 4 + 4 + 3 + 4 + 3 * (size_t)a->num_palette +
                  (a->has_trns ? 5 + a->trns_size : 1);
    size_t total;
    uint8_t *out, *p, *dst;
    const uint8_t *src = a->rows;

    if (samples > (SIZE_MAX - head) / 2)
        return NULL;
    total = head + 2 * (size_t)samples;
    out = malloc(total);
    if (out == NULL)
        return NULL;
    p = out;
    *p++ = 1;
    put32(p, a->width);
    put32(p + 4, a->height);
    p += 8;
    *p++ = (uint8_t)a->bit_depth;
    *p++ = (uint8_t)a->color_type;
    *p++ = a->interlace_type != PNG_INTERLACE_NONE;
    put32(p, a->num_palette);
    memcpy(p + 4, a->palette, 3 * (size_t)a->num_palette);
    p += 4 + 3 * (size_t)a->num_palette;
    if (a->has_trns) {
        *p++ = 1;
        put32(p, (uint32_t)a->trns_size);
        memcpy(p + 4, a->trns, a->trns_size);
        p += 4 + a->trns_size;
    } else {
        *p++ = 0;
    }
    dst = p;

    /* The rows are in the order of the passes: each pixel of each row goes to its place. */
    int last = a->interlace_type == PNG_INTERLACE_NONE ? 0 : 6;
    for (int pass = 0; pass <= last; pass++) {
        png_uint_32 cols = pass_cols(a, pass), rows = pass_rows(a, pass);
        if (cols == 0 || rows == 0)
            continue;
        unsigned x0 = a->interlace_type == PNG_INTERLACE_NONE ? 0 : X0[pass];
        unsigned dx = a->interlace_type == PNG_INTERLACE_NONE ? 1 : DX[pass];
        unsigned y0 = a->interlace_type == PNG_INTERLACE_NONE ? 0 : Y0[pass];
        unsigned dy = a->interlace_type == PNG_INTERLACE_NONE ? 1 : DY[pass];
        size_t bytes = row_bytes(a->pixel_depth, cols);
        for (png_uint_32 j = 0; j < rows; j++, src += bytes) {
            uint64_t y = (uint64_t)y0 + (uint64_t)j * dy;
            for (png_uint_32 i = 0; i < cols; i++) {
                uint64_t x = (uint64_t)x0 + (uint64_t)i * dx;
                uint8_t *q = dst + 2 * ((y * a->width + x) * a->channels);
                for (unsigned c = 0; c < a->channels; c++) {
                    unsigned v = sample_of(src, (size_t)i * a->channels + c, a->bit_depth);
                    *q++ = (uint8_t)(v >> 8);
                    *q++ = (uint8_t)v;
                }
            }
        }
    }
    *size = total;
    return out;
}

int libpng_app_decode(const uint8_t *data, size_t size, uint8_t **out, size_t *out_size)
{
    /* On the heap: the callbacks change what it holds between the setjmp below and the longjmp
       of an error, and an automatic variable changed in between has an indeterminate value after
       the longjmp (C11 7.13.2.1). */
    app_state *a;
    png_structp png_ptr;
    png_infop info_ptr;
    int errored;
    int status = LIBPNG_APP_OK;

    if (out == NULL || out_size == NULL)
        return LIBPNG_APP_FAILED;
    *out = NULL;
    *out_size = 0;
    if (data == NULL && size != 0)
        return LIBPNG_APP_FAILED;

    a = calloc(1, sizeof *a);
    if (a == NULL)
        return LIBPNG_APP_FAILED;
    png_ptr = png_create_read_struct(PNG_LIBPNG_VER_STRING, a, app_error, app_warning);
    info_ptr = png_ptr != NULL ? png_create_info_struct(png_ptr) : NULL;
    if (info_ptr == NULL) {
        png_destroy_read_struct(&png_ptr, NULL, NULL);
        free(a);
        return LIBPNG_APP_FAILED;
    }
    png_set_progressive_read_fn(png_ptr, a, info_callback, row_callback, end_callback);

    if (setjmp(png_jmpbuf(png_ptr)) != 0) {
        errored = 1;
    } else {
        /* png_process_data does not write to the buffer: the cast only drops its `const`. */
        png_process_data(png_ptr, info_ptr, (png_bytep)(uintptr_t)data, size);
        errored = 0;
    }
    png_destroy_read_struct(&png_ptr, &info_ptr, NULL);

    if (a->failed) {
        status = LIBPNG_APP_FAILED;
    } else if (!errored && a->have_info && a->have_end && a->pass == DONE_PASS) {
        *out = build_image(a, out_size);
        if (*out == NULL)
            status = LIBPNG_APP_FAILED;
    } else {
        *out = malloc(1);
        if (*out == NULL) {
            status = LIBPNG_APP_FAILED;
        } else {
            (*out)[0] = 0;
            *out_size = 1;
        }
    }
    free(a->rows);
    free(a);
    if (status != LIBPNG_APP_OK) {
        free(*out);
        *out = NULL;
        *out_size = 0;
    }
    return status;
}

static uint32_t get32(const uint8_t *p)
{
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

int libpng_app_skip(const uint8_t *data, size_t size)
{
    size_t pos = 8;

    /* Each chunk is length (4), type (4), data, CRC (4) (png-3.md §5.3). */
    while (data != NULL && size >= pos && size - pos >= 8) {
        uint32_t length = get32(data + pos);
        size_t room = size - pos - 8;

        /* The progressive reader needs the full IHDR, including its four CRC bytes,
           before it handles the chunk (pngpread.c:27-29, pngpread.c:240-246). */
        if (length > 0x7fffffffu || (uint64_t)length + 4 > room)
            return 0;
        if (memcmp(data + pos + 4, "IHDR", 4) == 0) {
            uint64_t h;
            if (length != 13)
                return 0;
            /* width * height * channels > L (L = 2^24) without overflow: h = height * channels
               is below 2^34, and width * h > L exactly when width > L / h (integer division). */
            h = (uint64_t)get32(data + pos + 12) * channels_of(data[pos + 17]);
            return h != 0 && get32(data + pos + 8) > LIBPNG_APP_MAX_SAMPLES / h;
        }
        pos += 12 + (size_t)length;
    }
    return 0;
}
