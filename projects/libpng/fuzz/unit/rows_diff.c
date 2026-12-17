/* rows_diff: libpng's row and pass geometry against Png.Oracle.Rows and Png.Oracle.Interlace.

   What is compared (libpng 1.6.59, default configuration, the progressive reader's functions):
     png_read_start_row (pngrutil.c:4412-4688): what it computes from an image header: num_rows
       and iwidth of the first pass (and PNG_INTERLACE's effect on num_rows, pngrutil.c:4423-4441),
       maximum_pixel_depth, transformed_pixel_depth, the size of the row buffers, the owner of the
       zstream, PNG_FLAG_ROW_INIT;
     png_read_push_finish_row (pngpread.c:838-881): the (pass, row_number, num_rows, iwidth) after
       each call;
     png_do_read_interlace (pngrutil.c:3719-3959): the row it expands, as pngpread.c:656-661 calls
       it for each row of an interlaced image with PNG_INTERLACE.
   The oracle side (Png.Ffi.Unit.Rows, ../ffi/Png/Ffi/Unit/Rows.lean) does the same with
   Png.Oracle.Rows.readStartRow, readPushFinishRow and Png.Oracle.Interlace.doReadInterlace.

   Input layout (any input is valid; bytes past its end are 0):
     byte 0   width       1 + byte % 70                           (1 to 70)
     byte 1   height      1 + byte % 70                           (1 to 70)
     byte 2   the colour type and depth, one of the 15 valid pairs: byte % 15 indexes
              gray 1, 2, 4, 8, 16; RGB 8, 16; palette 1, 2, 4, 8; gray+alpha 8, 16; RGBA 8, 16
     byte 3   bit 0: interlaced (Adam7), else not; bit 1: PNG_INTERLACE is in transformations,
              as png_set_interlace_handling sets it (pngtrans.c:126-138); bit 2: PNG_PACKSWAP
              is (png_do_read_interlace takes `transformations`, pngrutil.c:3719-3720)
     byte 4.. the pass rows: for each call of png_read_push_finish_row (below) on an interlaced
              image with PNG_INTERLACE and pass < 6, the next PNG_ROWBYTES(pixel_depth, iwidth)
              bytes are the row png_do_read_interlace expands
   The bit of PNG_INTERLACE is taken as it is for a non-interlaced image too (png_read_start_row
   ignores it there, pngrutil.c:4423, 4439-4443, as png_set_interlace_handling never sets it).

   What libpng is given. A png_struct from png_create_read_struct with the header fields of
   png_handle_IHDR (pngrutil.c:933-967): width, height, bit_depth, color_type, interlaced,
   channels, pixel_depth, rowbytes; transformations as above; pass 0. Preconditions of the
   functions, all met: png_read_start_row runs on a read struct that has them (it runs once,
   from png_start_read_image, pngread.c:202-217), and png_inflate_claim, which it calls, needs
   no state beyond a fresh struct; png_do_read_interlace takes a png_row_info of the pass row
   (width iwidth, rowbytes PNG_ROWBYTES(pixel_depth, iwidth), the colour type, depth, channels and
   pixel depth) and a row buffer that holds the expanded row, PNG_ROWBYTES(pixel_depth,
   iwidth * png_pass_inc[pass]) bytes (pngrutil.c:3728); the buffer here has 16 bytes more (all
   zero, as is everything after the pass row), and the whole of it is compared. pass is 0 to 5
   (png_do_read_interlace indexes png_pass_inc with it).

   The calls. After png_read_start_row the harness calls png_read_push_finish_row until pass is 7,
   at most 70 * 70 * 7 times. The pass of a non-interlaced image never leaves 0
   (pngpread.c:841-842, the function returns when row_number < num_rows and does nothing else
   for such an image), so for it the harness stops after height + 1 calls, one more than the rows
   there are. Before each call, png_do_read_interlace runs on the bytes that follow in the input
   when the image is interlaced, PNG_INTERLACE is set and pass < 6 (pngpread.c:656-661).

   What the oracle returns (the Lean module's header says how it is built):
     start   10 words: pass, row_number, num_rows, iwidth, maximum_pixel_depth,
             transformed_pixel_depth, old_big_row_buf_size, the zstream's owner (png_IDAT),
             whether PNG_FLAG_ROW_INIT is set, and the PNG_INTERLACE bit of transformations
     steps   4 words, (pass, row_number, num_rows, iwidth), after each call
     expand  for each expanded row: its width and rowbytes in png_row_info after the call, as
             two words, then the 16 bytes more than the expanded row's whole buffer

   Disagreements (AFE-FUZZ words): `rows: the start values differ`, `rows: the pass sequence
   differs`, `rows: an expanded row differs`; and `rows: libpng reports an error` if libpng
   calls png_error on a header that is valid. */
/* pngpriv.h must come first: it includes png.h, and refuses to follow it. */
#include <pngpriv.h>

#include "unit.h"

#include <setjmp.h>

/* png_pass_inc (pngrutil.c:30-31), which is static there. */
static const unsigned pass_inc[7] = {8, 8, 4, 4, 2, 2, 1};

/* The most calls of png_read_push_finish_row. */
#define MAX_CALLS (70 * 70 * 7)
/* The bytes of a row buffer after the expanded row. */
#define SLACK 16

extern lean_object *png_rows_lean_start(lean_object *params);
extern lean_object *png_rows_lean_steps(lean_object *params);
extern lean_object *png_rows_lean_expand(lean_object *params, lean_object *data);
extern lean_object *initialize_libpng_Png_Ffi_Unit_Rows(uint8_t builtin);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Rows);
    return 0;
}

/* The 15 valid pairs of colour type and bit depth (png-3.md §11.2.2), in the order of byte 2. */
static const struct {
    uint8_t color_type, bit_depth;
} kinds[15] = {
    {PNG_COLOR_TYPE_GRAY, 1},       {PNG_COLOR_TYPE_GRAY, 2},       {PNG_COLOR_TYPE_GRAY, 4},
    {PNG_COLOR_TYPE_GRAY, 8},       {PNG_COLOR_TYPE_GRAY, 16},      {PNG_COLOR_TYPE_RGB, 8},
    {PNG_COLOR_TYPE_RGB, 16},       {PNG_COLOR_TYPE_PALETTE, 1},    {PNG_COLOR_TYPE_PALETTE, 2},
    {PNG_COLOR_TYPE_PALETTE, 4},    {PNG_COLOR_TYPE_PALETTE, 8},    {PNG_COLOR_TYPE_GRAY_ALPHA, 8},
    {PNG_COLOR_TYPE_GRAY_ALPHA, 16}, {PNG_COLOR_TYPE_RGB_ALPHA, 8}, {PNG_COLOR_TYPE_RGB_ALPHA, 16},
};

/* The channels of a colour type, as png_handle_IHDR counts them (pngrutil.c:943-965). */
static unsigned channels_of(unsigned color_type)
{
    switch (color_type) {
    case PNG_COLOR_TYPE_RGB:
        return 3;
    case PNG_COLOR_TYPE_GRAY_ALPHA:
        return 2;
    case PNG_COLOR_TYPE_RGB_ALPHA:
        return 4;
    default:
        return 1;
    }
}

/* A growing byte string. */
typedef struct {
    uint8_t *p;
    size_t size, cap;
} buf;

static void buf_add(buf *b, const void *data, size_t n)
{
    if (b->size + n > b->cap) {
        b->cap = 2 * (b->size + n);
        b->p = realloc(b->p, b->cap);
        if (b->p == NULL)
            abort();
    }
    if (n != 0)
        memcpy(b->p + b->size, data, n);
    b->size += n;
}

static void buf_word(buf *b, uint32_t v)
{
    uint8_t w[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)};
    buf_add(b, w, 4);
}

/* Prints the words of `a` (little-endian, `per` to a line) after `label`. */
static void show_words(const char *label, const uint8_t *a, size_t size, size_t per)
{
    size_t n = size / 4;

    fprintf(stderr, "%s (%zu words):", label, n);
    for (size_t i = 0; i < n && i < 64 * per; i++) {
        const uint8_t *p = a + 4 * i;
        uint32_t v = (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
        fprintf(stderr, "%s%u", i % per == 0 ? "\n  " : " ", v);
    }
    fprintf(stderr, n > 64 * per ? "\n  ...\n" : "\n");
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    uint32_t width = 1 + unit_u8(&in) % 70;
    uint32_t height = 1 + unit_u8(&in) % 70;
    unsigned kind = unit_u8(&in) % 15;
    unsigned flags = unit_u8(&in);
    unsigned color_type = kinds[kind].color_type, bit_depth = kinds[kind].bit_depth;
    unsigned interlaced = flags & 1;
    png_uint_32 transformations = 0;
    size_t header = in.pos;
    png_structp png_ptr;
    buf lib_start = {0}, lib_steps = {0}, lib_rows = {0};
    uint32_t params[6];
    unsigned calls_max;

    if (flags & 2)
        transformations |= PNG_INTERLACE;
    if (flags & 4)
        transformations |= PNG_PACKSWAP;

    png_ptr = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    if (png_ptr == NULL)
        return 0;
    if (setjmp(png_jmpbuf(png_ptr))) {
        png_destroy_read_struct(&png_ptr, NULL, NULL);
        free(lib_start.p);
        free(lib_steps.p);
        free(lib_rows.p);
        unit_fail("rows: libpng reports an error");
    }

    /* The header fields, as png_handle_IHDR sets them (pngrutil.c:933-967). */
    png_ptr->width = width;
    png_ptr->height = height;
    png_ptr->bit_depth = (png_byte)bit_depth;
    png_ptr->interlaced = (png_byte)interlaced;
    png_ptr->color_type = (png_byte)color_type;
    png_ptr->channels = (png_byte)channels_of(color_type);
    png_ptr->pixel_depth = (png_byte)(png_ptr->bit_depth * png_ptr->channels);
    png_ptr->rowbytes = PNG_ROWBYTES(png_ptr->pixel_depth, png_ptr->width);
    png_ptr->transformations = transformations;

    params[0] = width;
    params[1] = height;
    params[2] = color_type;
    params[3] = bit_depth;
    params[4] = interlaced;
    params[5] = transformations;

    png_read_start_row(png_ptr);

    buf_word(&lib_start, png_ptr->pass);
    buf_word(&lib_start, png_ptr->row_number);
    buf_word(&lib_start, png_ptr->num_rows);
    buf_word(&lib_start, png_ptr->iwidth);
    buf_word(&lib_start, png_ptr->maximum_pixel_depth);
    buf_word(&lib_start, png_ptr->transformed_pixel_depth);
    buf_word(&lib_start, (uint32_t)png_ptr->old_big_row_buf_size);
    buf_word(&lib_start, png_ptr->zowner);
    buf_word(&lib_start, (png_ptr->flags & PNG_FLAG_ROW_INIT) != 0);
    buf_word(&lib_start, png_ptr->transformations & PNG_INTERLACE);

    /* The calls (header comment). */
    calls_max = interlaced ? MAX_CALLS : height + 1;
    for (unsigned call = 0; call < calls_max && png_ptr->pass < 7; call++) {
        if (interlaced && (png_ptr->transformations & PNG_INTERLACE) != 0 && png_ptr->pass < 6) {
            unsigned pass = png_ptr->pass;
            png_row_info row_info;
            size_t irowbytes = PNG_ROWBYTES(png_ptr->pixel_depth, png_ptr->iwidth);
            size_t xrowbytes = PNG_ROWBYTES(png_ptr->pixel_depth, png_ptr->iwidth * pass_inc[pass]);
            uint8_t *row = calloc(xrowbytes + SLACK, 1);

            if (row == NULL)
                abort();
            for (size_t i = 0; i < irowbytes; i++)
                row[i] = unit_u8(&in);
            row_info.width = png_ptr->iwidth;
            row_info.rowbytes = irowbytes;
            row_info.color_type = png_ptr->color_type;
            row_info.bit_depth = png_ptr->bit_depth;
            row_info.channels = png_ptr->channels;
            row_info.pixel_depth = png_ptr->pixel_depth;
            png_do_read_interlace(&row_info, row, (int)pass, png_ptr->transformations);
            buf_word(&lib_rows, row_info.width);
            buf_word(&lib_rows, (uint32_t)row_info.rowbytes);
            buf_add(&lib_rows, row, xrowbytes + SLACK);
            free(row);
        }
        png_read_push_finish_row(png_ptr);
        buf_word(&lib_steps, png_ptr->pass);
        buf_word(&lib_steps, png_ptr->row_number);
        buf_word(&lib_steps, png_ptr->num_rows);
        buf_word(&lib_steps, png_ptr->iwidth);
    }
    png_destroy_read_struct(&png_ptr, NULL, NULL);

    /* The oracle's side, and the comparison. */
    {
        lean_object *start = png_rows_lean_start(unit_words(params, 6));
        lean_object *steps = png_rows_lean_steps(unit_words(params, 6));
        lean_object *rows = png_rows_lean_expand(
            unit_words(params, 6),
            unit_bytes(data + header, size - header));
        const char *what = NULL;

        if (!unit_equal(start, lib_start.p, lib_start.size)) {
            fprintf(stderr, "image %ux%u, colour type %u, depth %u, interlaced %u, transformations %#x\n",
                    width, height, color_type, bit_depth, interlaced, (unsigned)transformations);
            show_words("libpng start", lib_start.p, lib_start.size, 10);
            show_words("oracle start", unit_data(start), unit_size(start), 10);
            what = "rows: the start values differ";
        } else if (!unit_equal(steps, lib_steps.p, lib_steps.size)) {
            fprintf(stderr, "image %ux%u, colour type %u, depth %u, interlaced %u, transformations %#x\n",
                    width, height, color_type, bit_depth, interlaced, (unsigned)transformations);
            show_words("libpng steps (pass, row_number, num_rows, iwidth)", lib_steps.p, lib_steps.size, 4);
            show_words("oracle steps (pass, row_number, num_rows, iwidth)", unit_data(steps),
                       unit_size(steps), 4);
            what = "rows: the pass sequence differs";
        } else if (!unit_equal(rows, lib_rows.p, lib_rows.size)) {
            fprintf(stderr, "image %ux%u, colour type %u, depth %u, interlaced %u, transformations %#x\n",
                    width, height, color_type, bit_depth, interlaced, (unsigned)transformations);
            unit_show("libpng rows (width, rowbytes, row buffer, ...)", lib_rows.p, lib_rows.size);
            unit_show("oracle rows (width, rowbytes, row buffer, ...)", unit_data(rows), unit_size(rows));
            what = "rows: an expanded row differs";
        }
        lean_dec(start);
        lean_dec(steps);
        lean_dec(rows);
        free(lib_start.p);
        free(lib_steps.p);
        free(lib_rows.p);
        if (what != NULL)
            unit_fail(what);
    }
    return 0;
}
