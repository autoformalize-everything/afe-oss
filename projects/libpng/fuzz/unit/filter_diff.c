/* filter_diff: libpng's read filters (png_read_filter_row, pngrutil.c:4162-4177) against
   Png.Oracle.Filter.readFilterRow (Png.Ffi.Unit.Filter, the Lean side).

   Input, front to back (unit_input, zeros past the end, so a short input is padded):
     1 byte    filter type, taken modulo 8, so that 0 (none) and 5 to 7 (no filter) are tried too
     1 byte    pixel_depth: the value modulo 9 indexes 1, 2, 4, 8, 16, 24, 32, 48, 64
     2 bytes   rowbytes, little-endian: 1 + (value modulo 2048), raised to (pixel_depth + 7) / 8
               where that is more
     rowbytes  bytes of the row
     rowbytes  bytes of the previous row
   Every input fits the layout, so none is skipped; a file of corpus/seed is some such input.

   What each side is given: the same filter type, the same png_row_info (width = rowbytes * 8 /
   pixel_depth, rowbytes, pixel_depth; the colour type, bit depth and channels are 0, no
   routine reads them), the same row and the same previous row, neither with a filter byte. libpng
   gets a png_struct whose read_filter[0] is cleared before every call, so that
   png_init_filter_functions picks the routine from this input's pixel_depth (pngrutil.c:4172-4173,
   4125-4147; the harness sets pp->pixel_depth, which that function reads at pngrutil.c:4137), and
   the row and the previous row each in a malloc'd buffer of exactly rowbytes bytes, so that
   AddressSanitizer sees any access past it. The comparison is of the row bytes that come back.

   Preconditions of the C function, which the layout keeps:
   - pp->pixel_depth and row_info->pixel_depth are the same (the routines read the latter, the
     table is chosen from the former);
   - row and prev_row hold rowbytes bytes: every routine reads and writes up to rowbytes bytes
     (pngrutil.c:3973-3977, 3989-3993, 4006-4020, 4027-4122);
   - rowbytes is at least bpp = (pixel_depth + 7) / 8: png_read_filter_row_avg computes
     istop = rowbytes - bpp as an unsigned size_t (pngrutil.c:4004),
     png_read_filter_row_paeth_multibyte_pixel computes rp_end + (rowbytes - bpp) likewise
     (pngrutil.c:4091); its loop at pngrutil.c:4093-4122 then reads bpp bytes back from the
     current byte of the row and of the previous row (pngrutil.c:4097-4098), which is inside
     both once the first pixel is done (pngrutil.c:4084-4088);
   - rowbytes is at least 1: png_read_filter_row_paeth_1byte_pixel reads the first byte before
     it tests the row's end (pngrutil.c:4031-4033).
   The previous row is never written by the routines; the harness checks that too. */
/* pngpriv.h (build/upstream/, on the include path) comes first: it refuses to follow png.h
   (pngpriv.h:33-35) and includes png.h and pngstruct.h itself. */
#include "pngpriv.h"

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "unit.h"

extern lean_object *initialize_libpng_Png_Ffi_Unit_Filter(uint8_t builtin);
extern lean_object *png_filter_lean_row(lean_object *params, lean_object *row, lean_object *prev);

#define MAX_ROWBYTES 2048

static png_structp png_ptr;

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Filter);
    png_ptr = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, NULL, NULL);
    if (png_ptr == NULL)
        unit_fail("filter: cannot create a png_struct");
    return 0;
}

static void show_case(unsigned filter, unsigned pixel_depth, size_t rowbytes, const uint8_t *row,
                      const uint8_t *prev)
{
    fprintf(stderr, "filter %u, pixel_depth %u, rowbytes %zu\n", filter, pixel_depth, rowbytes);
    unit_show("row", row, rowbytes);
    unit_show("previous row", prev, rowbytes);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    static const unsigned depths[9] = {1, 2, 4, 8, 16, 24, 32, 48, 64};
    unit_input in = {data, size, 0};
    unsigned filter = unit_u8(&in) % 8;
    unsigned pixel_depth = depths[unit_u8(&in) % 9];
    size_t bpp = (pixel_depth + 7) / 8;
    size_t rowbytes = 1 + unit_u16(&in) % MAX_ROWBYTES;
    uint8_t *row, *prev, *orig_row, *orig_prev;
    png_row_info info;
    uint32_t params[4];
    lean_object *oracle;

    if (rowbytes < bpp)
        rowbytes = bpp;
    row = malloc(rowbytes);
    prev = malloc(rowbytes);
    orig_row = malloc(rowbytes);
    orig_prev = malloc(rowbytes);
    if (row == NULL || prev == NULL || orig_row == NULL || orig_prev == NULL)
        abort();
    for (size_t i = 0; i < rowbytes; i++)
        orig_row[i] = unit_u8(&in);
    for (size_t i = 0; i < rowbytes; i++)
        orig_prev[i] = unit_u8(&in);
    memcpy(row, orig_row, rowbytes);
    memcpy(prev, orig_prev, rowbytes);

    memset(&info, 0, sizeof info);
    info.width = (png_uint_32)(rowbytes * 8 / pixel_depth);
    info.rowbytes = rowbytes;
    info.pixel_depth = (png_byte)pixel_depth;

    /* libpng: a png_struct that has not picked its routines yet (pngrutil.c:4172-4173). */
    png_ptr->pixel_depth = (png_byte)pixel_depth;
    png_ptr->read_filter[0] = NULL;
    png_read_filter_row(png_ptr, &info, row, prev, (int)filter);

    /* The oracle: params are the filter, pixel_depth, rowbytes and width. */
    params[0] = filter;
    params[1] = pixel_depth;
    params[2] = (uint32_t)rowbytes;
    params[3] = info.width;
    oracle = png_filter_lean_row(unit_words(params, 4), unit_bytes(orig_row, rowbytes),
                                 unit_bytes(orig_prev, rowbytes));

    if (!unit_equal(oracle, row, rowbytes)) {
        show_case(filter, pixel_depth, rowbytes, orig_row, orig_prev);
        unit_show("libpng's row", row, rowbytes);
        unit_show("oracle's row", unit_data(oracle), unit_size(oracle));
        unit_fail("filter: the oracle's row differs from libpng's");
    }
    if (memcmp(prev, orig_prev, rowbytes) != 0) {
        show_case(filter, pixel_depth, rowbytes, orig_row, orig_prev);
        unit_show("libpng's previous row", prev, rowbytes);
        unit_fail("filter: libpng changed the previous row");
    }

    lean_dec(oracle);
    free(row);
    free(prev);
    free(orig_row);
    free(orig_prev);
    return 0;
}
