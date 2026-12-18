/* Unit harness `ihdr`: libpng's png_check_IHDR (png.c:1960-2122) against the oracle's
   Png.Oracle.Ihdr.checkIHDR (fuzz/ffi/Png/Ffi/Unit/Ihdr.lean, `png_unit_lean_ihdr`).

   Input layout (unit_input; an input shorter than 13 bytes is skipped, as -max_len=16 keeps the
   fuzzer at 13 to 16 bytes):
     bytes 0-3    width, big-endian, as the IHDR chunk has it (a png_uint_32)
     bytes 4-7    height, big-endian
     byte  8      bit depth
     byte  9      colour type
     byte  10     interlace method
     byte  11     compression method
     byte  12     filter method
     byte  13     the user width limit v: 0 is the default, 1,000,000 (PNG_USER_WIDTH_MAX,
                  pnglibconf.h); otherwise 1 + v, so that limits from 1 to 256 are tried too
     byte  14     the user height limit, the same
   Bytes past the end of the input read as 0 (the default limits).

   What each side is given: a fresh read struct (png_create_read_struct, with an error function
   that longjmps and a warning function that records its text) on which png_set_user_limits sets
   the two limits (pngset.c:1869-1882); the oracle gets PngStruct.init with the same two limits
   in its Config. The seven fields are passed as the C `int`s of png_check_IHDR (png.c:1962-1965),
   each a byte; the oracle takes them as bytes (Ihdr.lean, "Choices").

   Preconditions of png_check_IHDR: a non-NULL read struct whose `mode` and
   `mng_features_permitted` it reads (png.c:2089-2108): a fresh struct has both 0, as the
   oracle's `PngStruct.init` does. It is declared in pngpriv.h (PRIVATE, 1911) but is a global
   symbol of the library (no visibility attribute, no prefix), and is declared again here, since
   pngpriv.h is not for programs.

   Compared: whether png_error was raised (png.c:2120-2121, the message "Invalid IHDR data"), and
   the list of the warnings' texts in order. The result of both sides is the byte 0 or 1 (an
   error), then each warning as a 32-bit little-endian length and its text. */
#include <png.h>
#include <setjmp.h>

#include "unit.h"

extern lean_object *initialize_libpng_Png_Ffi_Unit_Ihdr(uint8_t builtin);
extern lean_object *png_unit_lean_ihdr(lean_object *b);

/* png.c:1960-1965 */
void png_check_IHDR(const void *png_ptr, png_uint_32 width, png_uint_32 height, int bit_depth,
                    int color_type, int interlace_type, int compression_type, int filter_type);

/* The default limits of png_set_user_limits: PNG_USER_WIDTH_MAX and PNG_USER_HEIGHT_MAX. */
#define DEFAULT_LIMIT 1000000u

/* What the warning function recorded: warnings are 4-byte lengths and texts, after one byte for
   the error. A warning that does not fit is a failure of the harness, not of libpng (png_check_IHDR
   gives at most 17 warnings of at most 45 bytes). */
static uint8_t rec[4096];
static size_t rec_size;
static jmp_buf rec_jmp;

static void rec_push(const void *p, size_t n)
{
    if (n > sizeof rec - rec_size)
        unit_fail("ihdr: the harness's record of warnings is full");
    memcpy(rec + rec_size, p, n);
    rec_size += n;
}

static void on_warning(png_structp png_ptr, png_const_charp msg)
{
    uint32_t n = (uint32_t)strlen(msg);
    uint8_t len[4] = {(uint8_t)n, (uint8_t)(n >> 8), (uint8_t)(n >> 16), (uint8_t)(n >> 24)};

    (void)png_ptr;
    rec_push(len, 4);
    rec_push(msg, n);
}

static void on_error(png_structp png_ptr, png_const_charp msg)
{
    (void)png_ptr;
    (void)msg;
    longjmp(rec_jmp, 1);
}

/* Prints a record as `error` and the warnings, one per line. */
static void show(const char *label, const uint8_t *p, size_t n)
{
    size_t i = 1;

    fprintf(stderr, "%s: png_error %s\n", label, n > 0 && p[0] ? "raised" : "not raised");
    while (i + 4 <= n) {
        size_t len = (size_t)p[i] | (size_t)p[i + 1] << 8 | (size_t)p[i + 2] << 16 |
                     (size_t)p[i + 3] << 24;
        if (len > n - i - 4)
            len = n - i - 4;
        fprintf(stderr, "%s: warning \"%.*s\"\n", label, (int)len, p + i + 4);
        i += 4 + len;
    }
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Ihdr);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    uint32_t w, h, limit_w, limit_h;
    uint8_t f[5];
    png_structp png;
    uint32_t words[9];
    lean_object *want;

    if (size < 13)
        return 0;
    w = unit_u32(&in);
    w = w >> 24 | (w >> 8 & 0xff00u) | (w << 8 & 0xff0000u) | w << 24;
    h = unit_u32(&in);
    h = h >> 24 | (h >> 8 & 0xff00u) | (h << 8 & 0xff0000u) | h << 24;
    for (int i = 0; i < 5; i++)
        f[i] = unit_u8(&in);
    limit_w = unit_u8(&in);
    limit_w = limit_w == 0 ? DEFAULT_LIMIT : 1u + limit_w;
    limit_h = unit_u8(&in);
    limit_h = limit_h == 0 ? DEFAULT_LIMIT : 1u + limit_h;

    /* libpng's side. */
    png = png_create_read_struct(PNG_LIBPNG_VER_STRING, NULL, on_error, on_warning);
    if (png == NULL)
        unit_fail("ihdr: png_create_read_struct failed");
    png_set_user_limits(png, limit_w, limit_h);
    rec_size = 1;
    rec[0] = 0;
    if (setjmp(rec_jmp) == 0)
        png_check_IHDR(png, w, h, f[0], f[1], f[2], f[3], f[4]);
    else
        rec[0] = 1;
    png_destroy_read_struct(&png, NULL, NULL);

    /* The oracle's side. */
    words[0] = w;
    words[1] = h;
    for (int i = 0; i < 5; i++)
        words[2 + i] = f[i];
    words[7] = limit_w;
    words[8] = limit_h;
    want = png_unit_lean_ihdr(unit_words(words, 9));

    if (!unit_equal(want, rec, rec_size)) {
        int libpng_error = rec[0] != 0;
        int oracle_error = unit_size(want) > 0 && unit_byte(want, 0) != 0;

        fprintf(stderr, "ihdr: width %u height %u bit depth %u colour type %u interlace %u "
                        "compression %u filter %u, limits %u x %u\n",
                (unsigned)w, (unsigned)h, f[0], f[1], f[2], f[3], f[4], (unsigned)limit_w,
                (unsigned)limit_h);
        show("libpng", rec, rec_size);
        show("oracle", unit_data(want), unit_size(want));
        if (libpng_error && !oracle_error)
            unit_fail("ihdr: libpng rejects and the oracle accepts");
        if (!libpng_error && oracle_error)
            unit_fail("ihdr: libpng accepts and the oracle rejects");
        unit_fail("ihdr: the warnings differ");
    }
    lean_dec(want);
    return 0;
}
