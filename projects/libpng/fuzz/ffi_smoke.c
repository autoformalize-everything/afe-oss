/* The FFI smoke test: calls each entry point of fuzz/ffi once (more than once where that is what
   shows it works) and exits 0 when all of them do what they should; any other exit status, and a
   line `ffi_smoke: FAILED: ...` for each check that failed, says otherwise.

   1. The C reference application (ffi/libpng_app.h), on the 2x2 grey image of docs/PLAN.md: the
      25 bytes checks/spec/outcome.lean shows; on the 21 quirk witnesses of
      checks/spec/quirks.lean and on `unusedInFinalIdat`: the libpng outcomes of
      checks/spec/decode.lean (the tables below are copied from those two files by a script,
      not typed); and on images this program builds, with every colour type, bit depth,
      interlace method and a few sizes, against the samples they were built from, so that the
      placement of the pixels of every Adam7 pass is checked against the standard's own 8x8
      pattern (png-3.md §8.1), and not against the application's tables.
   2. libpng_app_skip, on headers that claim few and many samples.
   3. zlib behind the two abstract interfaces: Png.Ffi.Zlib.real and Png.Ffi.Zlib.inflate (their
      Lean side, Png.Ffi.Smoke, runs a schedule of calls on them) against zlib called directly
      from this program with the same schedule, on a compressed stream and on its re-encoding in
      stored blocks, and on streams that zlib rejects (each is first run through zlib once, and
      must end with the return code and the message it is named for); and the stored-block
      references (Png.Oracle.Zlib.stored, Png.Decoder.Zlib.stored) against zlib on the stored
      ones. A schedule is a list of calls, each with the length of the input window offered and
      the room for output (Png/Ffi/Smoke.lean says how a run goes and what a record holds). Also
      reset, and two continuations of one state (the interfaces are pure).
   4. The same comparisons on 300 pseudo-random streams (a fixed seed), damaged or not, with
      random schedules.
   5. The words of Png.Ffi.Unit.Bytes against the C helpers of unit/unit.h. */

#include <lean/lean.h>
#include <png.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

#include "libpng_app.h"
#include "libpng_ffi.h"
#include "unit.h"

/* The exports of Png.Ffi.Smoke and Png.Ffi.Unit.Bytes (Lean's own prototypes: the byte arrays
   are owned, the numbers unboxed). */
extern lean_object *initialize_libpng_Png_Ffi_Smoke(uint8_t builtin);
extern lean_object *initialize_libpng_Png_Ffi_Unit_Bytes(uint8_t builtin);
extern lean_object *png_unit_lean_words(lean_object *b);
extern lean_object *png_unit_lean_ints(lean_object *b);
extern lean_object *png_unit_lean_bytes(lean_object *b);
extern lean_object *png_smoke_lean_real(lean_object *z, lean_object *schedule);
extern lean_object *png_smoke_lean_oracle_stored(lean_object *z, lean_object *schedule);
extern lean_object *png_smoke_lean_inflate(lean_object *z, lean_object *schedule);
extern lean_object *png_smoke_lean_decoder_stored(lean_object *z, lean_object *schedule);
extern lean_object *png_smoke_lean_reset(lean_object *z, lean_object *schedule);
extern lean_object *png_smoke_lean_branch_real(lean_object *z, lean_object *a, lean_object *b,
                                               uint32_t k);
extern lean_object *png_smoke_lean_branch_inflate(lean_object *z, lean_object *a, lean_object *b,
                                                  uint32_t k);

static int failures;

static void fail(const char *fmt, ...)
{
    va_list ap;

    fprintf(stderr, "ffi_smoke: FAILED: ");
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    failures++;
}

static void die(const char *what)
{
    fprintf(stderr, "ffi_smoke: %s\n", what);
    exit(2);
}

/* A growable byte string. */
typedef struct {
    uint8_t *p;
    size_t n, cap;
} buf;

static void buf_put(buf *b, const void *data, size_t n)
{
    if (n > b->cap - b->n) {
        size_t cap = b->cap ? b->cap : 256;
        uint8_t *p;
        while (n > cap - b->n)
            cap *= 2;
        p = realloc(b->p, cap);
        if (p == NULL)
            die("out of memory");
        b->p = p;
        b->cap = cap;
    }
    if (n != 0)
        memcpy(b->p + b->n, data, n);
    b->n += n;
}

static void buf_u8(buf *b, unsigned v)
{
    uint8_t c = (uint8_t)v;
    buf_put(b, &c, 1);
}

/* A little-endian word, as unit_words writes one. */
static void buf_word(buf *b, uint32_t v)
{
    buf_u8(b, v);
    buf_u8(b, v >> 8);
    buf_u8(b, v >> 16);
    buf_u8(b, v >> 24);
}

static void buf_be32(buf *b, uint32_t v)
{
    buf_u8(b, v >> 24);
    buf_u8(b, v >> 16);
    buf_u8(b, v >> 8);
    buf_u8(b, v);
}

/* ---- 1. The reference application ------------------------------------------------------ */

struct witness {
    const char *name;
    const uint8_t *data;
    size_t size;
    const uint8_t *want;
    size_t want_size;
};

#define WITNESS(label, name) \
    {label, data_##name, sizeof data_##name, want_##name, sizeof want_##name}

/* checks/spec/decode.lean: `minimal` (74 bytes) and its outcome (25 bytes). */
static const uint8_t data_minimal[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d,
    0x49, 0x48, 0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02,
    0x08, 0x00, 0x00, 0x00, 0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00,
    0x11, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x06, 0x00, 0xf9, 0xff,
    0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76, 0x00, 0xa1, 0x9f, 0x70,
    0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42,
    0x60, 0x82,
};
static const uint8_t want_minimal[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00,
    0x40,
};

/* The 21 quirk witnesses of checks/spec/quirks.lean and `unusedInFinalIdat`, each with the
   outcome of libpng's reference application that checks/spec/decode.lean states for it
   (copied by a script from those files). */
static const uint8_t data_wRejectReservedBit[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x01, 0x74, 0x45, 0x73, 0x74, 0x78,
    0x25, 0x80, 0x8a, 0xe8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01,
    0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76, 0x00,
    0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae,
    0x42, 0x60, 0x82,
};
static const uint8_t want_wRejectReservedBit[] = {
    0x00,
};
static const uint8_t data_wSkipTypeCheckAfterIdat[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x74, 0x65, 0x31, 0x74,
    0x1a, 0x30, 0x53, 0x8b, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42,
    0x60, 0x82,
};
static const uint8_t want_wSkipTypeCheckAfterIdat[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wAllowUnknownBeforeIhdr[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x01, 0x74, 0x65,
    0x53, 0x74, 0x78, 0xbd, 0xff, 0x63, 0x36, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48, 0x44,
    0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01,
    0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76, 0x00,
    0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae,
    0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowUnknownBeforeIhdr[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreTrailingData[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
    0xae, 0x42, 0x60, 0x82, 0x6a, 0x75, 0x6e, 0x6b,
};
static const uint8_t want_wIgnoreTrailingData[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreIendData[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x01, 0x49, 0x45, 0x4e, 0x44,
    0x00, 0xd1, 0x1a, 0x4f, 0xe1,
};
static const uint8_t want_wIgnoreIendData[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreIendCrc[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
    0x00, 0x00, 0x00, 0x00,
};
static const uint8_t want_wIgnoreIendCrc[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreAncillaryCrc[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x03, 0x74, 0x45, 0x58, 0x74, 0x6b,
    0x00, 0x76, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54,
    0x78, 0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01,
    0x76, 0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e,
    0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnoreAncillaryCrc[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wAllowMisplacedAncillary[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x04, 0x67, 0x41, 0x4d, 0x41,
    0x00, 0x00, 0xb1, 0x8f, 0x0b, 0xfc, 0x61, 0x05, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45,
    0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowMisplacedAncillary[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wAllowDuplicateAncillary[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x04, 0x67, 0x41, 0x4d, 0x41, 0x00,
    0x00, 0xb1, 0x8f, 0x0b, 0xfc, 0x61, 0x05, 0x00, 0x00, 0x00, 0x04, 0x67, 0x41, 0x4d,
    0x41, 0x00, 0x00, 0xb1, 0x8f, 0x0b, 0xfc, 0x61, 0x05, 0x00, 0x00, 0x00, 0x11, 0x49,
    0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00,
    0x30, 0x40, 0x01, 0x76, 0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00,
    0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowDuplicateAncillary[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreLateIdat[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x03, 0x74, 0x45, 0x58, 0x74,
    0x6b, 0x00, 0x76, 0xcb, 0x04, 0xf3, 0x90, 0x00, 0x00, 0x00, 0x04, 0x49, 0x44, 0x41,
    0x54, 0x4a, 0x55, 0x4e, 0x4b, 0xfb, 0x09, 0x49, 0x96, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnoreLateIdat[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wTruncatePalette[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x01, 0x03, 0x00, 0x00,
    0x00, 0xce, 0xec, 0xed, 0xc9, 0x00, 0x00, 0x00, 0x09, 0x50, 0x4c, 0x54, 0x45, 0xff,
    0x00, 0x00, 0x00, 0xff, 0x00, 0x00, 0x00, 0xff, 0x2d, 0x4a, 0xcd, 0x8a, 0x00, 0x00,
    0x00, 0x0d, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x02, 0x00, 0xfd, 0xff, 0x00,
    0x40, 0x00, 0x42, 0x00, 0x41, 0x20, 0xb0, 0x99, 0xcb, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wTruncatePalette[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x01, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x02, 0xff, 0x00, 0x00, 0x00, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01,
};
static const uint8_t data_wIgnorePlteInGrey[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x03, 0x50, 0x4c, 0x54, 0x45, 0x01,
    0x02, 0x03, 0x0d, 0x87, 0x64, 0xd5, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54,
    0x78, 0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01,
    0x76, 0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e,
    0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnorePlteInGrey[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreInvalidPlteInRgb[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00,
    0x00, 0x7b, 0x40, 0xe8, 0xdd, 0x00, 0x00, 0x00, 0x04, 0x50, 0x4c, 0x54, 0x45, 0x01,
    0x02, 0x03, 0x04, 0x23, 0xdb, 0x8a, 0xab, 0x00, 0x00, 0x00, 0x12, 0x49, 0x44, 0x41,
    0x54, 0x78, 0x01, 0x01, 0x07, 0x00, 0xf8, 0xff, 0x00, 0x0a, 0x14, 0x1e, 0x28, 0x32,
    0x3c, 0x02, 0x37, 0x00, 0xd3, 0x1d, 0x22, 0xd0, 0xad, 0x00, 0x00, 0x00, 0x00, 0x49,
    0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnoreInvalidPlteInRgb[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x0a, 0x00, 0x14, 0x00, 0x1e, 0x00, 0x28, 0x00, 0x32, 0x00,
    0x3c,
};
static const uint8_t data_wUseBadCrcPlteInRgb[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00,
    0x00, 0x7b, 0x40, 0xe8, 0xdd, 0x00, 0x00, 0x00, 0x03, 0x50, 0x4c, 0x54, 0x45, 0x01,
    0x02, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x49, 0x44, 0x41, 0x54,
    0x78, 0x01, 0x01, 0x07, 0x00, 0xf8, 0xff, 0x00, 0x0a, 0x14, 0x1e, 0x28, 0x32, 0x3c,
    0x02, 0x37, 0x00, 0xd3, 0x1d, 0x22, 0xd0, 0xad, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45,
    0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wUseBadCrcPlteInRgb[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x01, 0x01, 0x02, 0x03, 0x00, 0x00, 0x0a, 0x00, 0x14, 0x00, 0x1e, 0x00, 0x28,
    0x00, 0x32, 0x00, 0x3c,
};
static const uint8_t data_wIgnoreInvalidTrns[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x01, 0x74, 0x52, 0x4e, 0x53, 0x07,
    0xde, 0x82, 0x4d, 0xc5, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78, 0x01,
    0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76, 0x00,
    0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae,
    0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnoreInvalidTrns[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wKeepUnmaskedTrns[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x02, 0x74, 0x52, 0x4e, 0x53, 0x01,
    0x05, 0x1f, 0xe2, 0x08, 0xf6, 0x00, 0x00, 0x00, 0x11, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x9f, 0x70, 0x86, 0xe4, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
    0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wKeepUnmaskedTrns[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x02, 0x01, 0x05, 0x00, 0x10, 0x00, 0x20, 0x00,
    0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreUnmaskedBkgd[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00,
    0x00, 0x7b, 0x40, 0xe8, 0xdd, 0x00, 0x00, 0x00, 0x06, 0x62, 0x4b, 0x47, 0x44, 0x01,
    0x05, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xe7, 0xaa, 0x00, 0x00, 0x00, 0x03, 0x50,
    0x4c, 0x54, 0x45, 0x01, 0x02, 0x03, 0x0d, 0x87, 0x64, 0xd5, 0x00, 0x00, 0x00, 0x12,
    0x49, 0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x07, 0x00, 0xf8, 0xff, 0x00, 0x0a, 0x14,
    0x1e, 0x28, 0x32, 0x3c, 0x02, 0x37, 0x00, 0xd3, 0x1d, 0x22, 0xd0, 0xad, 0x00, 0x00,
    0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wIgnoreUnmaskedBkgd[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x02, 0x00, 0x00, 0x00,
    0x00, 0x01, 0x01, 0x02, 0x03, 0x00, 0x00, 0x0a, 0x00, 0x14, 0x00, 0x1e, 0x00, 0x28,
    0x00, 0x32, 0x00, 0x3c,
};
static const uint8_t data_wAllowExtraImageData[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x13, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x08, 0x00, 0xf7, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x00, 0x00,
    0x02, 0xb8, 0x00, 0xa1, 0x31, 0xe8, 0x3b, 0x99, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45,
    0x4e, 0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowExtraImageData[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wAllowTrailingIdatData[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x12, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x00, 0x75, 0xfa, 0xb9, 0x6a, 0x00, 0x00, 0x00, 0x01, 0x49, 0x44, 0x41,
    0x54, 0x00, 0x28, 0x38, 0x7d, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44,
    0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowTrailingIdatData[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wIgnoreZlibErrorAfterImage[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0xee, 0x6f,
    0x08, 0x75, 0x00, 0x00, 0x00, 0x04, 0x49, 0x44, 0x41, 0x54, 0x01, 0x02, 0x03, 0x04,
    0x7d, 0x5b, 0xc3, 0xd6, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e, 0x44, 0xae, 0x42,
    0x60, 0x82,
};
static const uint8_t want_wIgnoreZlibErrorAfterImage[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};
static const uint8_t data_wAllowIndexBeyondPalette[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x03, 0x00, 0x00,
    0x00, 0xc3, 0xfc, 0x8f, 0xb8, 0x00, 0x00, 0x00, 0x06, 0x50, 0x4c, 0x54, 0x45, 0x09,
    0x09, 0x09, 0x08, 0x08, 0x08, 0x3a, 0x61, 0x96, 0x7e, 0x00, 0x00, 0x00, 0x0e, 0x49,
    0x44, 0x41, 0x54, 0x78, 0x01, 0x01, 0x03, 0x00, 0xfc, 0xff, 0x00, 0x00, 0x05, 0x00,
    0x08, 0x00, 0x06, 0xf0, 0xd6, 0x10, 0xcc, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e,
    0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_wAllowIndexBeyondPalette[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x01, 0x08, 0x03, 0x00, 0x00, 0x00,
    0x00, 0x02, 0x09, 0x09, 0x09, 0x08, 0x08, 0x08, 0x00, 0x00, 0x00, 0x00, 0x05,
};
static const uint8_t data_unusedInFinalIdat[] = {
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0x00, 0x00, 0x00, 0x0d, 0x49, 0x48,
    0x44, 0x52, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00,
    0x00, 0x57, 0xdd, 0x52, 0xf8, 0x00, 0x00, 0x00, 0x12, 0x49, 0x44, 0x41, 0x54, 0x78,
    0x01, 0x01, 0x06, 0x00, 0xf9, 0xff, 0x00, 0x10, 0x20, 0x00, 0x30, 0x40, 0x01, 0x76,
    0x00, 0xa1, 0x00, 0x75, 0xfa, 0xb9, 0x6a, 0x00, 0x00, 0x00, 0x00, 0x49, 0x45, 0x4e,
    0x44, 0xae, 0x42, 0x60, 0x82,
};
static const uint8_t want_unusedInFinalIdat[] = {
    0x01, 0x00, 0x00, 0x00, 0x02, 0x00, 0x00, 0x00, 0x02, 0x08, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x20, 0x00, 0x30, 0x00, 0x40,
};

static const struct witness witnesses[] = {
    WITNESS("rejectReservedBit", wRejectReservedBit),
    WITNESS("skipTypeCheckAfterIdat", wSkipTypeCheckAfterIdat),
    WITNESS("allowUnknownBeforeIhdr", wAllowUnknownBeforeIhdr),
    WITNESS("ignoreTrailingData", wIgnoreTrailingData),
    WITNESS("ignoreIendData", wIgnoreIendData),
    WITNESS("ignoreIendCrc", wIgnoreIendCrc),
    WITNESS("ignoreAncillaryCrc", wIgnoreAncillaryCrc),
    WITNESS("allowMisplacedAncillary", wAllowMisplacedAncillary),
    WITNESS("allowDuplicateAncillary", wAllowDuplicateAncillary),
    WITNESS("ignoreLateIdat", wIgnoreLateIdat),
    WITNESS("truncatePalette", wTruncatePalette),
    WITNESS("ignorePlteInGrey", wIgnorePlteInGrey),
    WITNESS("ignoreInvalidPlteInRgb", wIgnoreInvalidPlteInRgb),
    WITNESS("useBadCrcPlteInRgb", wUseBadCrcPlteInRgb),
    WITNESS("ignoreInvalidTrns", wIgnoreInvalidTrns),
    WITNESS("keepUnmaskedTrns", wKeepUnmaskedTrns),
    WITNESS("ignoreUnmaskedBkgd", wIgnoreUnmaskedBkgd),
    WITNESS("allowExtraImageData", wAllowExtraImageData),
    WITNESS("allowTrailingIdatData", wAllowTrailingIdatData),
    WITNESS("ignoreZlibErrorAfterImage", wIgnoreZlibErrorAfterImage),
    WITNESS("allowIndexBeyondPalette", wAllowIndexBeyondPalette),
    WITNESS("unusedInFinalIdat", unusedInFinalIdat),
};

_Static_assert(sizeof witnesses / sizeof witnesses[0] == 22,
               "the 21 quirk witnesses of checks/spec/quirks.lean and unusedInFinalIdat");

/* Runs the application on `data` and compares its outcome with `want`. */
static void check_app(const char *name, const uint8_t *data, size_t size, const uint8_t *want,
                      size_t want_size)
{
    uint8_t *out = NULL;
    size_t out_size = 0;
    int status = libpng_app_decode(data, size, &out, &out_size);

    if (status != LIBPNG_APP_OK) {
        fail("%s: libpng_app_decode returned %d", name, status);
        return;
    }
    if (out == NULL || out_size != want_size || memcmp(out, want, want_size) != 0) {
        fail("%s: the outcome differs from the expected one", name);
        unit_show("  libpng_app_decode", out, out_size);
        unit_show("  expected         ", want, want_size);
    }
    free(out);
}

/* The samples of the images this program builds: a value for each pixel and channel. */
static unsigned sample_of(int x, int y, int c, int depth, unsigned entries)
{
    unsigned v = ((unsigned)x * 4001 + (unsigned)y * 7919 + (unsigned)c * 3571 + 17) % 65521;

    return entries != 0 ? v % entries : v & ((1u << depth) - 1);
}

static unsigned channels_of(int ctype)
{
    return ctype == 2 ? 3 : ctype == 4 ? 2 : ctype == 6 ? 4 : 1;
}

/* png-3.md §8.1: the pass, 1 to 7, in which each pixel of an 8x8 tile is transmitted. */
static const uint8_t PASS_OF[8][8] = {
    {1, 6, 4, 6, 2, 6, 4, 6}, {7, 7, 7, 7, 7, 7, 7, 7}, {5, 6, 5, 6, 5, 6, 5, 6},
    {7, 7, 7, 7, 7, 7, 7, 7}, {3, 6, 4, 6, 3, 6, 4, 6}, {7, 7, 7, 7, 7, 7, 7, 7},
    {5, 6, 5, 6, 5, 6, 5, 6}, {7, 7, 7, 7, 7, 7, 7, 7},
};

/* One scanline: the filter type 0, then the samples of the pixels `xs[0..n)` of row `y`, packed
   (png-3.md §7.2: the leftmost sample in the high-order bits of a byte; the unused low-order bits
   of the last byte are not specified, and this encoder writes zeros). */
static void emit_row(buf *raw, int y, const int *xs, int n, int depth, int ctype,
                     unsigned entries)
{
    unsigned bits = 0, acc = 0;

    buf_u8(raw, 0);
    for (int i = 0; i < n; i++) {
        for (unsigned c = 0; c < channels_of(ctype); c++) {
            unsigned v = sample_of(xs[i], y, (int)c, depth, entries);
            if (depth == 16) {
                buf_u8(raw, v >> 8);
                buf_u8(raw, v);
            } else if (depth == 8) {
                buf_u8(raw, v);
            } else {
                acc = acc << depth | v;
                bits += (unsigned)depth;
                if (bits == 8) {
                    buf_u8(raw, acc);
                    acc = 0;
                    bits = 0;
                }
            }
        }
    }
    if (bits != 0)
        buf_u8(raw, acc << (8 - bits));
}

static void put_chunk(buf *png, const char *type, const buf *data)
{
    uLong crc = crc32(0, (const Bytef *)type, 4);

    buf_be32(png, (uint32_t)data->n);
    buf_put(png, type, 4);
    buf_put(png, data->p, data->n);
    /* Empty chunks keep the CRC of the type (png-3.md §5.3). A NULL buffer would
       ask crc32 for its initial value. */
    if (data->n != 0)
        crc = crc32(crc, data->p, (uInt)data->n);
    buf_be32(png, (uint32_t)crc);
}

/* Builds the datastream of a w x h image of the given depth and colour type, with a tRNS chunk
   for the types that have one, and the outcome the application must give. */
static void make_image(buf *png, buf *want, int w, int h, int depth, int ctype, int interlaced)
{
    static const uint8_t signature[8] = {0x89, 'P', 'N', 'G', 0x0d, 0x0a, 0x1a, 0x0a};
    unsigned entries = ctype == 3 ? ((1u << depth) < 4 ? (1u << depth) : 4) : 0;
    buf ihdr = {0}, plte = {0}, trns = {0}, raw = {0}, idat = {0}, empty = {0};
    int *xs = malloc((size_t)w * sizeof *xs);
    uLongf idat_size;

    if (xs == NULL)
        die("out of memory");
    buf_be32(&ihdr, (uint32_t)w);
    buf_be32(&ihdr, (uint32_t)h);
    buf_u8(&ihdr, (unsigned)depth);
    buf_u8(&ihdr, (unsigned)ctype);
    buf_u8(&ihdr, 0);
    buf_u8(&ihdr, 0);
    buf_u8(&ihdr, (unsigned)interlaced);

    /* The palette and the tRNS chunk, as the datastream holds them and the outcome shows them. */
    if (ctype == 3) {
        for (unsigned i = 0; i < entries; i++) {
            buf_u8(&plte, 10 + 60 * i);
            buf_u8(&plte, 20 + 30 * i);
            buf_u8(&plte, 30 + 7 * i);
        }
        for (unsigned i = 0; i + 1 < entries; i++)
            buf_u8(&trns, 0x80 >> i);
    } else if (ctype == 0) {
        buf_u8(&trns, 0);
        buf_u8(&trns, depth == 16 ? 0x02 : 1);
    } else if (ctype == 2) {
        for (unsigned i = 1; i <= 3; i++) {
            buf_u8(&trns, depth == 16 ? 0x01 : 0);
            buf_u8(&trns, i);
        }
    }

    /* The filtered scanlines, in the order the datastream has them. */
    if (!interlaced) {
        for (int x = 0; x < w; x++)
            xs[x] = x;
        for (int y = 0; y < h; y++)
            emit_row(&raw, y, xs, w, depth, ctype, entries);
    } else {
        for (int pass = 1; pass <= 7; pass++) {
            for (int y = 0; y < h; y++) {
                int n = 0;
                for (int x = 0; x < w; x++)
                    if (PASS_OF[y % 8][x % 8] == pass)
                        xs[n++] = x;
                if (n != 0)
                    emit_row(&raw, y, xs, n, depth, ctype, entries);
            }
        }
    }
    idat_size = compressBound((uLong)raw.n);
    idat.p = malloc(idat_size);
    idat.cap = idat_size;
    if (idat.p == NULL || compress2(idat.p, &idat_size, raw.p, (uLong)raw.n, 6) != Z_OK)
        die("compress2 failed");
    idat.n = idat_size;

    buf_put(png, signature, 8);
    put_chunk(png, "IHDR", &ihdr);
    if (plte.n != 0)
        put_chunk(png, "PLTE", &plte);
    if (trns.n != 0)
        put_chunk(png, "tRNS", &trns);
    put_chunk(png, "IDAT", &idat);
    put_chunk(png, "IEND", &empty);

    /* The outcome (docs/PLAN.md, "How the decoder and the oracle meet"). */
    buf_u8(want, 1);
    buf_be32(want, (uint32_t)w);
    buf_be32(want, (uint32_t)h);
    buf_u8(want, (unsigned)depth);
    buf_u8(want, (unsigned)ctype);
    buf_u8(want, (unsigned)interlaced);
    buf_be32(want, entries);
    buf_put(want, plte.p, plte.n);
    if (trns.n == 0) {
        buf_u8(want, 0);
    } else {
        buf_u8(want, 1);
        buf_be32(want, (uint32_t)trns.n);
        buf_put(want, trns.p, trns.n);
    }
    for (int y = 0; y < h; y++)
        for (int x = 0; x < w; x++)
            for (unsigned c = 0; c < channels_of(ctype); c++) {
                unsigned v = sample_of(x, y, (int)c, depth, entries);
                buf_u8(want, v >> 8);
                buf_u8(want, v);
            }
    free(xs);
    free(ihdr.p);
    free(plte.p);
    free(trns.p);
    free(raw.p);
    free(idat.p);
}

static int check_images(void)
{
    static const int types[15][2] = {{0, 1}, {0, 2}, {0, 4}, {0, 8}, {0, 16}, {2, 8}, {2, 16},
                                     {3, 1}, {3, 2}, {3, 4}, {3, 8}, {4, 8}, {4, 16}, {6, 8},
                                     {6, 16}};
    static const int sizes[4][2] = {{1, 1}, {2, 3}, {3, 5}, {17, 9}};
    int images = 0;

    for (int t = 0; t < 15; t++)
        for (int s = 0; s < 4; s++)
            for (int interlaced = 0; interlaced <= 1; interlaced++) {
                buf png = {0}, want = {0};
                char name[96];
                snprintf(name, sizeof name, "built image %dx%d, colour type %d, depth %d, %s",
                         sizes[s][0], sizes[s][1], types[t][0], types[t][1],
                         interlaced ? "Adam7" : "not interlaced");
                make_image(&png, &want, sizes[s][0], sizes[s][1], types[t][1], types[t][0],
                           interlaced);
                /* The progressive reader only warns about a bad IEND CRC
                   (pngrutil.c:1098-1103, pngrutil.c:342-353). Check the chunk itself. */
                if (png.n < 12 || memcmp(png.p + png.n - 12,
                                         data_minimal + sizeof data_minimal - 12, 12) != 0)
                    fail("%s: wrong IEND chunk", name);
                check_app(name, png.p, png.n, want.p, want.n);
                free(png.p);
                free(want.p);
                images++;
            }
    return images;
}

/* A header, as libpng_app_skip reads it: the signature, then an IHDR chunk (and a chunk before
   it, when `before` is not zero) for the given dimensions and colour type. */
static buf make_header(uint32_t w, uint32_t h, int ctype, uint32_t ihdr_length, int before)
{
    buf b = {0};

    buf_put(&b, "\x89PNG\r\n\x1a\n", 8);
    if (before) {
        buf_be32(&b, 3);
        buf_put(&b, "teSt", 4);
        buf_put(&b, "abc", 3);
        buf_be32(&b, 0);
    }
    buf_be32(&b, ihdr_length);
    buf_put(&b, "IHDR", 4);
    buf_be32(&b, w);
    buf_be32(&b, h);
    buf_u8(&b, 8);
    buf_u8(&b, (unsigned)ctype);
    buf_u8(&b, 0);
    buf_u8(&b, 0);
    buf_u8(&b, 0);
    buf_be32(&b, 0);
    return b;
}

static int skip_of(uint32_t w, uint32_t h, int ctype, uint32_t ihdr_length, int before)
{
    buf b = make_header(w, h, ctype, ihdr_length, before);
    int skip = libpng_app_skip(b.p, b.n);
    free(b.p);
    return skip;
}

static void check_skip(const char *name, int got, int want)
{
    if (got != want)
        fail("libpng_app_skip: %s gives %d, expected %d", name, got, want);
}

static void check_skips(void)
{
    /* 2^24 samples are allowed, one more is not. */
    check_skip("4096x4096 grey", skip_of(4096, 4096, 0, 13, 0), 0);
    check_skip("4096x4097 grey", skip_of(4096, 4097, 0, 13, 0), 1);
    check_skip("2048x2731 RGB (2^24 + 2048 samples)", skip_of(2048, 2731, 2, 13, 0), 1);
    check_skip("2048x2730 RGB", skip_of(2048, 2730, 2, 13, 0), 0);
    check_skip("1x1 grey", skip_of(1, 1, 0, 13, 0), 0);
    check_skip("0x4294967295", skip_of(0, 0xffffffffu, 6, 13, 0), 0);
    check_skip("2^31-1 x 2^31-1 RGBA", skip_of(0x7fffffffu, 0x7fffffffu, 6, 13, 0), 1);
    check_skip("2^32-1 x 2^32-1 RGBA", skip_of(0xffffffffu, 0xffffffffu, 6, 13, 0), 1);
    check_skip("huge, colour type 1", skip_of(0x7fffffffu, 0x7fffffffu, 1, 13, 0), 0);
    check_skip("huge, IHDR length 12", skip_of(0x7fffffffu, 0x7fffffffu, 0, 12, 0), 0);
    check_skip("huge after a chunk before the IHDR", skip_of(5000, 5000, 0, 13, 1), 1);
    check_skip("small after a chunk before the IHDR", skip_of(50, 50, 0, 13, 1), 0);
    check_skip("no input", libpng_app_skip(NULL, 0), 0);
    check_skip("eight bytes", libpng_app_skip((const uint8_t *)"\x89PNG\r\n\x1a\n", 8), 0);

    buf large = make_header(4096, 4097, 0, 13, 0);
    for (size_t n = 0; n < large.n; n++)
        check_skip("incomplete IHDR", libpng_app_skip(large.p, n), 0);
    check_skip("complete IHDR", libpng_app_skip(large.p, large.n), 1);
    free(large.p);
}

static void check_apps(void)
{
    static const uint8_t not_png[3] = {1, 2, 3};
    static const uint8_t zero[1] = {0};
    uint8_t *out = NULL;
    size_t out_size = 0;
    int images, before = failures;

    /* docs/PLAN.md: the 2x2 grey image, and what the application says of what is no image. */
    check_app("the minimal image", data_minimal, sizeof data_minimal, want_minimal,
              sizeof want_minimal);
    check_app("three bytes", not_png, sizeof not_png, zero, 1);
    check_app("no input", (const uint8_t *)"", 0, zero, 1);
    check_app("the minimal image, cut short", data_minimal, 40, zero, 1);
    check_app("the minimal image, without IEND", data_minimal, sizeof data_minimal - 12, zero, 1);
    for (size_t i = 0; i < sizeof witnesses / sizeof witnesses[0]; i++)
        check_app(witnesses[i].name, witnesses[i].data, witnesses[i].size, witnesses[i].want,
                  witnesses[i].want_size);
    images = check_images();
    printf("ffi_smoke: libpng_app_decode: the 2x2 grey image, the 21 quirk witnesses and "
           "unusedInFinalIdat, and %d built images: %s\n",
           images, failures == before ? "all give the expected outcome" : "NOT all as expected");

    if (libpng_app_decode(NULL, 1, &out, &out_size) != LIBPNG_APP_FAILED || out != NULL ||
        libpng_app_decode(data_minimal, sizeof data_minimal, NULL, &out_size) != LIBPNG_APP_FAILED)
        fail("libpng_app_decode accepts arguments that cannot be a datastream");
    check_skips();
}

/* ---- 3. zlib behind the abstract interfaces ---------------------------------------------- */

/* A run of zlib called directly, as Png.Ffi.Smoke runs an interface: `pos` is the sum of the
   input the calls used, `going` whether the next call is made. */
typedef struct {
    z_stream s;
    size_t pos;
    int going;
} crun;

static void crun_start(crun *r)
{
    memset(r, 0, sizeof *r);
    if (inflateInit2(&r->s, 0) != Z_OK)
        die("inflateInit2 failed");
    r->going = 1;
}

static void crun_fork(crun *to, crun *from)
{
    *to = *from;
    if (inflateCopy(&to->s, &from->s) != Z_OK)
        die("inflateCopy failed");
}

/* The record of a call: for the oracle's interface the return code (as a byte), the input used,
   the output, and `msg`; for the spec's and the decoder's the status (0 for the end of the
   stream, 1 for a call that stopped unfinished, 2 for corrupt data), the input used and the
   output. */
static void crun_calls(crun *r, const uint8_t *z, size_t zn, const uint32_t *sched, size_t from,
                       size_t to, int decoder, buf *log)
{
    for (size_t i = from; i < to && r->going; i++) {
        size_t window = sched[2 * i], room = sched[2 * i + 1];
        size_t avail = window < zn - r->pos ? window : zn - r->pos;
        uint8_t *out = malloc(room != 0 ? room : 1);
        int ret;
        size_t used, written;

        if (out == NULL)
            die("out of memory");
        r->s.next_in = (Bytef *)(z + r->pos);
        r->s.avail_in = (uInt)avail;
        r->s.next_out = out;
        r->s.avail_out = (uInt)room;
        ret = inflate(&r->s, Z_SYNC_FLUSH);
        used = avail - r->s.avail_in;
        written = room - r->s.avail_out;
        if (decoder) {
            buf_u8(log, ret == Z_STREAM_END ? 0 : (ret == Z_OK || ret == Z_BUF_ERROR) ? 1 : 2);
            buf_word(log, (uint32_t)used);
            buf_word(log, (uint32_t)written);
            buf_put(log, out, written);
        } else {
            buf_u8(log, (unsigned)ret);
            buf_word(log, (uint32_t)used);
            buf_word(log, (uint32_t)written);
            buf_put(log, out, written);
            if (r->s.msg == NULL) {
                buf_u8(log, 0);
            } else {
                buf_u8(log, 1);
                buf_word(log, (uint32_t)strlen(r->s.msg));
                buf_put(log, r->s.msg, strlen(r->s.msg));
            }
        }
        r->pos += used;
        r->going = ret == Z_OK || ret == Z_BUF_ERROR;
        r->s.next_in = Z_NULL;
        r->s.next_out = Z_NULL;
        free(out);
    }
}

/* A schedule: `count` calls each of `window` bytes of input and `room` bytes of output. */
struct segment {
    uint32_t window, room, count;
};

static void schedule_of(buf *words, const struct segment *segs, size_t n)
{
    for (size_t i = 0; i < n; i++)
        for (uint32_t j = 0; j < segs[i].count; j++) {
            buf_word(words, segs[i].window);
            buf_word(words, segs[i].room);
        }
}

/* Reports that the Lean log `got` is not the C log `want`: where they differ and what is there. */
static void report_logs(const char *what, lean_object *got, const buf *want)
{
    const uint8_t *g = unit_data(got);
    size_t n = unit_size(got), i = 0;

    while (i < n && i < want->n && g[i] == want->p[i])
        i++;
    fail("%s: the Lean log and the C log differ", what);
    fprintf(stderr, "  lean log %zu bytes, C log %zu bytes, first difference at byte %zu\n", n,
            want->n, i);
    unit_show("  lean log from there", g + i, n - i < 40 ? n - i : 40);
    unit_show("  C log from there   ", want->p + i, want->n - i < 40 ? want->n - i : 40);
}

/* Takes the Lean log `got` (consumed) and compares it with the C log `want`. */
static void expect_log(const char *what, lean_object *got, const buf *want)
{
    if (!unit_equal(got, want->p, want->n))
        report_logs(what, got, want);
    lean_dec(got);
}

static int compared;

/* One stream and one schedule through every interface: `stored` says that the stored-block
   references apply (a stream of stored blocks, or a stream they reject like zlib does). */
static void check_stream(const char *name, const buf *z, const char *sched_name,
                         const struct segment *segs, size_t nsegs, int stored)
{
    char what[160];
    buf words = {0}, oracle = {0}, decoder = {0}, again = {0};
    crun r;
    size_t calls;
    const uint32_t *sched;

    schedule_of(&words, segs, nsegs);
    calls = words.n / 8;
    sched = (const uint32_t *)(void *)words.p;

    crun_start(&r);
    crun_calls(&r, z->p, z->n, sched, 0, calls, 0, &oracle);
    /* reset: the same schedule again from the start, on the state the run ended in. */
    buf_put(&again, oracle.p, oracle.n);
    if (inflateReset2(&r.s, 0) != Z_OK)
        die("inflateReset2 failed");
    r.pos = 0;
    r.going = 1;
    crun_calls(&r, z->p, z->n, sched, 0, calls, 0, &again);
    inflateEnd(&r.s);
    crun_start(&r);
    crun_calls(&r, z->p, z->n, sched, 0, calls, 1, &decoder);
    inflateEnd(&r.s);

    snprintf(what, sizeof what, "%s, %s: Png.Ffi.Zlib.real", name, sched_name);
    expect_log(what, png_smoke_lean_real(unit_bytes(z->p, z->n), unit_bytes(words.p, words.n)),
               &oracle);
    snprintf(what, sizeof what, "%s, %s: Png.Ffi.Zlib.inflate", name, sched_name);
    expect_log(what, png_smoke_lean_inflate(unit_bytes(z->p, z->n), unit_bytes(words.p, words.n)),
               &decoder);
    snprintf(what, sizeof what, "%s, %s: Png.Ffi.Zlib.real with reset", name, sched_name);
    expect_log(what, png_smoke_lean_reset(unit_bytes(z->p, z->n), unit_bytes(words.p, words.n)),
               &again);
    compared += 3;
    if (stored) {
        snprintf(what, sizeof what, "%s, %s: Png.Oracle.Zlib.stored", name, sched_name);
        expect_log(what,
                   png_smoke_lean_oracle_stored(unit_bytes(z->p, z->n),
                                                unit_bytes(words.p, words.n)),
                   &oracle);
        snprintf(what, sizeof what, "%s, %s: Png.Decoder.Zlib.stored", name, sched_name);
        expect_log(what,
                   png_smoke_lean_decoder_stored(unit_bytes(z->p, z->n),
                                                 unit_bytes(words.p, words.n)),
                   &decoder);
        compared += 2;
    }
    free(words.p);
    free(oracle.p);
    free(decoder.p);
    free(again.p);
}

/* Two schedules with the same first `k` calls, continued from one state. The C side makes the
   `k` calls, copies the stream (inflateCopy) and continues each schedule on its own. */
static void check_branches(const char *name, const buf *z)
{
    static const struct segment prefix[] = {{1, 1, 30}};
    static const struct segment tail_a[] = {{1, 1, 700}};
    static const struct segment tail_b[] = {{7, 3, 300}, {65536, 65536, 1}};
    buf a = {0}, b = {0}, want_oracle = {0}, want_decoder = {0}, log_a = {0}, log_b = {0};
    buf base_oracle = {0}, base_decoder = {0};
    crun r, fork, d, dfork;
    const uint32_t *sa, *sb;
    size_t na, nb;
    char what[160];

    schedule_of(&a, prefix, 1);
    schedule_of(&b, prefix, 1);
    schedule_of(&a, tail_a, 1);
    schedule_of(&b, tail_b, 2);
    na = a.n / 8;
    nb = b.n / 8;
    sa = (const uint32_t *)(void *)a.p;
    sb = (const uint32_t *)(void *)b.p;

    crun_start(&r);
    crun_calls(&r, z->p, z->n, sa, 0, 30, 0, &base_oracle);
    crun_fork(&fork, &r);
    crun_calls(&r, z->p, z->n, sa, 30, na, 0, &log_a);
    crun_calls(&fork, z->p, z->n, sb, 30, nb, 0, &log_b);
    inflateEnd(&r.s);
    inflateEnd(&fork.s);
    buf_word(&want_oracle, (uint32_t)(base_oracle.n + log_a.n));
    buf_put(&want_oracle, base_oracle.p, base_oracle.n);
    buf_put(&want_oracle, log_a.p, log_a.n);
    buf_put(&want_oracle, base_oracle.p, base_oracle.n);
    buf_put(&want_oracle, log_b.p, log_b.n);

    free(log_a.p);
    free(log_b.p);
    memset(&log_a, 0, sizeof log_a);
    memset(&log_b, 0, sizeof log_b);
    crun_start(&d);
    crun_calls(&d, z->p, z->n, sa, 0, 30, 1, &base_decoder);
    crun_fork(&dfork, &d);
    crun_calls(&d, z->p, z->n, sa, 30, na, 1, &log_a);
    crun_calls(&dfork, z->p, z->n, sb, 30, nb, 1, &log_b);
    inflateEnd(&d.s);
    inflateEnd(&dfork.s);
    buf_word(&want_decoder, (uint32_t)(base_decoder.n + log_a.n));
    buf_put(&want_decoder, base_decoder.p, base_decoder.n);
    buf_put(&want_decoder, log_a.p, log_a.n);
    buf_put(&want_decoder, base_decoder.p, base_decoder.n);
    buf_put(&want_decoder, log_b.p, log_b.n);

    snprintf(what, sizeof what, "%s, two continuations: Png.Ffi.Zlib.real", name);
    expect_log(what,
               png_smoke_lean_branch_real(unit_bytes(z->p, z->n), unit_bytes(a.p, a.n),
                                          unit_bytes(b.p, b.n), 30),
               &want_oracle);
    snprintf(what, sizeof what, "%s, two continuations: Png.Ffi.Zlib.inflate", name);
    expect_log(what,
               png_smoke_lean_branch_inflate(unit_bytes(z->p, z->n), unit_bytes(a.p, a.n),
                                             unit_bytes(b.p, b.n), 30),
               &want_decoder);
    compared += 2;
    free(a.p);
    free(b.p);
    free(want_oracle.p);
    free(want_decoder.p);
    free(log_a.p);
    free(log_b.p);
    free(base_oracle.p);
    free(base_decoder.p);
}

/* A zlib stream of stored blocks: the header `0x78 0x01`, the payload in blocks of the given
   sizes (the last is final), the Adler-32 of the payload. */
static void stored_stream(buf *z, const uint8_t *payload, size_t n, const size_t *blocks,
                          size_t nblocks)
{
    size_t at = 0;

    buf_u8(z, 0x78);
    buf_u8(z, 0x01);
    for (size_t i = 0; i < nblocks; i++) {
        size_t len = blocks[i];
        buf_u8(z, i + 1 == nblocks);
        buf_u8(z, (unsigned)len);
        buf_u8(z, (unsigned)(len >> 8));
        buf_u8(z, (unsigned)~len);
        buf_u8(z, (unsigned)(~len >> 8));
        buf_put(z, payload + at, len);
        at += len;
    }
    if (at != n)
        die("stored_stream: the blocks do not hold the payload");
    buf_be32(z, (uint32_t)adler32(adler32(0, Z_NULL, 0), payload, (uInt)n));
}

/* A stream the schedules run on, and what zlib does with it when it gets all of it at once: the
   last return code and `msg`, and for a valid stream the data it holds (`payload`, or NULL). */
struct stream_case {
    const char *name;
    const buf *z;
    int stored; /* stored blocks, or what Png.Oracle.Zlib.stored rejects as zlib does */
    int ret;
    const char *msg;
    const uint8_t *payload;
    size_t payload_size;
};

/* Runs zlib once over the whole stream with room for 4096 bytes, and checks that it ends as the
   case says: so that each stream goes down the path it is named for. */
static void check_case(const struct stream_case *c)
{
    uint8_t out[4096];
    z_stream s;
    int ret;

    memset(&s, 0, sizeof s);
    if (inflateInit2(&s, 0) != Z_OK)
        die("inflateInit2 failed");
    s.next_in = c->z->p;
    s.avail_in = (uInt)c->z->n;
    s.next_out = out;
    s.avail_out = sizeof out;
    ret = inflate(&s, Z_SYNC_FLUSH);
    if (ret != c->ret)
        fail("%s: zlib returns %d, expected %d", c->name, ret, c->ret);
    if ((s.msg == NULL) != (c->msg == NULL) || (s.msg != NULL && strcmp(s.msg, c->msg) != 0))
        fail("%s: zlib's message is \"%s\", expected \"%s\"", c->name,
             s.msg != NULL ? s.msg : "(none)", c->msg != NULL ? c->msg : "(none)");
    if (c->payload != NULL &&
        (s.total_out != c->payload_size || memcmp(out, c->payload, c->payload_size) != 0))
        fail("%s: zlib does not give the payload back", c->name);
    inflateEnd(&s);
}

static void check_zlib(void)
{
    int before = failures;
    static const struct segment whole[] = {{65536, 65536, 1}};
    static const struct segment bytes[] = {{1, 1, 800}};
    static const struct segment odd[] = {{13, 5, 400}};
    static const struct segment no_room[] = {{5, 0, 1}, {5, 7, 400}};
    static const struct segment no_input[] = {{4, 100, 1}, {0, 100, 2}, {64, 100, 50}};
    static const struct segment early[] = {{3, 3, 5}};
    static const struct segment small_room[] = {{65536, 16, 100}};
    static const struct {
        const char *name;
        const struct segment *segs;
        size_t n;
    } schedules[] = {
        {"whole", whole, 1},
        {"byte by byte", bytes, 1},
        {"13 in, 5 out", odd, 1},
        {"no room first", no_room, 2},
        {"empty windows", no_input, 3},
        {"stops early", early, 1},
        {"16 bytes of room", small_room, 1},
    };
    static const size_t blocks[] = {250, 350};
    /* A stored block that ends the stream with LEN 3 and NLEN 0 (which is not ~LEN). */
    static const uint8_t bad_nlen_tail[] = {0x01, 0x03, 0x00, 0x00, 0x00, 1, 2, 3};
    uint8_t payload[600];
    uLongf compressed_size = compressBound(sizeof payload);
    buf compressed = {0}, stored = {0};
    buf bad_adler = {0}, bad_header = {0}, bad_method = {0}, bad_window = {0}, bad_nlen = {0};
    buf bad_type = {0}, dict = {0};
    struct stream_case cases[9];
    size_t ncases = 0;

    for (size_t i = 0; i < sizeof payload; i++)
        payload[i] = i % 97 < 50 ? (uint8_t)"abcdefghij"[i % 10] : (uint8_t)(i * 31 + (i >> 3));
    compressed.p = malloc(compressed_size);
    if (compressed.p == NULL ||
        compress2(compressed.p, &compressed_size, payload, sizeof payload, 6) != Z_OK)
        die("compress2 failed");
    compressed.n = compressed_size;
    compressed.cap = compressed_size;
    stored_stream(&stored, payload, sizeof payload, blocks, 2);

    /* Streams zlib rejects, made from the stored one. The two header bytes CMF and FLG must make
       CMF * 256 + FLG a multiple of 31 (RFC 1950 §2.2) for zlib to look at anything else. */
    buf_put(&bad_adler, stored.p, stored.n - 1);
    buf_u8(&bad_adler, stored.p[stored.n - 1] ^ 0x55);
    buf_put(&bad_header, stored.p, stored.n);
    bad_header.p[1] = 0x02; /* 0x7802 = 30722 is not a multiple of 31 */
    buf_put(&bad_method, stored.p, stored.n);
    bad_method.p[0] = 0x79; /* CM 9 */
    bad_method.p[1] = 0x18; /* 0x7918 = 31 * 1000 */
    buf_put(&bad_window, stored.p, stored.n);
    bad_window.p[0] = 0x88; /* CM 8, CINFO 8: a window of 2^16 bytes */
    bad_window.p[1] = 0x1c; /* 0x881c = 31 * 1124 */
    buf_put(&bad_nlen, stored.p, 2);
    buf_put(&bad_nlen, bad_nlen_tail, sizeof bad_nlen_tail);
    buf_put(&bad_type, "\x78\x01\x07\x00\x00", 5); /* BFINAL 1, BTYPE 3 */
    buf_put(&dict, "\x78\x20\x01\x02\x03\x04\x01", 7); /* FDICT, DICTID 0x01020304 */

    /* name, stream, stored references apply, zlib's return code, message, payload */
    cases[ncases++] = (struct stream_case){"compressed stream", &compressed, 0, Z_STREAM_END, NULL,
                                           payload, sizeof payload};
    cases[ncases++] = (struct stream_case){"stored blocks", &stored, 1, Z_STREAM_END, NULL, payload,
                                           sizeof payload};
    cases[ncases++] = (struct stream_case){"wrong Adler-32", &bad_adler, 1, Z_DATA_ERROR,
                                           "incorrect data check", NULL, 0};
    cases[ncases++] = (struct stream_case){"wrong header check", &bad_header, 1, Z_DATA_ERROR,
                                           "incorrect header check", NULL, 0};
    cases[ncases++] = (struct stream_case){"unknown compression method", &bad_method, 1,
                                           Z_DATA_ERROR, "unknown compression method", NULL, 0};
    cases[ncases++] = (struct stream_case){"invalid window size", &bad_window, 1, Z_DATA_ERROR,
                                           "invalid window size", NULL, 0};
    cases[ncases++] = (struct stream_case){"invalid stored block lengths", &bad_nlen, 1,
                                           Z_DATA_ERROR, "invalid stored block lengths", NULL, 0};
    cases[ncases++] = (struct stream_case){"invalid block type", &bad_type, 1, Z_DATA_ERROR,
                                           "invalid block type", NULL, 0};
    cases[ncases++] = (struct stream_case){"preset dictionary", &dict, 1, Z_NEED_DICT, NULL, NULL,
                                           0};

    for (size_t s = 0; s < ncases; s++) {
        check_case(&cases[s]);
        for (size_t k = 0; k < sizeof schedules / sizeof schedules[0]; k++)
            check_stream(cases[s].name, cases[s].z, schedules[k].name, schedules[k].segs,
                         schedules[k].n, cases[s].stored);
        check_branches(cases[s].name, cases[s].z);
    }
    printf("ffi_smoke: zlib %s: %zu streams, %zu schedules, %d logs of the Lean interfaces "
           "compared with zlib's own: %s\n",
           zlibVersion(), ncases, sizeof schedules / sizeof schedules[0], compared,
           failures == before ? "all equal" : "NOT all equal");
    free(compressed.p);
    free(stored.p);
    free(bad_adler.p);
    free(bad_header.p);
    free(bad_method.p);
    free(bad_window.p);
    free(bad_nlen.p);
    free(bad_type.p);
    free(dict.p);
}

/* A fixed-seed pseudo-random run (xorshift64): streams made of random stored blocks, or by zlib
   from random data, each left whole or damaged in one way, and schedules of random windows and
   room, through the same comparisons. The stored references are compared on the stored streams
   whose damage leaves them stored from the first block on: a cut, one of the two header bytes
   replaced, a changed byte of the trailer. */
static uint64_t prng_state = 0x243f6a8885a308d3ull;

static uint32_t prng_below(uint32_t n)
{
    prng_state ^= prng_state << 13;
    prng_state ^= prng_state >> 7;
    prng_state ^= prng_state << 17;
    return n != 0 ? (uint32_t)(prng_state >> 11) % n : 0;
}

static void check_random(void)
{
    static const uint32_t windows[] = {0, 1, 2, 3, 4, 5, 7, 13, 64, 100, 1000, 65536};
    static const uint32_t rooms[] = {0, 1, 2, 3, 5, 7, 16, 100, 1000, 65536};
    const int streams = 300;
    int before = failures, with_stored = 0, damaged = 0;

    for (int it = 0; it < streams; it++) {
        size_t n = prng_below(4) == 0 ? prng_below(10) : prng_below(3000);
        uint8_t *payload = malloc(n + 1);
        unsigned shape = prng_below(3);
        int is_stored = prng_below(2) == 0;
        int damage = (int)prng_below(6);
        int stored_ok = is_stored && damage != 1 && damage != 5;
        buf z = {0};
        struct segment segs[7];
        size_t nsegs = 1 + prng_below(5);
        char name[64];

        if (payload == NULL)
            die("out of memory");
        for (size_t i = 0; i < n; i++)
            payload[i] = shape == 0 ? (uint8_t)prng_below(256)
                         : shape == 1 ? (uint8_t)"abcab"[i % 5] : (uint8_t)(i / 7);
        if (is_stored) {
            size_t blocks[64], nblocks = 0, left = n;
            while (nblocks < 63 && left > 0 && prng_below(5) != 0) {
                size_t len = prng_below(4) == 0 ? 0 : prng_below((uint32_t)left + 1);
                blocks[nblocks++] = len;
                left -= len;
            }
            blocks[nblocks++] = left;
            stored_stream(&z, payload, n, blocks, nblocks);
        } else {
            uLongf size = compressBound((uLong)n);
            int level = (int)prng_below(10);

            z.p = malloc(size);
            z.cap = size;
            if (z.p == NULL || compress2(z.p, &size, payload, (uLong)n, level) != Z_OK)
                die("compress2 failed");
            z.n = size;
        }
        /* 0: whole; 1: a bit of a random byte flipped; 2: cut; 3: a header byte replaced; 4: a
           byte of the trailer changed; 5: a random byte after the header replaced */
        if (damage == 1)
            z.p[prng_below((uint32_t)z.n)] ^= (uint8_t)(1u << prng_below(8));
        else if (damage == 2)
            z.n = prng_below((uint32_t)z.n);
        else if (damage == 3)
            z.p[prng_below(2)] = (uint8_t)prng_below(256);
        else if (damage == 4)
            z.p[z.n - 1 - prng_below(4)] ^= (uint8_t)(1 + prng_below(255));
        else if (damage == 5)
            z.p[2 + prng_below((uint32_t)z.n - 2)] = (uint8_t)prng_below(256);
        damaged += damage != 0;
        with_stored += stored_ok;

        /* The last segment gives every stream a chance to end. */
        for (size_t k = 0; k < nsegs; k++) {
            segs[k].window = windows[prng_below(sizeof windows / sizeof windows[0])];
            segs[k].room = rooms[prng_below(sizeof rooms / sizeof rooms[0])];
            segs[k].count = 1 + prng_below(is_stored ? 60 : 200);
        }
        segs[nsegs] = (struct segment){65536, 65536, 3};
        snprintf(name, sizeof name, "random %s stream %d, damage %d",
                 is_stored ? "stored" : "compressed", it, damage);
        check_stream(name, &z, "random schedule", segs, nsegs + 1, stored_ok);
        if (it % 5 == 0)
            check_branches(name, &z);
        free(z.p);
        free(payload);
    }
    printf("ffi_smoke: zlib: %d random streams (%d damaged, %d also against the stored "
           "references), fixed seed: %s\n",
           streams, damaged, with_stored, failures == before ? "all equal" : "NOT all equal");
}

/* ---- 4. The wire format of the unit harnesses -------------------------------------------- */

static void check_format(void)
{
    static const uint32_t v[] = {0, 1, 0xdeadbeefu, 0xffffffffu, 7};
    static const uint8_t bytes_of_v[] = {0x00, 0x01, 0xef, 0xff, 0x07};
    lean_object *a = unit_words(v, 5), *r;
    uint8_t partial[23];

    /* Words that make a round trip: `words` reads what `unit_words` writes, and `ofNats` and
       `ofInts` write it again. */
    r = png_unit_lean_words(unit_words(v, 5));
    if (!unit_equal(r, unit_data(a), unit_size(a)))
        fail("Png.Ffi.Unit.Bytes.words and unit_words disagree");
    lean_dec(r);
    r = png_unit_lean_ints(unit_words(v, 5));
    if (!unit_equal(r, unit_data(a), unit_size(a)))
        fail("Png.Ffi.Unit.Bytes.ofInts of ints, and unit_words, disagree");
    lean_dec(r);
    r = png_unit_lean_bytes(unit_words(v, 5));
    if (!unit_equal(r, bytes_of_v, sizeof bytes_of_v))
        fail("Png.Ffi.Unit.Bytes.ofSmallNats and unit_words disagree");
    lean_dec(r);
    /* A trailing partial word is dropped. */
    memcpy(partial, unit_data(a), 20);
    partial[20] = 1;
    partial[21] = 2;
    partial[22] = 3;
    r = png_unit_lean_words(unit_bytes(partial, sizeof partial));
    if (!unit_equal(r, unit_data(a), unit_size(a)))
        fail("Png.Ffi.Unit.Bytes.words keeps a trailing partial word");
    lean_dec(r);
    for (size_t i = 0; i < 5; i++)
        if (unit_word(a, i) != v[i])
            fail("unit_word %zu", i);
    lean_dec(a);
}

int main(void)
{
    if (strcmp(png_get_libpng_ver(NULL), PNG_LIBPNG_VER_STRING) != 0 ||
        zlibVersion()[0] != ZLIB_VERSION[0])
        die("the libraries are not the versions of the headers");
    if (png_ffi_init(initialize_libpng_Png_Ffi_Smoke) != PNG_FFI_OK)
        die("the Lean module did not initialize");
    /* A second call with the same initializer does nothing; another initializer, or none, is
       refused. */
    if (png_ffi_init(initialize_libpng_Png_Ffi_Smoke) != PNG_FFI_OK ||
        png_ffi_init(initialize_libpng_Png_Ffi_Unit_Bytes) != PNG_FFI_ERROR ||
        png_ffi_init(NULL) != PNG_FFI_ERROR)
        fail("png_ffi_init: a second start");
    printf("ffi_smoke: libpng %s, zlib %s\n", png_get_libpng_ver(NULL), zlibVersion());

    check_apps();
    check_zlib();
    check_random();
    check_format();

    lean_finalize_task_manager();
    if (failures != 0) {
        fprintf(stderr, "ffi_smoke: %d check(s) failed\n", failures);
        return 1;
    }
    puts("ffi_smoke: ok");
    return 0;
}
