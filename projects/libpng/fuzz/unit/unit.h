/* Helpers for the unit harnesses (fuzz/unit/NAME_diff.c): each compares libpng (or the C
   reference application, ../ffi/libpng_app.h) with its Lean counterpart, called through a Lean
   module of its own (../ffi/Png/Ffi/Unit/NAME.lean). The calls exchange ByteArrays in the format
   of Png.Ffi.Unit.Bytes: numbers as 32-bit little-endian words, an Int as its two's complement.
   Lean's @[export] functions take their arguments owned (the call consumes them) and return an
   owned result, which the caller releases with lean_dec. */
#ifndef LIBPNG_UNIT_H
#define LIBPNG_UNIT_H

#include <lean/lean.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libpng_ffi.h"

/* Prints `AFE-FUZZ: <what>` and aborts. `what` names the disagreement in stable words, without
   numbers: the fuzz runner files one task per distinct line. Print the details (which entry,
   both values) before, on lines of their own. */
static inline void unit_fail(const char *what)
{
    fprintf(stderr, "AFE-FUZZ: %s\n", what);
    fflush(stderr);
    abort();
}

/* Starts the harness's Lean module (call from LLVMFuzzerInitialize), given its initializer
   `initialize_libpng_Png_Ffi_Unit_<Name>`: a process starts one Lean module (png_ffi_init). */
static inline void unit_init(lean_object *(*initialize_module)(uint8_t))
{
    if (png_ffi_init(initialize_module) != PNG_FFI_OK)
        unit_fail("unit: the Lean module did not initialize");
}

/* Prints `label: <hex of data[0..size)>` to stderr, the bytes cut at 256 (then `...` and the
   size): for the details lines before unit_fail. */
static inline void unit_show(const char *label, const void *data, size_t size)
{
    const uint8_t *p = data;
    size_t shown = size < 256 ? size : 256;

    fprintf(stderr, "%s (%zu bytes):", label, size);
    for (size_t i = 0; i < shown; i++)
        fprintf(stderr, " %02x", p[i]);
    fprintf(stderr, size > shown ? " ...\n" : "\n");
}

/* Where a harness that supports it writes *libpng's* result instead of comparing it (the golden
   vectors of libpng/tests/golden are recorded this way): when the environment variable `env`
   (`AFE_FUZZ_DUMP`) is set, writes the `size` bytes of `bytes` to the file it names, replacing
   it, and returns 1; the harness then returns 0 without comparing. Without the variable returns
   0 and does nothing. */
static inline int unit_dump(const char *env, const void *bytes, size_t size)
{
    const char *path = getenv(env);
    FILE *f;

    if (path == NULL)
        return 0;
    f = fopen(path, "wb");
    if (f == NULL || (size != 0 && fwrite(bytes, 1, size, f) != size) || fclose(f) != 0)
        unit_fail("unit: cannot write the dump file");
    return 1;
}

/* A fresh ByteArray holding `size` bytes of `data`. */
static inline lean_object *unit_bytes(const void *data, size_t size)
{
    lean_object *a = lean_alloc_sarray(1, size, size);
    if (size != 0)
        memcpy(lean_sarray_cptr(a), data, size);
    return a;
}

/* A fresh ByteArray holding the words `v[0..n)`, little-endian. */
static inline lean_object *unit_words(const uint32_t *v, size_t n)
{
    lean_object *a = lean_alloc_sarray(1, 4 * n, 4 * n);
    uint8_t *p = lean_sarray_cptr(a);
    for (size_t i = 0; i < n; i++) {
        p[4 * i] = (uint8_t)v[i];
        p[4 * i + 1] = (uint8_t)(v[i] >> 8);
        p[4 * i + 2] = (uint8_t)(v[i] >> 16);
        p[4 * i + 3] = (uint8_t)(v[i] >> 24);
    }
    return a;
}

/* The size in bytes of the ByteArray `a`. */
static inline size_t unit_size(lean_object *a) { return lean_sarray_size(a); }

/* The bytes of the ByteArray `a`, valid while `a` is. */
static inline const uint8_t *unit_data(lean_object *a) { return lean_sarray_cptr(a); }

/* Byte `i` of the ByteArray `a`; `i` must be below unit_size(a). */
static inline uint8_t unit_byte(lean_object *a, size_t i) { return lean_sarray_cptr(a)[i]; }

/* Word `i` (little-endian) of the ByteArray `a`; `4 * i + 4` must be at most unit_size(a). */
static inline uint32_t unit_word(lean_object *a, size_t i)
{
    const uint8_t *p = lean_sarray_cptr(a) + 4 * i;
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

/* Whether the ByteArray `a` holds exactly the `size` bytes of `data`. */
static inline int unit_equal(lean_object *a, const void *data, size_t size)
{
    return lean_sarray_size(a) == size &&
           (size == 0 || memcmp(lean_sarray_cptr(a), data, size) == 0);
}

/* Reads the fuzz input front to back; past its end every byte is 0, so any input is valid. */
typedef struct {
    const uint8_t *data;
    size_t size, pos;
} unit_input;

static inline uint8_t unit_u8(unit_input *in)
{
    return in->pos < in->size ? in->data[in->pos++] : 0;
}

static inline uint16_t unit_u16(unit_input *in)
{
    uint16_t lo = unit_u8(in);
    return (uint16_t)(lo | (uint16_t)unit_u8(in) << 8);
}

static inline uint32_t unit_u32(unit_input *in)
{
    uint32_t lo = unit_u16(in);
    return lo | (uint32_t)unit_u16(in) << 16;
}

#endif
