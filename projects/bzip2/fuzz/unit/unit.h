/* Helpers for the unit harnesses (fuzz/unit/NAME_diff.c): each compares one internal libbz2
   function with its oracle function, called through a Lean module of its own
   (ffi/Bzip2/Ffi/Unit/NAME.lean). The calls exchange ByteArrays in the format of
   Bzip2.Ffi.Unit.Bytes: numbers as 32-bit little-endian words, an Int as its two's complement.
   Lean's @[export] functions take their arguments owned (the call consumes them) and return an
   owned result, which the caller releases with lean_dec. */
#ifndef BZIP2_UNIT_H
#define BZIP2_UNIT_H

#include <lean/lean.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "bzip2_ffi.h"
#include "bzlib.h"

/* Prints `AFE-FUZZ: <what>` and aborts. `what` names the disagreement in stable words, without
   numbers: the fuzz runner files one task per distinct line. Print the details (which entry,
   both values) before, on lines of their own. */
static inline void unit_fail(const char *what)
{
    fprintf(stderr, "AFE-FUZZ: %s\n", what);
    fflush(stderr);
    abort();
}

/* Starts the harness's Lean module (call from LLVMFuzzerInitialize). */
static inline void unit_init(lean_object *(*initialize_module)(uint8_t))
{
    if (bzip2_ffi_init(initialize_module) != BZ_OK)
        unit_fail("unit: the Lean module did not initialize");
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

/* Byte `i` of the ByteArray `a`; `i` must be below unit_size(a). */
static inline uint8_t unit_byte(lean_object *a, size_t i) { return lean_sarray_cptr(a)[i]; }

/* Word `i` (little-endian) of the ByteArray `a`; `4 * i + 4` must be at most unit_size(a). */
static inline uint32_t unit_word(lean_object *a, size_t i)
{
    const uint8_t *p = lean_sarray_cptr(a) + 4 * i;
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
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

#endif
