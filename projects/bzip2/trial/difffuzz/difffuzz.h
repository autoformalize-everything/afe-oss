/* Helpers for the Rocq–Lean differential fuzzer's harnesses (trial/difffuzz/<function>.c; see
   README.md). A harness compares a Lean Oracle function, compiled by Lean and called through the
   @[export] functions of its module Bzip2.DiffFuzz.<function> (ffi/Bzip2/DiffFuzz/), with the
   Rocq copy of that function (rocqspec/theories/), extracted to OCaml (rocqspec/ocaml/) and
   called through the closures its glue <function>.ml registers with Callback.register.

   The Lean side uses fuzz/unit/unit.h: the ByteArray helpers in the format of
   Bzip2.Ffi.Unit.Bytes, and unit_fail, which prints one `AFE-FUZZ:` line (the fuzz runner's
   signature for the finding) and aborts. This file adds an input reader (difffuzz_input) and
   the OCaml side: starting the OCaml runtime once, and calling a registered closure on ints and
   int arrays. */
#ifndef BZIP2_DIFFFUZZ_H
#define BZIP2_DIFFFUZZ_H

#include <signal.h> /* sigaction: the harnesses are built with -std=gnu11 */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#define CAML_NAME_SPACE
#include <caml/alloc.h>
#include <caml/callback.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>

#include "unit.h"

/* Starts the harness's Lean module and the OCaml runtime (call once, from
   LLVMFuzzerInitialize). The OCaml runtime installs its own SIGSEGV handler (stack overflow
   detection); the handlers libFuzzer and the sanitizers installed are put back, so that a
   crash is still reported as one. */
static inline void difffuzz_init(lean_object *(*initialize_module)(uint8_t))
{
    unit_init(initialize_module);
    static char *ocaml_argv[] = {"difffuzz", NULL};
    struct sigaction segv, bus;
    sigaction(SIGSEGV, NULL, &segv);
    sigaction(SIGBUS, NULL, &bus);
    caml_startup(ocaml_argv);
    sigaction(SIGSEGV, &segv, NULL);
    sigaction(SIGBUS, &bus, NULL);
}

/* The input, read front to back. Past its end the bytes come from a generator seeded with a
   hash of the whole input, not zeros: libFuzzer sees coverage of the harness only (the Lean and
   OCaml code is not instrumented), so its corpus stays a few short inputs, and a short input
   must still give full-size, varied arguments. The same input always gives the same bytes. */
typedef struct {
    const uint8_t *data;
    size_t size, pos;
    uint64_t state;
} difffuzz_input;

static inline difffuzz_input difffuzz_start(const uint8_t *data, size_t size)
{
    uint64_t h = 0xcbf29ce484222325u; /* FNV-1a */
    for (size_t i = 0; i < size; i++)
        h = (h ^ data[i]) * 0x100000001b3u;
    return (difffuzz_input){data, size, 0, h | 1};
}

static inline uint8_t difffuzz_u8(difffuzz_input *in)
{
    if (in->pos < in->size)
        return in->data[in->pos++];
    in->state ^= in->state << 13; /* xorshift64 */
    in->state ^= in->state >> 7;
    in->state ^= in->state << 17;
    return (uint8_t)(in->state >> 56);
}

static inline uint16_t difffuzz_u16(difffuzz_input *in)
{
    uint16_t lo = difffuzz_u8(in);
    return (uint16_t)(lo | (uint16_t)difffuzz_u8(in) << 8);
}

static inline uint32_t difffuzz_u32(difffuzz_input *in)
{
    uint32_t lo = difffuzz_u16(in);
    return lo | (uint32_t)difffuzz_u16(in) << 16;
}

/* An argument of an OCaml call: an int, or an int array of `n` entries. */
typedef struct {
    int is_array;
    int64_t i;
    const int64_t *v;
    size_t n;
} difffuzz_arg;

#define DIFFFUZZ_INT(x) ((difffuzz_arg){0, (int64_t)(x), NULL, 0})
#define DIFFFUZZ_ARRAY(p, len) ((difffuzz_arg){1, 0, (p), (len)})
#define DIFFFUZZ_MAX_ARGS 8

/* Calls the OCaml closure registered as `name` on `args` (at most DIFFFUZZ_MAX_ARGS). Its result
   must be an int array of at most `cap` entries; they are copied to `out`, and their number is
   returned. An OCaml exception, a missing closure or a longer result is a failure: it is
   reported with unit_fail. */
static inline size_t difffuzz_ocaml(const char *name, int nargs, const difffuzz_arg *args,
                                    int64_t *out, size_t cap)
{
    CAMLparam0();
    CAMLlocal1(result);
    CAMLlocalN(vals, DIFFFUZZ_MAX_ARGS);
    const value *closure = caml_named_value(name);
    if (closure == NULL || nargs > DIFFFUZZ_MAX_ARGS) {
        fprintf(stderr, "difffuzz: no OCaml closure %s with %d arguments\n", name, nargs);
        unit_fail("difffuzz: an OCaml closure is missing");
    }
    for (int k = 0; k < nargs; k++) {
        if (!args[k].is_array) {
            vals[k] = Val_long(args[k].i);
            continue;
        }
        vals[k] = args[k].n == 0 ? Atom(0) : caml_alloc(args[k].n, 0);
        for (size_t j = 0; j < args[k].n; j++)
            Store_field(vals[k], j, Val_long(args[k].v[j]));
    }
    result = caml_callbackN_exn(*closure, nargs, vals);
    if (Is_exception_result(result)) {
        fprintf(stderr, "difffuzz: %s raised an OCaml exception\n", name);
        unit_fail("difffuzz: the extracted Rocq copy raised an exception");
    }
    if (Is_long(result))
        unit_fail("difffuzz: the extracted Rocq copy returned no array");
    size_t n = Wosize_val(result);
    if (n > cap) {
        fprintf(stderr, "difffuzz: %s returned %zu entries, at most %zu expected\n", name, n, cap);
        unit_fail("difffuzz: the extracted Rocq copy returned too many entries");
    }
    for (size_t j = 0; j < n; j++)
        out[j] = Long_val(Field(result, j));
    CAMLreturnT(size_t, n);
}

#endif
