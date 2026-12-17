/* Differential fuzzing of the Rocq copy of FUNCTION's Oracle function against the Lean Oracle
   (trial/README.md, "The Rocq–Lean differential fuzzer"). Copy to trial/difffuzz/FUNCTION.c and
   fill in every TODO; BZ2_hbAssignCodes.c is the worked example (README.md, "Adding a harness").

   Lean:  TODO the Oracle function (Bzip2.Oracle....), through bzip2_difffuzz_lean_TODO
          (ffi/Bzip2/DiffFuzz/FUNCTION.lean).
   Rocq:  Bzip2Spec.TODO (rocqspec/theories/TODO.v), extracted to OCaml (rocqspec/ocaml/TODO.ml),
          through the closures of FUNCTION.ml.

   Preconditions: TODO every assumption of the Rocq tracks' theorems about FUNCTION (their
   results records, vst/results/FUNCTION.toml and refinedc/results/FUNCTION.toml, `preconditions`),
   and how the decoding below keeps each.

   Input, read front to back (past its end, bytes from a generator seeded by the input):
     TODO the layout, byte by byte

   Checks, each printing `AFE-FUZZ: FUNCTION: ...` on a disagreement:
     1. TODO what is compared, and on which entries */

#include <stdint.h>
#include <stdio.h>

#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.FUNCTION's @[export] declarations; Lean's name mangling doubles
   every `_` of the module name (BZ2_hbAssignCodes: ..._BZ2__hbAssignCodes). */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_FUNCTION(uint8_t builtin); /* TODO mangle */
extern lean_object *bzip2_difffuzz_lean_TODO(lean_object *input, uint32_t n);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_FUNCTION); /* TODO mangle */
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);

    /* 1. Decode the arguments, inside the preconditions (fold bytes into range with %, never
       skip an input: the Lean and OCaml sides have no coverage instrumentation, so libFuzzer
       steers by this file's branches only). TODO */
    size_t n = difffuzz_u8(&in);
    uint8_t bytes[256];
    int64_t words[256];
    for (size_t i = 0; i < n; i++) {
        bytes[i] = difffuzz_u8(&in);
        words[i] = bytes[i];
    }

    /* 2. The Lean Oracle: arguments and results as ByteArrays (fuzz/unit/unit.h). TODO */
    lean_object *r = bzip2_difffuzz_lean_TODO(unit_bytes(bytes, n), (uint32_t)n);

    /* 3. The Rocq copy: ints and int arrays (difffuzz.h). TODO */
    int64_t rocq[256];
    difffuzz_arg args[] = {DIFFFUZZ_ARRAY(words, n), DIFFFUZZ_INT(n)};
    size_t m = difffuzz_ocaml("FUNCTION.TODO", 2, args, rocq, 256);

    /* 4. Compare: print both values, then fail with stable words (no numbers). TODO */
    if (4 * m != unit_size(r))
        unit_fail("FUNCTION: the Rocq copy and the Lean Oracle return different lengths");
    for (size_t i = 0; i < m; i++)
        if (rocq[i] != (int64_t)unit_word(r, i)) {
            fprintf(stderr, "entry %zu: Rocq %lld, Lean %u\n", i, (long long)rocq[i],
                    unit_word(r, i));
            unit_fail("FUNCTION: TODO and TODO differ");
        }
    lean_dec(r);
    return 0;
}
