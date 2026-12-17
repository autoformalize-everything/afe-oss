/* Differential fuzzing of the Rocq copy of BZ2_hbAssignCodes' Oracle function against the Lean
   Oracle (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Compress.Huffman.assignCodes, through bzip2_difffuzz_lean_assign_codes
          (ffi/Bzip2/DiffFuzz/BZ2_hbAssignCodes.lean).
   Rocq:  Bzip2Spec.AssignCodes (rocqspec/theories/AssignCodes.v), extracted to OCaml
          (rocqspec/ocaml/AssignCodes.ml), through the closures of BZ2_hbAssignCodes.ml.

   The inputs stay within the preconditions of the VST and RefinedC proofs of BZ2_hbAssignCodes
   (vst/README.md and refinedc/README.md, "What is proved"): 0 <= minLen <= maxLen <= 20,
   alphaSize <= 258, alphaSize at most the length of `length` and of `code`, and `length` holds
   bytes. Input, read front to back; past its end the bytes come from a generator seeded by the
   input (difffuzz.h), so every input gives full-size arguments:
     2 bytes  alphaSize a = u16 % 259: 0..258
     1 byte   minLen mn = u8 % 21: 0..20
     1 byte   maxLen mx = mn + u8 % (21 - mn): mn..20
     1 byte   bits 0-1: how the lengths are drawn from their bytes: 0 any byte 0..255; 1 and 3
              byte % 22 (around the range, to make both hits and misses common); 2 mn + byte %
              (mx - mn + 1), every symbol coded, as sendMTFValues calls it (compress.c:480-489);
              bits 2-3: e = 0..3, the entries of `length` and `code` past alphaSize
     5 bytes  per symbol, a + e of them: its length (1 byte, drawn as above), then the initial
              value of its `code` entry (4 bytes, a little-endian int32)

   Checks, each printing `AFE-FUZZ: BZ2_hbAssignCodes: ...` on a disagreement:
     1. assign_codes L mn mx, the copy of the Oracle function (from zeros), equals the Oracle's
        assignCodes L mn mx, on L = the first a lengths: every entry.
     2. (ac_before L' a mn (mx + 1) (c, 0)).1, the statement the VST and RefinedC proofs give the
        C function (on all a + e lengths L' and the initial code array c), agrees with the
        Oracle's assignCodes on the first a lengths, at every symbol i < a whose length is in
        mn..mx. This is the lemma refinedc/README.md lists as not done (the analogue of
        PR #62's outerFold_eq_assignCodes), checked here by testing. */

#include <stdint.h>
#include <stdio.h>

#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.BZ2_hbAssignCodes's @[export] declarations; Lean's name
   mangling doubles the `_` of a module name. */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbAssignCodes(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_assign_codes(lean_object *length, uint32_t min_len,
                                                     uint32_t max_len);

#define MAX_ALPHA 258
#define MAX_EXTRA 3

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbAssignCodes);
    return 0;
}

static void report(const char *what, size_t i, int64_t rocq, uint32_t lean, size_t a, int mn,
                   int mx, int len)
{
    fprintf(stderr, "symbol %zu (length %d, alphaSize %zu, minLen %d, maxLen %d): Rocq %lld, "
            "Lean %u\n", i, len, a, mn, mx, (long long)rocq, lean);
    unit_fail(what);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    size_t a = difffuzz_u16(&in) % (MAX_ALPHA + 1);
    int mn = difffuzz_u8(&in) % 21;
    int mx = mn + difffuzz_u8(&in) % (21 - mn);
    uint8_t mode = difffuzz_u8(&in);
    size_t total = a + ((mode >> 2) & 3);
    uint8_t length[MAX_ALPHA + MAX_EXTRA];
    int64_t length64[MAX_ALPHA + MAX_EXTRA], code[MAX_ALPHA + MAX_EXTRA];
    for (size_t i = 0; i < total; i++) {
        uint8_t b = difffuzz_u8(&in);
        switch (mode & 3) {
        case 0: length[i] = b; break;
        case 2: length[i] = (uint8_t)(mn + b % (mx - mn + 1)); break;
        default: length[i] = b % 22; break;
        }
        length64[i] = length[i];
        code[i] = (int32_t)difffuzz_u32(&in);
    }

    lean_object *r = bzip2_difffuzz_lean_assign_codes(unit_bytes(length, a), (uint32_t)mn,
                                                      (uint32_t)mx);
    if (unit_size(r) != 4 * a)
        unit_fail("BZ2_hbAssignCodes: the Lean Oracle returned a wrong number of codes");

    /* 1. assign_codes against assignCodes, every entry. */
    int64_t rocq[MAX_ALPHA + MAX_EXTRA];
    difffuzz_arg args1[] = {DIFFFUZZ_ARRAY(length64, a), DIFFFUZZ_INT(mn), DIFFFUZZ_INT(mx)};
    size_t n = difffuzz_ocaml("BZ2_hbAssignCodes.assign_codes", 3, args1, rocq, total);
    if (n != a)
        unit_fail("BZ2_hbAssignCodes: assign_codes returned a wrong number of codes");
    for (size_t i = 0; i < a; i++)
        if (rocq[i] != (int64_t)unit_word(r, i))
            report("BZ2_hbAssignCodes: assign_codes and assignCodes differ", i, rocq[i],
                   unit_word(r, i), a, mn, mx, length[i]);

    /* 2. ac_before, as the proofs state the C function, against assignCodes on coded symbols. */
    difffuzz_arg args2[] = {DIFFFUZZ_ARRAY(length64, total), DIFFFUZZ_INT(a), DIFFFUZZ_INT(mn),
                            DIFFFUZZ_INT(mx), DIFFFUZZ_ARRAY(code, total)};
    n = difffuzz_ocaml("BZ2_hbAssignCodes.ac_before_code", 5, args2, rocq, total);
    if (n != total)
        unit_fail("BZ2_hbAssignCodes: ac_before returned a wrong number of codes");
    for (size_t i = 0; i < a; i++)
        if (length[i] >= mn && length[i] <= mx && rocq[i] != (int64_t)unit_word(r, i))
            report("BZ2_hbAssignCodes: ac_before and assignCodes differ", i, rocq[i],
                   unit_word(r, i), a, mn, mx, length[i]);

    lean_dec(r);
    return 0;
}
