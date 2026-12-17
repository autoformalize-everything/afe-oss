/* Differential fuzzing of Bzip2.Oracle.Stream.Compress.close against
   Bzip2Spec.CompressClose.compress_close (rocqspec/theories/CompressClose.v).

   Preconditions. The VST and RefinedC results are at L0. The harness follows
   the success case of the ProofLib contract (prooflib/fn/BZ2_bzCompressEnd/Spec.lean):
     - Own a writable, nonnull strm whose state field points to a live EState s,
       with s->strm == strm. Own the EState and its nonnull arr1, arr2 and ftab
       buffers as four separate allocations. These are the allocations of a
       successful BZ2_bzCompressInit (bzlib.c:168-187, bzlib.c:203-210).
     - Own strm's bzfree and opaque fields and the allocator resource at a.
       For each p in arr1, arr2, ftab, state, in order, bzfree(opaque, p)
       returns normally, consuming p's allocation resource and transitioning
       the allocator resource by one Alloc.give (bzlib.c:476-479,
       bzlib_private.h:103).
   Each input models these four live allocations with a.live >= 4 and an
   arbitrary optional failure countdown within the wire format below. The
   pointer and callback assumptions fix the abstract success case. The two
   pure functions take only the allocator data that can affect that result.
   The C proof obligations also cover the BZ_PARAM_ERROR guards, clearing
   strm->state, and BZ_OK (bzlib.c:471-474, bzlib.c:481-483).

   Input, little-endian, with input-seeded bytes past the end (difffuzz.h):
     1 byte   mode: bit 0 selects live counts 4..7. Bit 1 adds 2^32 to live.
              Bit 2 selects some instead of none for the failure countdown.
              For some, bit 3 uses the countdown word instead of zero, and
              bit 4 adds 2^32 when bit 3 is set.
     4 bytes  live word, added to 4 (reduced modulo 4 when mode bit 0 is set).
     4 bytes  countdown word.

   Compare the returned live allocation count and the full failure option,
   including its payload when present. Print both results and an
   AFE-FUZZ: BZ2_bzCompressEnd: ... line on disagreement. */

#include <inttypes.h>

#include "difffuzz.h"

extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_BZ2__bzCompressEnd(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_compress_close(uint32_t live_lo, uint32_t live_hi,
                                                       uint32_t has_fail,
                                                       uint32_t fail_lo, uint32_t fail_hi);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_BZ2__bzCompressEnd);
    return 0;
}

/* A natural sent as two 32-bit little-endian words, low word first. */
static uint64_t wide_word(lean_object *bytes, size_t i)
{
    return unit_word(bytes, i) | ((uint64_t)unit_word(bytes, i + 1) << 32);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    uint8_t mode = difffuzz_u8(&in);
    uint32_t live_word = difffuzz_u32(&in);
    uint32_t fail_word = difffuzz_u32(&in);
    uint64_t live = UINT64_C(4) + ((mode & 1) ? live_word % 4 : live_word);
    if (mode & 2)
        live += UINT64_C(1) << 32;
    uint32_t has_fail = (mode & 4) != 0;
    uint64_t fail_in = 0;
    if (has_fail && (mode & 8)) {
        fail_in = fail_word;
        if (mode & 16)
            fail_in += UINT64_C(1) << 32;
    }

    lean_object *r = bzip2_difffuzz_lean_compress_close(
        (uint32_t)live, (uint32_t)(live >> 32), has_fail,
        (uint32_t)fail_in, (uint32_t)(fail_in >> 32));
    difffuzz_arg args[] = {DIFFFUZZ_INT(live), DIFFFUZZ_INT(has_fail), DIFFFUZZ_INT(fail_in)};
    int64_t rocq[3];
    size_t n = difffuzz_ocaml("BZ2_bzCompressEnd.compress_close", 3, args, rocq, 3);
    if (n != 3 || unit_size(r) != 20) {
        fprintf(stderr, "result size: Rocq %zu entries, Lean %zu bytes\n", n, unit_size(r));
        unit_fail("BZ2_bzCompressEnd: unexpected allocator result size");
    }

    uint64_t lean_live = wide_word(r, 0);
    uint32_t lean_has_fail = unit_word(r, 2);
    uint64_t lean_fail_in = wide_word(r, 3);
    if ((uint64_t)rocq[0] != lean_live || rocq[1] != lean_has_fail ||
        (uint64_t)rocq[2] != lean_fail_in) {
        fprintf(stderr, "input: live=%" PRIu64 ", hasFail=%" PRIu32 ", failIn=%" PRIu64 "\n",
                live, has_fail, fail_in);
        fprintf(stderr, "Rocq: live=%" PRId64 ", hasFail=%" PRId64 ", failIn=%" PRId64 "\n",
                rocq[0], rocq[1], rocq[2]);
        fprintf(stderr, "Lean: live=%" PRIu64 ", hasFail=%" PRIu32 ", failIn=%" PRIu64 "\n",
                lean_live, lean_has_fail, lean_fail_in);
        unit_fail("BZ2_bzCompressEnd: Rocq and Lean allocator results differ");
    }
    lean_dec(r);
    return 0;
}
