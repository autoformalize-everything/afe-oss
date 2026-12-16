/* Differential fuzzing of the Rocq copy of mainGtU's Oracle function against the Lean Oracle
   (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Compress.MainSort.gt, private to its module, so by its compiled symbol
          (ffi/Bzip2/DiffFuzz/mainGtU.lean says why), through bzip2_difffuzz_lean_gt.
   Rocq:  Bzip2Spec.Gt.main_gt (rocqspec/theories/Gt.v), extracted to OCaml
          (rocqspec/ocaml/Gt.ml), through the closure of mainGtU.ml.
   C:     mainGtU itself (upstream/blocksort.c:345-469), from blocksort.c included below.

   Preconditions. Neither Rocq track has a theorem about mainGtU yet (vst/results/mainGtU.toml
   and refinedc/results/mainGtU.toml are at L0, with no preconditions). So the harness keeps the
   conditions under which mainGtU has no undefined behaviour and computes the Oracle's gt (Gt.v's
   header derives them). The bounds on nblock and on the places are tight: with nblock = 7, or a
   place of nblock + 15, a run of equal rotations reads past the arrays. In the words of a
   proof, with i1, i2, nblock and budget mainGtU's arguments (budget the Int32 *budget holds),
   block the bytes that block points to and quadrant the UInt16s that quadrant points to, as
   lists of Z:
     - 8 <= nblock and nblock + 8 <= 2^31 - 1 (k = nblock + 8 is an Int32, blocksort.c:408).
       Every caller has nblock >= 10000 (blocksort.c:1044-1045, 1068); 8 is what mainGtU needs
       to stay in its arrays. nblock is drawn in 8..40, 8..256 or 8..1024, where long runs of
       rounds and places brought back into the block are common, or, for one input in 4096
       (by a hash of it), in 65536..65791: a block as long as the callers', whose overshoot
       places are past 2^16 (below);
     - length block = nblock + 34, every entry in 0..255; length quadrant = nblock + 34, every
       entry in 0..65535 (34 = BZ_N_OVERSHOOT, the entries after the block that mainSort fills,
       blocksort.c:795-798). The harness passes exactly nblock + 34 of each, a uint8_t and a
       uint16_t, the C's in allocations of exactly that size, so that AddressSanitizer reports
       any read past them. Their values are free: mainGtU and gt are functions of them, whether
       or not the overshoot repeats the block's start as mainSort makes it (a mode bit below);
     - 0 <= i1 <= nblock + 14, 0 <= i2 <= nblock + 14 and i1 <> i2 (blocksort.c:358): a caller
       passes a place of the block plus a depth d <= 15 (blocksort.c:514-515, 649-650). Both
       are drawn in 0..nblock + 14 (below), and i2 moves on by one if it equals i1;
     - -2^31 + nblock / 8 + 2 <= budget <= 2^31 - 1: *budget falls by one per round, at most
       nblock / 8 + 2 times (Gt.v, main_gt_budget). budget is drawn in that range.
   The statement a proof makes under these, which check 2 tests: mainGtU returns
   (main_gt block quadrant nblock i1 i2 budget).1 (True is 1, False 0) and leaves
   *budget = (main_gt block quadrant nblock i1 i2 budget).2.

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments. The patterns make long runs of equal
   rotations common, which random bytes almost never give: they reach the rounds, the places
   brought back into the block, and the end of the loop. With total = nblock + 34 and
   r = nblock + 15 (the number of places a caller passes):
     1 byte   mode: bits 0-1, nblock: 0 and 1, 8 + u % 33 (8..40, where the places wrap around
              often); 2, 8 + u % 249 (8..256); 3, 8 + u % 1017 (8..1024); u the 2 bytes below.
              But if the input has 4 bytes or more and the top 12 bits of its 32-bit FNV-1a
              hash are 0 (one such input in 4096), a large block: nblock = 2^16 + u % 256
              (65536..65791). Not shorter inputs: libFuzzer runs the 256 inputs of one byte
              again and again, and one of them, 05, would be a large block.
              Bits 2-4, the block's pattern; bits 5-7, the quadrant's pattern
     1 byte   mode2: bits 0-2, how i1 and i2 are drawn; bits 3-4, how budget is drawn;
              bit 5, block[nblock + t] = block[t] for t < 34, as mainSort makes it
              (blocksort.c:795-796), before the changes; bit 6, the same for quadrant, as
              mainSort keeps it once it fills the quadrant (blocksort.c:1000-1001);
              bit 7, i1 and i2 swapped
     2 bytes  u, for nblock
     block, by its pattern:
              0, 6  1 byte per entry
              1     1 byte per 8 entries: each entry one bit, 0 or 1
              2, 7  1 byte c: every entry c
              3     1 byte p' and p = 1 + p' % 8 bytes s: entry t is s[t % p]
              4     1 byte per 4 entries: each entry two bits, 0..3
              5     2 bytes c, e and 2 bytes m: entry t is c for t < m % total, then e
     1 byte   changes to the block, byte % 4 of them: each 2 bytes, the place % total, and
              1 byte, its value
     quadrant, by its pattern:
              0, 4  every entry 0
              1, 7  2 bytes per entry
              2     1 byte per 8 entries: each entry 0 or 1
              3     2 bytes c: every entry c
              5     1 byte per 8 entries: each entry 0 or 65535
              6     1 byte per 4 entries: each entry 0..3
     1 byte   changes to the quadrant, byte % 4 of them: each 2 bytes, the place % total, and
              2 bytes, its value
     i1 and i2, by mode2's bits 0-2:
              0, 1, 7  2 bytes each, % r
              2        2 bytes i1 % r, 1 byte d: i2 = (i1 + 1 + d % 16) % r
              3        1 byte each: nblock + byte % 15, both in the overshoot
              4        i1 = nblock + 14, the largest; 2 bytes i2 % r
              5        1 byte: i1 = byte % 15, i2 = i1 + nblock, the same rotation, the second
                       read in the overshoot
              6        2 bytes i1 % r, 1 byte d: i2 = (i1 + 8 * (1 + d % 4)) % r
              then i2 = (i1 + 1) % r if i2 = i1
     budget, by mode2's bits 3-4, with lo = -2^31 + nblock / 8 + 2 and hi = 2^31 - 1:
              0  1 byte, as an int8_t: -128..127
              1  4 bytes v: lo + v % (hi - lo + 1)
              2  1 byte v: lo + v, the lowest the precondition allows
              3  1 byte v: hi - v
     for a large block only, 1 byte e': with e = e' % 20, block[i2 + e] = 255 - block[i1 + e],
              which differs from block[i1 + e]. Comparisons 0..11 are the twelve bytes and
              12..19 the first round, and up to there comparison e reads the places i1 + e and
              i2 + e (nothing is brought back into the block before the end of a round), so the
              call answers by comparison e. On a run of equal rotations of a large block the
              Rocq copy would take minutes: its reads walk the list from its start. (So a copy
              that reads the wrong places of a large block can miss the difference and run that
              long: libFuzzer then reports a timeout, a finding like a disagreement.) Even so a
              call on a large block takes 40 to 180 ms (most of it converting the arrays to
              lists of binary Zs), against well under 1 ms for the others. Hence the hash: when
              bytes of the input chose them (u >= 65280 was tried), most mutations of a
              large-block input were large blocks again, and libFuzzer spent most of its time
              on them (177 inputs a second, against about 2900 without large blocks).

   Checks, each printing the arguments and the three results, then `AFE-FUZZ: mainGtU: ...`, on
   a disagreement:
     1. main_gt block quadrant nblock i1 i2 budget, the copy of the Oracle function, equals the
        Oracle's gt on the same arguments: the answer, and the budget left.
     2. mainGtU (blocksort.c:345-469) on the same arguments returns the Oracle's answer (True
        is 1, False 0) and leaves the Oracle's budget in *budget: the statement above, with gt
        for main_gt, which check 1 equates. Not proved yet by either track; checked here by
        testing, with AddressSanitizer and UndefinedBehaviorSanitizer watching mainGtU's reads
        and its Int32s, which tests that the preconditions are enough.
   At exit, the harness prints how many calls ended in each way: in the twelve bytes, in the
   first round, after one or more rounds, or after all nblock / 8 + 2 (the rotations compared
   equal); and how many were on a large block. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#include "bzlib_private.h"
#include "difffuzz.h"

/* blocksort.c's static functions, mainGtU among them: it is static there, so the file is
   included to run it, as fuzz/unit/bwt_diff.c includes it. BZ2_blockSort is renamed, as there,
   so that the one libbz2 name this file defines is BZ2_bz__AssertH__fail, below. */
#define BZ2_blockSort mainGtU_copy_of_blockSort
#include "blocksort.c"
#undef BZ2_blockSort

/* blocksort.c's AssertHs call this (bzlib.c defines it, and libbz2 is not linked here). Only
   functions this harness never calls have them. */
void BZ2_bz__AssertH__fail(int errcode)
{
    fprintf(stderr, "blocksort.c: AssertH %d\n", errcode);
    unit_fail("mainGtU: an AssertH of blocksort.c failed");
}

/* Generated from Bzip2.DiffFuzz.mainGtU's @[export] declarations (no `_` in the module name to
   double). */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_mainGtU(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_gt(lean_object *block, lean_object *quadrant, uint32_t n,
                                           uint32_t a, uint32_t b, uint32_t budget);

/* nblock is at most 1024, or a large block: LARGE_NBLOCK..MAX_NBLOCK (header). */
#define LARGE_NBLOCK 65536
#define MAX_NBLOCK (LARGE_NBLOCK + 255)
#define MAX_TOTAL (MAX_NBLOCK + BZ_N_OVERSHOOT)

/* Whether the input has 4 bytes or more and the top 12 bits of its 32-bit FNV-1a hash are 0:
   one such input in 4096, which libFuzzer cannot steer towards by changing a few bytes
   (header). */
static int large_block(const uint8_t *data, size_t size)
{
    if (size < 4)
        return 0;
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < size; i++)
        h = (h ^ data[i]) * 16777619u;
    return h >> 20 == 0;
}

static unsigned long count_twelve, count_first_round, count_some_rounds, count_all_rounds,
    count_large;

static void print_counts(void)
{
    fprintf(stderr,
            "mainGtU: %lu calls answered in the twelve bytes, %lu in the first round, %lu after "
            "one or more rounds, %lu after all rounds (equal rotations); %lu on a large block\n",
            count_twelve, count_first_round, count_some_rounds, count_all_rounds, count_large);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_mainGtU);
    atexit(print_counts);
    return 0;
}

typedef struct {
    int32_t nblock, budget;
    uint32_t i1, i2;
    size_t total;
    const uint8_t *block;
    const uint16_t *quadrant;
} gt_case;

/* A result: the answer (1 for true) and the budget left. */
typedef struct {
    int64_t answer, budget;
} gt_result;

static void print_case(const gt_case *c)
{
    fprintf(stderr, "nblock %d, i1 %u, i2 %u, budget %d\nblock (%zu):", c->nblock, c->i1, c->i2,
            c->budget, c->total);
    for (size_t t = 0; t < c->total; t++)
        fprintf(stderr, " %02x", c->block[t]);
    fprintf(stderr, "\nquadrant (%zu):", c->total);
    for (size_t t = 0; t < c->total; t++)
        fprintf(stderr, " %u", c->quadrant[t]);
    fprintf(stderr, "\n");
}

static void fail(const char *what, const gt_case *c, gt_result rocq, gt_result lean,
                 gt_result cres)
{
    print_case(c);
    fprintf(stderr,
            "Rocq main_gt: answer %lld, budget %lld\nLean gt: answer %lld, budget %lld\n"
            "C mainGtU: answer %lld, budget %lld\n",
            (long long)rocq.answer, (long long)rocq.budget, (long long)lean.answer,
            (long long)lean.budget, (long long)cres.answer, (long long)cres.budget);
    unit_fail(what);
}

/* Entry t of a sequence of `bits`-bit entries packed 8 / bits to a byte of the input, low bits
   first: a byte is read at every (8 / bits)-th entry, into *cur. */
static uint32_t packed(difffuzz_input *in, size_t t, uint8_t *cur, int bits)
{
    int per = 8 / bits;
    if (t % per == 0)
        *cur = difffuzz_u8(in);
    return (*cur >> (bits * (t % per))) & ((1u << bits) - 1);
}

static void fill_block(difffuzz_input *in, int pattern, uint8_t *block, size_t total)
{
    uint8_t cur = 0;
    switch (pattern) {
    case 1:
        for (size_t t = 0; t < total; t++)
            block[t] = (uint8_t)packed(in, t, &cur, 1);
        break;
    case 2:
    case 7: {
        uint8_t c = difffuzz_u8(in);
        for (size_t t = 0; t < total; t++)
            block[t] = c;
        break;
    }
    case 3: {
        size_t p = 1 + difffuzz_u8(in) % 8;
        uint8_t s[8];
        for (size_t t = 0; t < p; t++)
            s[t] = difffuzz_u8(in);
        for (size_t t = 0; t < total; t++)
            block[t] = s[t % p];
        break;
    }
    case 4:
        for (size_t t = 0; t < total; t++)
            block[t] = (uint8_t)packed(in, t, &cur, 2);
        break;
    case 5: {
        uint8_t c = difffuzz_u8(in), e = difffuzz_u8(in);
        size_t m = difffuzz_u16(in) % total;
        for (size_t t = 0; t < total; t++)
            block[t] = t < m ? c : e;
        break;
    }
    default:
        for (size_t t = 0; t < total; t++)
            block[t] = difffuzz_u8(in);
        break;
    }
}

static void fill_quadrant(difffuzz_input *in, int pattern, uint16_t *quadrant, size_t total)
{
    uint8_t cur = 0;
    switch (pattern) {
    case 1:
    case 7:
        for (size_t t = 0; t < total; t++)
            quadrant[t] = difffuzz_u16(in);
        break;
    case 2:
        for (size_t t = 0; t < total; t++)
            quadrant[t] = (uint16_t)packed(in, t, &cur, 1);
        break;
    case 3: {
        uint16_t c = difffuzz_u16(in);
        for (size_t t = 0; t < total; t++)
            quadrant[t] = c;
        break;
    }
    case 5:
        for (size_t t = 0; t < total; t++)
            quadrant[t] = packed(in, t, &cur, 1) ? 65535 : 0;
        break;
    case 6:
        for (size_t t = 0; t < total; t++)
            quadrant[t] = (uint16_t)packed(in, t, &cur, 2);
        break;
    default:
        for (size_t t = 0; t < total; t++)
            quadrant[t] = 0;
        break;
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    uint8_t mode = difffuzz_u8(&in);
    uint8_t mode2 = difffuzz_u8(&in);
    uint16_t u = difffuzz_u16(&in);
    int32_t nblock;
    switch (mode & 3) {
    case 2: nblock = 8 + u % 249; break;
    case 3: nblock = 8 + u % 1017; break;
    default: nblock = 8 + u % 33; break;
    }
    if (large_block(data, size))
        nblock = LARGE_NBLOCK + u % 256;
    size_t total = (size_t)nblock + BZ_N_OVERSHOOT;

    static uint8_t block[MAX_TOTAL];
    fill_block(&in, (mode >> 2) & 7, block, total);
    if (mode2 & 0x20)
        for (size_t t = 0; t < BZ_N_OVERSHOOT; t++)
            block[nblock + t] = block[t];
    for (int changes = difffuzz_u8(&in) % 4; changes > 0; changes--) {
        size_t t = difffuzz_u16(&in) % total;
        block[t] = difffuzz_u8(&in);
    }

    static uint16_t quadrant[MAX_TOTAL];
    fill_quadrant(&in, (mode >> 5) & 7, quadrant, total);
    if (mode2 & 0x40)
        for (size_t t = 0; t < BZ_N_OVERSHOOT; t++)
            quadrant[nblock + t] = quadrant[t];
    for (int changes = difffuzz_u8(&in) % 4; changes > 0; changes--) {
        size_t t = difffuzz_u16(&in) % total;
        quadrant[t] = difffuzz_u16(&in);
    }

    uint32_t r = (uint32_t)nblock + 15, i1, i2;
    switch (mode2 & 7) {
    case 2:
        i1 = difffuzz_u16(&in) % r;
        i2 = (i1 + 1 + difffuzz_u8(&in) % 16) % r;
        break;
    case 3:
        i1 = (uint32_t)nblock + difffuzz_u8(&in) % 15;
        i2 = (uint32_t)nblock + difffuzz_u8(&in) % 15;
        break;
    case 4:
        i1 = (uint32_t)nblock + 14;
        i2 = difffuzz_u16(&in) % r;
        break;
    case 5:
        i1 = difffuzz_u8(&in) % 15;
        i2 = i1 + (uint32_t)nblock;
        break;
    case 6:
        i1 = difffuzz_u16(&in) % r;
        i2 = (i1 + 8 * (1 + difffuzz_u8(&in) % 4)) % r;
        break;
    default:
        i1 = difffuzz_u16(&in) % r;
        i2 = difffuzz_u16(&in) % r;
        break;
    }
    if (i2 == i1)
        i2 = (i1 + 1) % r;
    if (mode2 & 0x80) {
        uint32_t s = i1;
        i1 = i2;
        i2 = s;
    }

    const int64_t lo = (int64_t)INT32_MIN + nblock / 8 + 2, hi = INT32_MAX;
    int64_t budget;
    switch ((mode2 >> 3) & 3) {
    case 1: budget = lo + (int64_t)(difffuzz_u32(&in) % (uint64_t)(hi - lo + 1)); break;
    case 2: budget = lo + difffuzz_u8(&in); break;
    case 3: budget = hi - difffuzz_u8(&in); break;
    default: budget = (int8_t)difffuzz_u8(&in); break;
    }

    /* A large block: a difference at comparison e at the latest (header), at the places
       i1 + e and i2 + e, at most nblock + 33. */
    if (nblock >= LARGE_NBLOCK) {
        uint32_t e = difffuzz_u8(&in) % 20;
        block[i2 + e] = (uint8_t)(255 - block[i1 + e]);
    }

    gt_case c = {nblock, (int32_t)budget, i1, i2, total, block, quadrant};

    /* The Lean Oracle: gt block quadrant nblock i1 i2 budget. */
    static uint32_t quadrant32[MAX_TOTAL];
    for (size_t t = 0; t < total; t++)
        quadrant32[t] = quadrant[t];
    lean_object *res = bzip2_difffuzz_lean_gt(unit_bytes(block, total),
                                              unit_words(quadrant32, total), (uint32_t)nblock,
                                              i1, i2, (uint32_t)(int32_t)budget);
    if (unit_size(res) != 12) {
        print_case(&c);
        fprintf(stderr, "%zu bytes\n", unit_size(res));
        unit_fail("mainGtU: the Lean Oracle returned a result of a wrong size");
    }
    gt_result lean = {unit_word(res, 0),
                      (int64_t)((uint64_t)unit_word(res, 1) | (uint64_t)unit_word(res, 2) << 32)};
    lean_dec(res);

    /* The Rocq copy: main_gt block quadrant nblock i1 i2 budget. */
    static int64_t block64[MAX_TOTAL], quadrant64[MAX_TOTAL];
    for (size_t t = 0; t < total; t++) {
        block64[t] = block[t];
        quadrant64[t] = quadrant[t];
    }
    int64_t words[2];
    difffuzz_arg args[] = {DIFFFUZZ_ARRAY(block64, total), DIFFFUZZ_ARRAY(quadrant64, total),
                           DIFFFUZZ_INT(nblock),           DIFFFUZZ_INT(i1),
                           DIFFFUZZ_INT(i2),               DIFFFUZZ_INT(budget)};
    size_t m = difffuzz_ocaml("mainGtU.main_gt", 6, args, words, 2);
    if (m != 2) {
        print_case(&c);
        fprintf(stderr, "%zu words\n", m);
        unit_fail("mainGtU: the Rocq copy returned a result of a wrong size");
    }
    gt_result rocq = {words[0], words[1]};

    /* The C: mainGtU on its own copies of the arrays, allocated at their exact size. */
    UChar *cblock = malloc(total);
    UInt16 *cquadrant = malloc(total * sizeof(UInt16));
    if (cblock == NULL || cquadrant == NULL)
        unit_fail("mainGtU: out of memory");
    for (size_t t = 0; t < total; t++) {
        cblock[t] = block[t];
        cquadrant[t] = quadrant[t];
    }
    Int32 cbudget = (Int32)budget;
    Bool answer = mainGtU(i1, i2, cblock, cquadrant, (UInt32)nblock, &cbudget);
    gt_result cres = {answer, cbudget};
    free(cblock);
    free(cquadrant);

    /* 1. The copy against the Oracle. */
    if (rocq.answer != lean.answer || rocq.budget != lean.budget)
        fail("mainGtU: main_gt and gt differ", &c, rocq, lean, cres);
    /* 2. The C against the Oracle. */
    if (cres.answer != lean.answer || cres.budget != lean.budget)
        fail("mainGtU: mainGtU and gt differ", &c, rocq, lean, cres);

    /* How the call ended, for the counts printed at exit: the twelve comparisons read places
       below nblock + 26, inside the arrays. */
    int in_twelve = 0;
    for (size_t t = 0; t < 12 && !in_twelve; t++)
        in_twelve = block[i1 + t] != block[i2 + t];
    int64_t rounds = budget - lean.budget;
    if (in_twelve)
        count_twelve++;
    else if (rounds == 0)
        count_first_round++;
    else if (rounds == nblock / 8 + 2 && lean.answer == 0)
        count_all_rounds++;
    else
        count_some_rounds++;
    if (nblock >= LARGE_NBLOCK)
        count_large++;
    return 0;
}
