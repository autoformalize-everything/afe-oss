/* Differential fuzzing of libbz2's block sort, BZ2_blockSort (blocksort.c:1031-1089), against
   the oracle's sorts (Bzip2.Oracle.Compress.FallbackSort, MainSort, ExactBwt), called directly
   on a block, with no stream around it.

   The EState is set up as BZ2_bzCompressInit leaves it (bzlib.c:176-201), for the smallest
   block size level whose nblockMAX = 100000 * level - 19 holds the block (bzlib.c:194):
   arr1 of 100000 * level words, arr2 of 100000 * level + BZ_N_OVERSHOOT words, ftab of 65537
   words (bzlib.c:177-179), each its own allocation, so that AddressSanitizer sees any access
   past them; s->block = arr2 and s->ptr = arr1 (bzlib.c:198-201); verbosity 0; the block in
   the first nblock bytes of arr2. That is BZ2_blockSort's precondition (blocksort.c:1019-1029,
   docs/surface-area.md section 6): nblock > 0, arr2 holds the block and BZ_N_OVERSHOOT words
   more, arr1 has nblock words. Every other field of the EState is 0: the sort reads no other.

   Input, read front to back; missing bytes are 0, so every input is used:
     2 bytes   the work factor: if the first byte is odd, 1 + (its upper 7 bits % 3): the
               values at which the main sort's budget nblock * ((wfact - 1) / 3) is 0, so its
               first unit of work runs it out and the fallback sort takes over
               (blocksort.c:1063-1066, 1075-1080); otherwise the second
               byte % 251, so 0 to 250, BZ2_bzCompressInit's whole range (bzlib.c:161-164).
               0 means 30 (bzlib.c:164), the value put in s->workFactor.
     3 bytes   nblock: a class byte and 16 bits n. Class % 4 is 0: 1 + n % 9999 (the fallback
               sort, blocksort.c:1044-1045); 1 or 2: 10000 + n % 20000; 3: 10000 + n (up to
               75535). From 10000 bytes the main sort runs (blocksort.c:1046-1081).
     rest      the block, as segments until nblock bytes are made; after the input's last
               byte the remainder of the block is zeros. A segment starts with an op byte:
                 op % 4 = 0  a literal: 1 byte k, then 1 + k bytes of the block
                 op % 4 = 1  a run: 1 byte, 2 bytes n; 1 + n copies (up to 65536)
                 op % 4 = 2  a copy: 2 bytes d, 2 bytes n; 1 + n bytes (up to 65536), each
                             the byte d' back, d' = 1 + d % (bytes made so far); with the
                             copy overlapping itself this repeats the last d' bytes
                 op % 4 = 3  a change: 2 bytes i, 1 byte v; the byte i % (bytes made so far)
                             becomes v (no new bytes)
               Copies and runs make the long repeats and periodic data that exhaust the main
               sort's budget, and so reach the fallback sort, from a small input; a change in
               a periodic block makes it nearly periodic. A copy or a change with no bytes
               made yet does nothing.

   Checks, each printing `AFE-FUZZ: bwt: ...` on a disagreement:
     1. Budget: the main sort run alone (the file's static mainSort, blocksort.c:751-1010, in a
        copy of the file with BZ2_blockSort renamed) with budget nblock * ((wfact - 1) / 3),
        wfact held to 1..100 (blocksort.c:1063-1066), runs out of budget (budget < 0,
        blocksort.c:1075) exactly when MainSort.sort? answers none. From 10000 bytes only.
     2. The sort map s->ptr[0..nblock) BZ2_blockSort leaves, and s->origPtr, against the
        oracle's: below 10000 bytes FallbackSort.sort; from 10000 bytes MainSort.sort? for
        the work factor, and FallbackSort.sort when that gives none (blocksort.c:1044-1081).
        origPtr is the first i with ptr[i] = 0 (blocksort.c:1083-1088).
     3. The last column the compressor takes from the sort map, block[(ptr[i] - 1) mod nblock]
        (compress.c:166), and origPtr, against ExactBwt.bwt for the work factor, which the
        oracle's compressor uses.

   The counts of each path (small blocks; main sort; fallback after the budget ran out) are
   printed to stderr when the process exits. */

#include <stdint.h>
#include <stdio.h>

#include "bzlib_private.h"
#include "unit.h"

/* blocksort.c's static functions, with BZ2_blockSort renamed so that the library's stays the
   one called. */
#define BZ2_blockSort bwt_diff_copy_of_blockSort
#include "blocksort.c"
#undef BZ2_blockSort

/* Generated from Bzip2.Ffi.Unit.Bwt's @[export] declarations. */
extern lean_object *initialize_bzip2_Bzip2_Ffi_Unit_Bwt(uint8_t builtin);
extern lean_object *bzip2_unit_lean_fallback_sort(lean_object *block);
extern lean_object *bzip2_unit_lean_main_sort(lean_object *block, uint32_t work_factor);
extern lean_object *bzip2_unit_lean_exact_bwt(lean_object *block, uint32_t work_factor);

static unsigned long count_small, count_main, count_out_of_budget;

static void print_counts(void)
{
    fprintf(stderr,
            "bwt_diff: %lu blocks below 10000 bytes (fallback sort), %lu main sorts within "
            "budget, %lu main sorts out of budget (then the fallback sort)\n",
            count_small, count_main, count_out_of_budget);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_bzip2_Bzip2_Ffi_Unit_Bwt);
    atexit(print_counts);
    return 0;
}

/* Fills block[0..nblock) from the input's segments (see the header comment). */
static void make_block(unit_input *in, UChar *block, Int32 nblock)
{
    Int32 made = 0;
    while (made < nblock && in->pos < in->size) {
        uint8_t op = unit_u8(in);
        switch (op % 4) {
        case 0: {
            Int32 k = 1 + unit_u8(in);
            for (Int32 i = 0; i < k && made < nblock; i++)
                block[made++] = unit_u8(in);
            break;
        }
        case 1: {
            UChar b = unit_u8(in);
            Int32 n = 1 + unit_u16(in);
            for (Int32 i = 0; i < n && made < nblock; i++)
                block[made++] = b;
            break;
        }
        case 2: {
            Int32 d = unit_u16(in);
            Int32 n = 1 + unit_u16(in);
            if (made == 0)
                break;
            d = 1 + d % made;
            for (Int32 i = 0; i < n && made < nblock; i++, made++)
                block[made] = block[made - d];
            break;
        }
        default: {
            Int32 i = unit_u16(in);
            UChar v = unit_u8(in);
            if (made > 0)
                block[i % made] = v;
            break;
        }
        }
    }
    if (made < nblock)
        memset(block + made, 0, (size_t)(nblock - made));
}

/* The words of `r` against ptr[0..nblock), failing with `what` at the first difference. */
static void compare_map(lean_object *r, const UInt32 *ptr, Int32 nblock, const char *what)
{
    if (unit_size(r) != 4 * (size_t)nblock)
        unit_fail("bwt: the oracle returned a sort map of a wrong size");
    for (Int32 i = 0; i < nblock; i++) {
        if (ptr[i] != unit_word(r, (size_t)i)) {
            fprintf(stderr, "ptr[%d] (nblock %d): libbz2 %u, oracle %u\n", i, nblock,
                    (unsigned)ptr[i], unit_word(r, (size_t)i));
            unit_fail(what);
        }
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    uint8_t wf_a = unit_u8(&in), wf_b = unit_u8(&in);
    Int32 wfact = (wf_a & 1) ? 1 + (wf_a >> 1) % 3 : wf_b % 251;
    if (wfact == 0)
        wfact = 30; /* bzlib.c:164 */
    uint8_t size_class = unit_u8(&in);
    Int32 n = unit_u16(&in);
    Int32 nblock;
    switch (size_class % 4) {
    case 0:
        nblock = 1 + n % 9999;
        break;
    case 3:
        nblock = 10000 + n;
        break;
    default:
        nblock = 10000 + n % 20000;
        break;
    }

    /* BZ2_bzCompressInit's allocations for the smallest level that holds the block. */
    Int32 level = 1;
    while (nblock > 100000 * level - 19)
        level++;
    Int32 words = 100000 * level;
    EState *s = calloc(1, sizeof(EState));
    if (s == NULL)
        unit_fail("bwt: out of memory");
    s->arr1 = malloc((size_t)words * sizeof(UInt32));
    s->arr2 = malloc(((size_t)words + BZ_N_OVERSHOOT) * sizeof(UInt32));
    s->ftab = malloc(65537 * sizeof(UInt32));
    if (s->arr1 == NULL || s->arr2 == NULL || s->ftab == NULL)
        unit_fail("bwt: out of memory");
    s->blockSize100k = level;
    s->nblockMAX = words - 19;
    s->verbosity = 0;
    s->workFactor = wfact;
    s->block = (UChar *)s->arr2;
    s->ptr = (UInt32 *)s->arr1;
    s->nblock = nblock;

    UChar *block = malloc((size_t)nblock);
    make_block(&in, block, nblock);
    memcpy(s->block, block, (size_t)nblock);

    /* The oracle's calls take the block's bytes by value; the work factor is the one in s. */
    int oracle_out_of_budget = 0;
    lean_object *map;
    if (nblock < 10000) {
        count_small++;
        map = bzip2_unit_lean_fallback_sort(unit_bytes(block, (size_t)nblock));
    } else {
        map = bzip2_unit_lean_main_sort(unit_bytes(block, (size_t)nblock), (uint32_t)wfact);
        if (unit_size(map) == 0) {
            oracle_out_of_budget = 1;
            lean_dec(map);
            map = bzip2_unit_lean_fallback_sort(unit_bytes(block, (size_t)nblock));
        }
        /* 1. the main sort's budget, run alone (blocksort.c:1052-1068) */
        Int32 clamped = wfact < 1 ? 1 : wfact > 100 ? 100 : wfact;
        Int32 budget = nblock * ((clamped - 1) / 3);
        Int32 i = nblock + BZ_N_OVERSHOOT;
        if (i & 1)
            i++;
        mainSort(s->ptr, s->block, (UInt16 *)&s->block[i], s->ftab, nblock, 0, &budget);
        if ((budget < 0) != oracle_out_of_budget) {
            fprintf(stderr, "nblock %d, work factor %d\n", nblock, wfact);
            unit_fail(oracle_out_of_budget
                          ? "bwt: the main sort stays within its budget in libbz2 but runs out "
                            "in the oracle"
                          : "bwt: the main sort runs out of its budget in libbz2 but not in "
                            "the oracle");
        }
        memcpy(s->block, block, (size_t)nblock);
        if (oracle_out_of_budget)
            count_out_of_budget++;
        else
            count_main++;
    }

    BZ2_blockSort(s);

    /* 2. the sort map and origPtr */
    compare_map(map, s->ptr, nblock,
                nblock < 10000 ? "bwt: the fallback sort's map differs"
                : oracle_out_of_budget
                    ? "bwt: the fallback sort's map differs after the main sort's budget ran out"
                    : "bwt: the main sort's map differs");
    lean_dec(map);
    Int32 first = -1; /* blocksort.c:1083-1088 */
    for (Int32 i = 0; i < nblock; i++)
        if (s->ptr[i] == 0) {
            first = i;
            break;
        }
    if (s->origPtr != first)
        unit_fail("bwt: libbz2's origPtr is not the first row of rotation 0");

    /* 3. the last column and origPtr of ExactBwt.bwt */
    lean_object *r = bzip2_unit_lean_exact_bwt(unit_bytes(block, (size_t)nblock), (uint32_t)wfact);
    if (unit_size(r) != (size_t)nblock + 4)
        unit_fail("bwt: the oracle returned a last column of a wrong size");
    for (Int32 i = 0; i < nblock; i++) {
        Int32 j = (Int32)s->ptr[i] - 1; /* compress.c:166 */
        if (j < 0)
            j += nblock;
        if (block[j] != unit_byte(r, (size_t)i)) {
            fprintf(stderr, "last[%d] (nblock %d, work factor %d): libbz2 %d, oracle %d\n", i,
                    nblock, wfact, block[j], unit_byte(r, (size_t)i));
            unit_fail("bwt: the last column differs");
        }
    }
    uint32_t oracle_orig = 0; /* the word after the last column */
    for (int k = 3; k >= 0; k--)
        oracle_orig = oracle_orig << 8 | unit_byte(r, (size_t)nblock + (size_t)k);
    if ((uint32_t)s->origPtr != oracle_orig) {
        fprintf(stderr, "nblock %d, work factor %d: libbz2 origPtr %d, oracle %u\n", nblock,
                wfact, s->origPtr, oracle_orig);
        unit_fail("bwt: origPtr differs");
    }
    lean_dec(r);

    free(block);
    free(s->arr1);
    free(s->arr2);
    free(s->ftab);
    free(s);
    return 0;
}
