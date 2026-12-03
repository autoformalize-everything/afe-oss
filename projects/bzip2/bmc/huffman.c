/* Bounded model checking of BZ2_hbAssignCodes and BZ2_hbCreateDecodeTables (huffman.c:152-200)
   with CBMC; bmc/run.sh runs it and bmc/README.md reports the results.

   For the alphabet size ALPHA (a -D define, 1 to 258: BZ_MAX_ALPHA_SIZE, bzlib_private.h:115;
   one size per run, so that every loop over the symbols has a fixed bound) and every choice
   of code lengths, CBMC checks the two functions for
   undefined behaviour (out-of-bounds access, signed overflow, bad shifts: run.sh's flags), and
   proves the assertions below:

   1. Each function equals a closed-form reference: the canonical code, written as sums over
      the symbols rather than as the C's loops.
      code(s)  = sum over symbols j with minLen <= len[j] < len[s] of 2^(len[s] - len[j])
                 + the number of symbols j < s with len[j] = len[s]
      limit[i] = (sum over j with minLen <= len[j] <= i of 2^(i - len[j])) - 1, for i in
                 minLen..maxLen, and 0 elsewhere
      base[i]  = (sum over j with minLen <= len[j] < i of 2^(i - len[j])) - #{j : len[j] < i}
                 for i in minLen+1..maxLen, and #{j : len[j] < i} elsewhere
      perm     = the symbols with a length in minLen..maxLen, by length, then by symbol
   2. With the decoder's arguments (minLen and maxLen the least and greatest length,
      decompress.c:339-352) and a code that is a prefix code (Kraft sum at most 1), the
      tables decode every codeword to its symbol as GET_MTF_VAL does (decompress.c:88-101):
      reading the first k bits of the codeword of s gives a value above limit[k] for every k
      below len[s], and at len[s] a value at most limit[len[s]] whose perm entry is s.

   PROPS selects the assertions, a bit mask: 1 the closed forms, 2 decoding; 0 leaves the
   undefined-behaviour checks alone.

   MODE selects the lengths: 0 (the decoder's case) lengths 1..20, minLen and maxLen their
   least and greatest; 1 (the functions' whole domain) lengths 0..21 and any minLen, maxLen
   in 0..21, so incomplete and over-subscribed codes and empty ranges, for property 1 only.
   Lengths stop at 21 because base[len + 1] must be within its 23 entries (huffman.c:186). */

#include "bzlib_private.h"

#ifndef ALPHA
#define ALPHA 8
#endif
#ifndef MODE
#define MODE 0
#endif
#ifndef PROPS
#define PROPS 3
#endif

unsigned char nondet_uchar(void);
int nondet_int(void);

/* The values are below 2^31 when lengths are at most 21 and there are at most 258 symbols:
   258 * 2^21 < 2^30. long long keeps the reference clear of the C's arithmetic. */
static long long pow2(int e) { return 1LL << e; }

int main(void)
{
    const int alpha_size = ALPHA;
    UChar length[BZ_MAX_ALPHA_SIZE];
    int min_len, max_len;
#if MODE == 0
    min_len = 32;
    max_len = 0;
    for (int i = 0; i < alpha_size; i++) {
        length[i] = nondet_uchar();
        __CPROVER_assume(length[i] >= 1 && length[i] <= 20);
        if (length[i] < min_len) min_len = length[i];
        if (length[i] > max_len) max_len = length[i];
    }
#else
    for (int i = 0; i < alpha_size; i++) {
        length[i] = nondet_uchar();
        __CPROVER_assume(length[i] <= 21);
    }
    min_len = nondet_int();
    max_len = nondet_int();
    __CPROVER_assume(min_len >= 0 && min_len <= 21 && max_len >= 0 && max_len <= 21);
#endif

    Int32 code[BZ_MAX_ALPHA_SIZE];
    Int32 limit[BZ_MAX_CODE_LEN], base[BZ_MAX_CODE_LEN], perm[BZ_MAX_ALPHA_SIZE];
    BZ2_hbAssignCodes(code, length, min_len, max_len, alpha_size);
    BZ2_hbCreateDecodeTables(limit, base, perm, length, min_len, max_len, alpha_size);

#if PROPS & 1
    /* 1. The closed forms. */
    for (int s = 0; s < alpha_size; s++) {
        int l = length[s];
        if (l < min_len || l > max_len) continue;
        long long want = 0;
        for (int j = 0; j < alpha_size; j++) {
            if (length[j] >= min_len && length[j] < l) want += pow2(l - length[j]);
            if (j < s && length[j] == l) want++;
        }
        __CPROVER_assert(code[s] == want, "assignCodes: the canonical code");
    }
    for (int i = 0; i < BZ_MAX_CODE_LEN; i++) {
        long long below = 0, sum_upto = 0, sum_below = 0;
        for (int j = 0; j < alpha_size; j++) {
            if (length[j] < i) below++;
            if (length[j] >= min_len && length[j] <= i) sum_upto += pow2(i - length[j]);
            if (length[j] >= min_len && length[j] < i) sum_below += pow2(i - length[j]);
        }
        int in_range = i >= min_len && i <= max_len;
        __CPROVER_assert(limit[i] == (in_range ? sum_upto - 1 : 0),
                         "createDecodeTables: limit");
        __CPROVER_assert(base[i] == (in_range && i > min_len ? sum_below - below : below),
                         "createDecodeTables: base");
    }
    for (int s = 0; s < alpha_size; s++) {
        int l = length[s];
        if (l < min_len || l > max_len) continue;
        int rank = 0; /* the place of s in (length, symbol) order */
        for (int j = 0; j < alpha_size; j++)
            if (length[j] >= min_len && (length[j] < l || (length[j] == l && j < s))) rank++;
        __CPROVER_assert(perm[rank] == s, "createDecodeTables: perm");
    }
#endif

#if MODE == 0 && PROPS & 2
    /* 2. Decoding, for prefix codes. */
    long long kraft = 0;
    for (int j = 0; j < alpha_size; j++) kraft += pow2(20 - length[j]);
    if (kraft <= pow2(20)) {
        for (int s = 0; s < alpha_size; s++) {
            int l = length[s];
            for (int k = min_len; k < l; k++)
                __CPROVER_assert((code[s] >> (l - k)) > limit[k],
                                 "decode: no shorter prefix stops the decoder");
            __CPROVER_assert(code[s] <= limit[l], "decode: the codeword stops the decoder");
            __CPROVER_assert(code[s] - base[l] >= 0 && code[s] - base[l] < BZ_MAX_ALPHA_SIZE
                             && perm[code[s] - base[l]] == s,
                             "decode: perm gives the symbol");
        }
    }
#endif
    return 0;
}
