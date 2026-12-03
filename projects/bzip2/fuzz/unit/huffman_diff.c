/* Differential fuzzing of libbz2's Huffman code functions (huffman.c:63-200) against the
   oracle's (Bzip2.Oracle.Compress.Huffman, Bzip2.Oracle.Decompress.Huffman), called directly,
   with no stream around them.

   Input, read front to back; missing bytes are 0, so every input is used:
     2 bytes   alphaSize = 1 + (u16 % 258), BZ_MAX_ALPHA_SIZE at most (bzlib_private.h:115)
     1 byte    maxLen for BZ2_hbMakeCodeLengths: from ceil(log2 alphaSize) to 20; a smaller
               one never terminates (huffman.c:114-146 only halves the weights, and equal
               weights still give a code that long)
     2 bytes   minLen and maxLen for the table functions, each 0..21
     2 bytes   per symbol: its frequency, 15 bits
     1 byte    per symbol: its code length, 0..21

   Checks, each printing `AFE-FUZZ: huffman: ...` on a disagreement:
     1. BZ2_hbMakeCodeLengths (huffman.c:63-148) and makeCodeLengths give the same lengths.
        Skipped when the frequencies (0 counted as 1) add up to 2^23 or more: the C weights
        are the frequencies times 256 in an Int32 (huffman.c:79-80), and their sums overflow
        (huffman.c:28-29). sendMTFValues' frequencies add up to at most 900002 (one block).
     2. On those lengths with minLen and maxLen their least and greatest, as sendMTFValues
        calls it (compress.c:480-489), and on the input's lengths, minLen and maxLen (any
        lengths up to 21, any range, so incomplete and over-subscribed codes too):
        BZ2_hbAssignCodes (huffman.c:152-166) and assignCodes give the same code to every
        symbol whose length is in minLen..maxLen (the C leaves the others unset), and
        BZ2_hbCreateDecodeTables (huffman.c:170-200) and createDecodeTables give the same
        limit and base (all BZ_MAX_CODE_LEN = 23 entries) and the same perm entries, as many
        as there are symbols with a length in minLen..maxLen (the C sets no others). Lengths
        stop at 21 because base has 23 entries and is indexed by length + 1
        (huffman.c:186). */

#include <stdint.h>
#include <stdio.h>

#include "bzlib_private.h"
#include "unit.h"

/* Generated from Bzip2.Ffi.Unit.Huffman's @[export] declarations. */
extern lean_object *initialize_bzip2_Bzip2_Ffi_Unit_Huffman(uint8_t builtin);
extern lean_object *bzip2_unit_lean_make_code_lengths(lean_object *freq, uint32_t max_len);
extern lean_object *bzip2_unit_lean_assign_codes(lean_object *length, uint32_t min_len,
                                                 uint32_t max_len);
extern lean_object *bzip2_unit_lean_create_decode_tables(lean_object *length, uint32_t min_len,
                                                         uint32_t max_len);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_bzip2_Bzip2_Ffi_Unit_Huffman);
    return 0;
}

static void check_codes(const UChar *length, Int32 min_len, Int32 max_len, Int32 alpha_size)
{
    Int32 code[BZ_MAX_ALPHA_SIZE];
    for (Int32 i = 0; i < alpha_size; i++)
        code[i] = 0;
    BZ2_hbAssignCodes(code, (UChar *)length, min_len, max_len, alpha_size);
    lean_object *r = bzip2_unit_lean_assign_codes(unit_bytes(length, (size_t)alpha_size),
                                                  (uint32_t)min_len, (uint32_t)max_len);
    if (unit_size(r) != 4 * (size_t)alpha_size)
        unit_fail("huffman: assign_codes: the oracle returned a wrong number of codes");
    for (Int32 i = 0; i < alpha_size; i++) {
        if (length[i] < min_len || length[i] > max_len)
            continue;
        if ((uint32_t)code[i] != unit_word(r, (size_t)i)) {
            fprintf(stderr, "symbol %d (length %d, minLen %d, maxLen %d): libbz2 %u, oracle %u\n",
                    i, length[i], min_len, max_len, (unsigned)code[i], unit_word(r, (size_t)i));
            unit_fail("huffman: assign_codes: codes differ");
        }
    }
    lean_dec(r);
}

static void check_tables(const UChar *length, Int32 min_len, Int32 max_len, Int32 alpha_size)
{
    Int32 limit[BZ_MAX_CODE_LEN], base[BZ_MAX_CODE_LEN], perm[BZ_MAX_ALPHA_SIZE];
    BZ2_hbCreateDecodeTables(limit, base, perm, (UChar *)length, min_len, max_len, alpha_size);
    lean_object *r = bzip2_unit_lean_create_decode_tables(
        unit_bytes(length, (size_t)alpha_size), (uint32_t)min_len, (uint32_t)max_len);
    if (unit_size(r) != 4 * (2 * BZ_MAX_CODE_LEN + BZ_MAX_ALPHA_SIZE))
        unit_fail("huffman: create_decode_tables: the oracle returned tables of a wrong size");
    for (int i = 0; i < BZ_MAX_CODE_LEN; i++) {
        if ((uint32_t)limit[i] != unit_word(r, (size_t)i)) {
            fprintf(stderr, "limit[%d] (minLen %d, maxLen %d): libbz2 %d, oracle %d\n", i,
                    min_len, max_len, limit[i], (int32_t)unit_word(r, (size_t)i));
            unit_fail("huffman: create_decode_tables: limit differs");
        }
        if ((uint32_t)base[i] != unit_word(r, (size_t)(BZ_MAX_CODE_LEN + i))) {
            fprintf(stderr, "base[%d] (minLen %d, maxLen %d): libbz2 %d, oracle %d\n", i,
                    min_len, max_len, base[i],
                    (int32_t)unit_word(r, (size_t)(BZ_MAX_CODE_LEN + i)));
            unit_fail("huffman: create_decode_tables: base differs");
        }
    }
    Int32 pp = 0;
    for (Int32 j = 0; j < alpha_size; j++)
        if (length[j] >= min_len && length[j] <= max_len)
            pp++;
    for (Int32 i = 0; i < pp; i++) {
        uint32_t want = unit_word(r, (size_t)(2 * BZ_MAX_CODE_LEN + i));
        if ((uint32_t)perm[i] != want) {
            fprintf(stderr, "perm[%d] (minLen %d, maxLen %d): libbz2 %d, oracle %u\n", i,
                    min_len, max_len, perm[i], want);
            unit_fail("huffman: create_decode_tables: perm differs");
        }
    }
    lean_dec(r);
}

static void check_tables_and_codes(const UChar *length, Int32 min_len, Int32 max_len,
                                   Int32 alpha_size)
{
    check_codes(length, min_len, max_len, alpha_size);
    check_tables(length, min_len, max_len, alpha_size);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    Int32 alpha_size = 1 + unit_u16(&in) % BZ_MAX_ALPHA_SIZE;
    Int32 shortest = 0; /* ceil(log2 alphaSize) */
    while ((1 << shortest) < alpha_size)
        shortest++;
    Int32 make_max = shortest + unit_u8(&in) % (21 - shortest);
    Int32 min_len = unit_u8(&in) % 22, max_len = unit_u8(&in) % 22;
    Int32 freq[BZ_MAX_ALPHA_SIZE];
    uint32_t freq_words[BZ_MAX_ALPHA_SIZE];
    uint32_t total = 0;
    for (Int32 i = 0; i < alpha_size; i++) {
        freq[i] = unit_u16(&in) & 0x7fff;
        freq_words[i] = (uint32_t)freq[i];
        total += freq[i] == 0 ? 1 : (uint32_t)freq[i];
    }
    UChar length[BZ_MAX_ALPHA_SIZE];
    for (Int32 i = 0; i < alpha_size; i++)
        length[i] = unit_u8(&in) % 22;

    if (total < (1u << 23)) {
        UChar len[BZ_MAX_ALPHA_SIZE];
        BZ2_hbMakeCodeLengths(len, freq, alpha_size, make_max);
        lean_object *r = bzip2_unit_lean_make_code_lengths(
            unit_words(freq_words, (size_t)alpha_size), (uint32_t)make_max);
        if (unit_size(r) != (size_t)alpha_size)
            unit_fail("huffman: make_code_lengths: the oracle returned a wrong number of lengths");
        for (Int32 i = 0; i < alpha_size; i++) {
            if (len[i] != unit_byte(r, (size_t)i)) {
                fprintf(stderr, "symbol %d (alphaSize %d, maxLen %d): libbz2 %d, oracle %d\n",
                        i, alpha_size, make_max, len[i], unit_byte(r, (size_t)i));
                unit_fail("huffman: make_code_lengths: lengths differ");
            }
        }
        lean_dec(r);
        Int32 lo = 32, hi = 0; /* compress.c:480-484 */
        for (Int32 i = 0; i < alpha_size; i++) {
            if (len[i] > hi)
                hi = len[i];
            if (len[i] < lo)
                lo = len[i];
        }
        check_tables_and_codes(len, lo, hi, alpha_size);
    }
    check_tables_and_codes(length, min_len, max_len, alpha_size);
    return 0;
}
