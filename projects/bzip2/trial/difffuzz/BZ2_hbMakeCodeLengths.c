/* Differential fuzzing of the Rocq copy of BZ2_hbMakeCodeLengths' Oracle function against the
   Lean Oracle (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Compress.Huffman.makeCodeLengths, through
          bzip2_difffuzz_lean_make_code_lengths (ffi/Bzip2/DiffFuzz/BZ2_hbMakeCodeLengths.lean).
   Rocq:  Bzip2Spec.MakeCodeLengths.make_code_lengths (rocqspec/theories/MakeCodeLengths.v),
          extracted to OCaml (rocqspec/ocaml/MakeCodeLengths.ml), through the closure of
          BZ2_hbMakeCodeLengths.ml.

   Preconditions. The VST and RefinedC tracks have no theorem about BZ2_hbMakeCodeLengths yet
   (vst/results/BZ2_hbMakeCodeLengths.toml: L0; refinedc/results: not ingested), so these are
   the ones trial/oracle-map.tsv gives its Oracle function, each with how the decoding keeps it:
     - 0 < alphaSize <= 258 (BZ_MAX_ALPHA_SIZE): alphaSize = 1 + u16 % 258;
     - freq has alphaSize entries (the C's freq and len at least alphaSize; the Oracle's
       alphaSize is freq.size, and its result is the C's len[0 .. alphaSize - 1]): exactly
       alphaSize frequencies are passed to each side;
     - 0 <= freq[i] < 2^23 for every i < alphaSize, so that freq[i] << 8 is an Int32
       (huffman.c:80): every frequency is drawn below 2^23;
     - AssertH 2001, nHeap < BZ_MAX_ALPHA_SIZE + 2 (huffman.c:98), and AssertH 2002,
       nNodes < BZ_MAX_ALPHA_SIZE * 2 (huffman.c:112): nHeap = alphaSize and
       nNodes = 2 * alphaSize - 1 there, so both follow from alphaSize <= 258;
     - ceil(log2 alphaSize) <= maxLen <= 2^31 - 1 (an Int32): maxLen is drawn in that range.
       Below it the C and the Oracle never return (no prefix code of alphaSize words is that
       short, and once every weight is 1 or 2 << 8 rescaling changes nothing), so there is no
       Oracle result to compare.
   These are the inputs the C accepts, and the copy has to be the Oracle on all of them. A proof
   that the C computes make_code_lengths needs more: the frequencies, 0 counted as 1, adding up
   to less than 2^23, so that every weight stays below 2^31. From 2^23 up (and alphaSize >= 2),
   the root's weight wraps to a negative Int32 (huffman.c:105) and UPHEAP passes the sentinel
   (huffman.c:37-40) and never stops: upstream/huffman.c, run on four frequencies 2^21 or 2^22
   and maxLen 17, does not return, where the Oracle gives 2, 2, 2, 2. Frequency modes 1, 2 and
   7 below keep that sum under 2^23; the others mostly do not.

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments:
     2 bytes  alphaSize a = 1 + u16 % 258: 1..258
     1 byte   bits 0-2: how the frequencies are drawn from their words r, all below 2^23:
                0 r % 2^23; 1 r % 3 (weights 1 and 2, all ties); 2 r % 256;
                3 r's low (r >> 27) % 24 bits (sizes spread over every scale);
                4 a Fibonacci number, fib(1 + r % 34) (the deepest trees);
                5 one in eight r % 2^23, the others 0;
                6 (r % 2^23) >> (i % 24) for symbol i (skewed by position);
                7 r % (2^23 / a) (the sum below 2^23, where the C returns);
              bits 3-5: how maxLen is drawn from its word, from s = ceil(log2 a) up:
                0-3 s + r % 3 (so that rounds rescale); 4 17 (sendMTFValues, compress.c:449-451);
                5 s + r % 32; 6 s + r % 300; 7 s + r % (2^31 - s) (any Int32)
     4 bytes  maxLen's word r
     4 bytes  per symbol, a of them: its frequency's word r (little-endian)

   Check, printing `AFE-FUZZ: BZ2_hbMakeCodeLengths: ...` on a disagreement:
     1. make_code_lengths F mx, the copy of the Oracle function, equals the Oracle's
        makeCodeLengths F mx: the same number of lengths (a), and every one of them. Both sides
        define every entry, and the C writes every one (huffman.c:119). */

#include <stdint.h>
#include <stdio.h>

#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.BZ2_hbMakeCodeLengths's @[export] declarations; Lean's name
   mangling doubles the `_` of a module name. */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbMakeCodeLengths(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_make_code_lengths(lean_object *freq, uint32_t max_len);

#define MAX_ALPHA 258
#define FREQ_LIMIT (1u << 23)

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbMakeCodeLengths);
    return 0;
}

static uint32_t fibonacci(uint32_t n) /* fib(1) = fib(2) = 1; fib(34) = 5702887 < 2^23 */
{
    uint32_t x = 0, y = 1;
    for (uint32_t k = 0; k < n; k++) {
        uint32_t t = x + y;
        x = y;
        y = t;
    }
    return x;
}

static uint32_t draw_freq(unsigned mode, uint32_t r, size_t i, size_t a)
{
    switch (mode) {
    case 0: return r % FREQ_LIMIT;
    case 1: return r % 3;
    case 2: return r % 256;
    case 3: return r & ((1u << ((r >> 27) % 24)) - 1);
    case 4: return fibonacci(1 + r % 34);
    case 5: return (r & 7) == 0 ? (r >> 3) % FREQ_LIMIT : 0;
    case 6: return (r % FREQ_LIMIT) >> (i % 24);
    default: return r % (FREQ_LIMIT / (uint32_t)a);
    }
}

static int32_t draw_max_len(unsigned mode, uint32_t r, int32_t s)
{
    switch (mode) {
    case 4: return 17;
    case 5: return s + (int32_t)(r % 32);
    case 6: return s + (int32_t)(r % 300);
    case 7: return s + (int32_t)(r % ((uint32_t)INT32_MAX - (uint32_t)s + 1u));
    default: return s + (int32_t)(r % 3);
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    size_t a = 1 + difffuzz_u16(&in) % MAX_ALPHA;
    uint8_t mode = difffuzz_u8(&in);
    int32_t s = 0; /* ceil(log2 a) */
    while (((size_t)1 << s) < a)
        s++;
    int32_t max_len = draw_max_len((mode >> 3) & 7, difffuzz_u32(&in), s);
    uint32_t freq[MAX_ALPHA];
    int64_t freq64[MAX_ALPHA];
    for (size_t i = 0; i < a; i++) {
        freq[i] = draw_freq(mode & 7, difffuzz_u32(&in), i, a);
        freq64[i] = freq[i];
    }

    lean_object *r = bzip2_difffuzz_lean_make_code_lengths(unit_words(freq, a),
                                                           (uint32_t)max_len);
    if (unit_size(r) != 4 * a) {
        fprintf(stderr, "alphaSize %zu, maxLen %d: Lean returned %zu bytes\n", a, max_len,
                unit_size(r));
        unit_fail("BZ2_hbMakeCodeLengths: the Lean Oracle returned a wrong number of lengths");
    }

    int64_t rocq[MAX_ALPHA];
    difffuzz_arg args[] = {DIFFFUZZ_ARRAY(freq64, a), DIFFFUZZ_INT(max_len)};
    size_t n = difffuzz_ocaml("BZ2_hbMakeCodeLengths.make_code_lengths", 2, args, rocq,
                              MAX_ALPHA);
    if (n != a) {
        fprintf(stderr, "alphaSize %zu, maxLen %d: Rocq returned %zu lengths\n", a, max_len, n);
        unit_fail("BZ2_hbMakeCodeLengths: make_code_lengths returned a wrong number of lengths");
    }
    for (size_t i = 0; i < a; i++)
        if (rocq[i] != (int64_t)unit_word(r, i)) {
            fprintf(stderr, "symbol %zu (frequency %u, alphaSize %zu, maxLen %d, mode 0x%02x): "
                    "Rocq %lld, Lean %u\n", i, freq[i], a, max_len, mode, (long long)rocq[i],
                    unit_word(r, i));
            unit_fail("BZ2_hbMakeCodeLengths: make_code_lengths and makeCodeLengths differ");
        }

    lean_dec(r);
    return 0;
}
