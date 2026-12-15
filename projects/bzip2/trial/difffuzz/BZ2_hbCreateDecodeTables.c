/* Differential fuzzing of the Rocq copy of BZ2_hbCreateDecodeTables' Oracle function against the
   Lean Oracle (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Decompress.Huffman.createDecodeTables, through
          bzip2_difffuzz_lean_create_decode_tables
          (ffi/Bzip2/DiffFuzz/BZ2_hbCreateDecodeTables.lean).
   Rocq:  Bzip2Spec.CreateDecodeTables (rocqspec/theories/CreateDecodeTables.v), extracted to OCaml
          (rocqspec/ocaml/CreateDecodeTables.ml), through the closures of
          BZ2_hbCreateDecodeTables.ml.

   Preconditions. Neither Rocq track has a theorem about BZ2_hbCreateDecodeTables yet (its
   vst/results and refinedc/results records are at L0, with no preconditions), so the harness
   keeps the conditions under which the C has no undefined behaviour and the Oracle takes the
   arguments, which a proof has to assume at least. In the words of a proof, with a = alphaSize,
   mn = minLen, mx = maxLen:
     - limit and base are writable int arrays of BZ_MAX_CODE_LEN = 23 entries; their contents on
       entry are not read (huffman.c:185 and 190 clear them), so the Rocq side starts them as
       zeros;
     - perm is a writable int array of at least a entries, any contents: here a + e entries
       (e = 0..3), each any int32;
     - length is a readable byte array of at least a entries: here a + e, the e past a any byte;
     - the four arrays are disjoint (four separate arrays here);
     - 0 <= a <= 258 (BZ_MAX_ALPHA_SIZE; it also keeps vec below 2^31): a is drawn % 259 or % 9;
     - 0 <= mn <= 21 and 0 <= mx <= 21 (huffman.c:194 reads base[mx + 1], of 23 entries), in
       either order (mn > mx leaves the loops over mn..mx empty): both are drawn in 0..21;
     - length[i] <= 21 for every i < a (huffman.c:186 increments base[length[i] + 1]): every
       drawing below keeps it.
   BZ2_decompress calls the function with a >= 3, lengths 1..20 (decompress.c:327), and mn and mx
   their least and greatest (decompress.c:339-352): lengths mode 0 below is that. Tighter bounds a
   proof may state instead, such as mn <= mx <= 20 or every length in mn..mx (mode 1), are subsets
   of the above.

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments:
     1 byte   mode: bits 0-1, how the first a lengths are drawn from their bytes:
                0  1 + byte % 20, then mn and mx are their least and greatest (decompress.c:339-344;
                   when a = 0, mn and mx as decoded);
                1  mn + byte % (mx - mn + 1): every symbol coded;
                2  byte % 22: any length, in and out of mn..mx;
                3  mn - 1 + byte % (mx - mn + 3), clamped to 0..21: at and just past the ends of
                   mn..mx (1 and 3 draw as 2 when mn > mx);
              bits 2-3: e = 0..3, the entries of length and perm past a;
              bit 4: a = u16 % 9 instead of u16 % 259, to make tiny alphabets common;
              bits 5-6: both set, mx = u8 % 22, independent of mn (mn > mx about half the
              time); else mx = mn + u8 % (22 - mn)
     2 bytes  a
     1 byte   mn = u8 % 22
     1 byte   mx (bits 5-6)
     5 bytes  per entry, a + e of them: its length (1 byte; drawn as above below a, any byte past
              a), then the initial value of its perm entry (4 bytes, a little-endian int32)

   Checks, each printing `AFE-FUZZ: BZ2_hbCreateDecodeTables: ...` on a disagreement:
     1. create_decode_tables L mn mx, the copy of the Oracle function, equals the Oracle's
        createDecodeTables L mn mx on L = the first a lengths: the sizes of limit, base and perm
        (23, 23, 258), minLen, and every entry of limit, base and perm.
     2. cdt_loops L' a mn mx p, the form a proof gives the C function (on all a + e lengths L' and
        perm's initial contents p, a + e entries), agrees with createDecodeTables on the first a
        lengths wherever both define a value: the sizes of limit and base, minLen, every entry of
        limit and base, and perm's first pp entries, pp the number of symbols i < a whose length
        is in mn..mx (huffman.c:180-183 sets no others). Its perm keeps a + e entries, and from pp
        on they are p's, as the C leaves them (the Oracle has 0 there). */

#include <stdint.h>
#include <stdio.h>

#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.BZ2_hbCreateDecodeTables's @[export] declarations; Lean's name
   mangling doubles the `_` of a module name. */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbCreateDecodeTables(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_create_decode_tables(lean_object *length,
                                                             uint32_t min_len, uint32_t max_len);

#define MAX_ALPHA 258 /* BZ_MAX_ALPHA_SIZE: the Oracle's perm */
#define MAX_EXTRA 3
#define CODE_LEN 23 /* BZ_MAX_CODE_LEN: limit and base */
/* Both sides' tables, as words: the sizes of limit, base and perm, minLen, then the arrays. */
#define HEADER 4
#define LIMIT HEADER
#define BASE (HEADER + CODE_LEN)
#define PERM (HEADER + 2 * CODE_LEN)
#define ORACLE_WORDS (PERM + MAX_ALPHA)
#define MAX_WORDS (PERM + MAX_ALPHA + MAX_EXTRA)

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_BZ2__hbCreateDecodeTables);
    return 0;
}

typedef struct {
    size_t a, total;
    int mn, mx;
    const uint8_t *length;
} tables_case;

static void print_case(const tables_case *c)
{
    fprintf(stderr, "alphaSize %zu, minLen %d, maxLen %d, lengths (%zu):", c->a, c->mn, c->mx,
            c->total);
    for (size_t i = 0; i < c->total; i++)
        fprintf(stderr, " %d", c->length[i]);
    fprintf(stderr, "\n");
}

/* Word k of the tables, by name. */
static void print_word(size_t k)
{
    static const char *const header[HEADER] = {"the size of limit", "the size of base",
                                               "the size of perm", "minLen"};
    if (k < HEADER)
        fprintf(stderr, "%s", header[k]);
    else if (k < BASE)
        fprintf(stderr, "limit[%zu]", k - LIMIT);
    else if (k < PERM)
        fprintf(stderr, "base[%zu]", k - BASE);
    else
        fprintf(stderr, "perm[%zu]", k - PERM);
}

static void differ(const char *what, const tables_case *c, size_t k, int64_t rocq,
                   const char *other, int64_t value)
{
    print_case(c);
    print_word(k);
    fprintf(stderr, ": Rocq %lld, %s %lld\n", (long long)rocq, other, (long long)value);
    unit_fail(what);
}

static void wrong_size(const char *what, const tables_case *c, const int64_t *rocq, size_t n)
{
    print_case(c);
    fprintf(stderr, "%zu words", n);
    if (n >= HEADER)
        fprintf(stderr, ", sizes %lld %lld %lld", (long long)rocq[0], (long long)rocq[1],
                (long long)rocq[2]);
    fprintf(stderr, "\n");
    unit_fail(what);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    uint8_t mode = difffuzz_u8(&in);
    uint16_t a_bytes = difffuzz_u16(&in);
    size_t a = (mode & 0x10) ? a_bytes % 9u : a_bytes % (MAX_ALPHA + 1u);
    int mn = difffuzz_u8(&in) % 22;
    uint8_t mx_byte = difffuzz_u8(&in);
    int mx = (mode & 0x60) == 0x60 ? mx_byte % 22 : mn + mx_byte % (22 - mn);
    size_t total = a + ((mode >> 2) & 3);
    int how = mode & 3;
    if ((how == 1 || how == 3) && mn > mx)
        how = 2;

    uint8_t length[MAX_ALPHA + MAX_EXTRA];
    int64_t length64[MAX_ALPHA + MAX_EXTRA], perm0[MAX_ALPHA + MAX_EXTRA];
    for (size_t i = 0; i < total; i++) {
        uint8_t b = difffuzz_u8(&in);
        int l = b;
        if (i < a) {
            switch (how) {
            case 0: l = 1 + b % 20; break;
            case 1: l = mn + b % (mx - mn + 1); break;
            case 2: l = b % 22; break;
            default:
                l = mn - 1 + b % (mx - mn + 3);
                l = l < 0 ? 0 : l > 21 ? 21 : l;
                break;
            }
        }
        length[i] = (uint8_t)l;
        length64[i] = l;
        perm0[i] = (int32_t)difffuzz_u32(&in);
    }
    if (how == 0 && a > 0) { /* decompress.c:339-344 */
        mn = 32;
        mx = 0;
        for (size_t i = 0; i < a; i++) {
            if (length[i] > mx)
                mx = length[i];
            if (length[i] < mn)
                mn = length[i];
        }
    }
    tables_case c = {a, total, mn, mx, length};

    /* The Oracle, on the first a lengths: limit and base in two's complement. */
    lean_object *r = bzip2_difffuzz_lean_create_decode_tables(unit_bytes(length, a),
                                                              (uint32_t)mn, (uint32_t)mx);
    if (unit_size(r) != 4 * ORACLE_WORDS || unit_word(r, 0) != CODE_LEN ||
        unit_word(r, 1) != CODE_LEN || unit_word(r, 2) != MAX_ALPHA) {
        print_case(&c);
        fprintf(stderr, "%zu bytes\n", unit_size(r));
        unit_fail("BZ2_hbCreateDecodeTables: the Lean Oracle returned tables of a wrong size");
    }
    int64_t lean[ORACLE_WORDS];
    for (size_t k = 0; k < ORACLE_WORDS; k++)
        lean[k] = (k >= LIMIT && k < PERM) ? (int64_t)(int32_t)unit_word(r, k)
                                           : (int64_t)unit_word(r, k);
    lean_dec(r);

    /* 1. create_decode_tables against createDecodeTables: every word. */
    int64_t rocq[MAX_WORDS];
    difffuzz_arg args1[] = {DIFFFUZZ_ARRAY(length64, a), DIFFFUZZ_INT(mn), DIFFFUZZ_INT(mx)};
    size_t n = difffuzz_ocaml("BZ2_hbCreateDecodeTables.create_decode_tables", 3, args1, rocq,
                              MAX_WORDS);
    if (n != ORACLE_WORDS)
        wrong_size("BZ2_hbCreateDecodeTables: create_decode_tables returned tables of a wrong size",
                   &c, rocq, n);
    for (size_t k = 0; k < ORACLE_WORDS; k++)
        if (rocq[k] != lean[k])
            differ("BZ2_hbCreateDecodeTables: create_decode_tables and createDecodeTables differ",
                   &c, k, rocq[k], "Lean", lean[k]);

    /* 2. cdt_loops, as a proof states the C function, against createDecodeTables on what both
       define; perm past the coded symbols against its initial contents. */
    difffuzz_arg args2[] = {DIFFFUZZ_ARRAY(length64, total), DIFFFUZZ_INT(a), DIFFFUZZ_INT(mn),
                            DIFFFUZZ_INT(mx), DIFFFUZZ_ARRAY(perm0, total)};
    n = difffuzz_ocaml("BZ2_hbCreateDecodeTables.cdt_loops", 5, args2, rocq, MAX_WORDS);
    if (n != PERM + total || rocq[2] != (int64_t)total)
        wrong_size("BZ2_hbCreateDecodeTables: cdt_loops returned tables of a wrong size", &c, rocq,
                   n);
    for (size_t k = 0; k < PERM; k++)
        if (k != 2 && rocq[k] != lean[k])
            differ("BZ2_hbCreateDecodeTables: cdt_loops and createDecodeTables differ", &c, k,
                   rocq[k], "Lean", lean[k]);
    size_t pp = 0;
    for (size_t i = 0; i < a; i++)
        if (length[i] >= mn && length[i] <= mx)
            pp++;
    for (size_t i = 0; i < total; i++) {
        if (i < pp && rocq[PERM + i] != lean[PERM + i])
            differ("BZ2_hbCreateDecodeTables: cdt_loops and createDecodeTables differ", &c,
                   PERM + i, rocq[PERM + i], "Lean", lean[PERM + i]);
        if (i >= pp && rocq[PERM + i] != perm0[i])
            differ("BZ2_hbCreateDecodeTables: cdt_loops changed perm past the coded symbols", &c,
                   PERM + i, rocq[PERM + i], "on entry", perm0[i]);
    }
    return 0;
}
