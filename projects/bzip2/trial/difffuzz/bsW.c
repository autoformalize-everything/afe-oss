/* Differential fuzzing of the Rocq copy of bsW's Oracle function against the Lean Oracle
   (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.BitIO.BitWriter.writeBits, through bzip2_difffuzz_lean_write_bits
          (ffi/Bzip2/DiffFuzz/bsW.lean).
   Rocq:  Bzip2Spec.WriteBits (rocqspec/theories/WriteBits.v), extracted to OCaml
          (rocqspec/ocaml/WriteBits.ml), through the closures of bsW.ml.

   Preconditions. Neither Rocq track has a theorem about bsW yet (vst/results/bsW.toml and
   refinedc/results/bsW.toml are at L0, with no preconditions). So the harness keeps the
   conditions under which bsW has no undefined behaviour and the writer that the state it leaves
   holds is the Oracle's writeBits of the writer that the state it starts from holds
   (trial/oracle-map.tsv: "abstract EState to the bits zbits[0..numZ) ++ top bsLive bits of
   bsBuff; requires n <= 24 and v < 2^n"). A proof has to assume at least these. In the words of
   a proof, with bsLive, bsBuff and numZ the EState's fields, zbits the bytes its field zbits
   points to, and n and v bsW's arguments:
     - 0 <= bsLive <= 32 and bsBuff mod 2^(32 - bsLive) = 0: bsBuff's bits below its bsLive
       pending ones are 0 (BZ2_bsInitWrite, compress.c:39-40, and every bsW keep this). bsLive
       is drawn in 0..32; bsBuff's top bsLive bits come from the input and its other bits are 0;
     - 0 <= numZ and numZ + bsLive / 8 <= length zbits: bsNEEDW stores bsLive / 8 bytes from
       zbits[numZ] (compress.c:60-66). numZ is drawn in 0..63, and zbits has numZ + 4 + e
       entries (e = 0..3), each any byte: the writer is made of the first numZ, and bsNEEDW
       overwrites some of the others;
     - 0 <= n and 0 < bsLive mod 8 + n <= 32: bsNEEDW leaves bsLive mod 8, so the shift
       32 - bsLive - n of compress.c:76 is in 0..31. n is drawn within this (below);
     - 0 <= v < 2^n: compress.c:76 or-s v in unmasked. v is drawn below 2^n.
   Every call in compress.c (85-88, 96, 505-537, 564-566, 584-586, 648-650) has 1 <= n <= 24,
   the oracle-map's bound, and starts from bsLive <= 31. A proof may state these tighter bounds
   instead, since they are subsets of the above (n's modes 0 and 1 below).

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments:
     1 byte   mode: bits 0-1, how n is drawn from its byte b, with m = bsLive mod 8:
                0, 1  1 + b % 24, as every call is;
                2     any n the C takes: 1 + b % 32 when m = 0, b % (33 - m) otherwise;
                3     the largest, 32 - m (bsLive ends at 32);
              bits 2-3, how v is drawn below 2^n: 0 and 1, the low n bits of its 4 bytes;
              2, 2^n - 1; 3, 0;
              bit 4: bsBuff's pending bits all 1, instead of from its 4 bytes;
              bits 5-6: e
     1 byte   bsLive = byte % 33
     4 bytes  bsBuff (little-endian), of which the top bsLive bits are kept
     1 byte   n's byte b
     4 bytes  v (little-endian), of which the low n bits are kept
     1 byte   numZ = byte % 64
     1 byte   per entry of zbits, numZ + 4 + e of them

   w is the writer the decoded state holds, computed here: buf = zbits[0..numZ) followed by the
   top bsLive / 8 bytes of bsBuff, nbits = bsLive % 8, and acc = the nbits bits after those
   bytes. Checks, each printing `AFE-FUZZ: bsW: ...` on a disagreement:
     1. write_bits w n v, the copy of the Oracle function, equals the Oracle's w.writeBits n v:
        nbits, acc, the size of buf, and every byte of buf.
     2. bs_writer, the writer the proofs give a C state (WriteBits.v), equals w on the decoded
        state, and the Oracle's w.writeBits n v on the state that bsW leaves (compress.c:58-78,
        copied below and run on an EState): nbits, acc, the size of buf, and every byte. Together
        these say that bs_writer of the state bsW leaves is writeBits of bs_writer of the state
        it starts from. This is what the VST and RefinedC proofs will state about bsW (not proved
        yet), checked here by testing. */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "bzlib_private.h"
#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.bsW's @[export] declarations (no `_` in the module name to
   double). */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_bsW(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_write_bits(lean_object *buf, uint32_t acc_lo,
                                                   uint32_t acc_hi, uint32_t nbits, uint32_t n,
                                                   uint32_t v);

/* upstream/compress.c:58-78, verbatim: bsW is static there, so it is copied to run it here. */
#define bsNEEDW(nz)                           \
{                                             \
   while (s->bsLive >= 8) {                   \
      s->zbits[s->numZ]                       \
         = (UChar)(s->bsBuff >> 24);          \
      s->numZ++;                              \
      s->bsBuff <<= 8;                        \
      s->bsLive -= 8;                         \
   }                                          \
}


/*---------------------------------------------------*/
static
__inline__
void bsW ( EState* s, Int32 n, UInt32 v )
{
   bsNEEDW ( n );
   s->bsBuff |= (v << (32 - s->bsLive - n));
   s->bsLive += n;
}

#define MAX_NUMZ 63
#define MAX_ZBITS (MAX_NUMZ + 4 + 3)
/* A writer's buf: numZ bytes, at most 4 of bsBuff's, at most 4 that writeBits adds. */
#define MAX_BUF (MAX_NUMZ + 8)
/* A writer as the OCaml side returns it: nbits, acc, the size of buf, then buf. */
#define MAX_WORDS (3 + MAX_BUF)

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_bsW);
    return 0;
}

/* A writer: nbits, acc, and buf (each byte widened, to compare with the Rocq side's ints). */
typedef struct {
    int64_t nbits;
    uint64_t acc;
    size_t size;
    int64_t buf[MAX_BUF];
} writer;

typedef struct {
    uint32_t bs_buff;
    int bs_live, num_z, n;
    uint32_t v;
    size_t total;
    const uint8_t *zbits;
    const writer *w;
} bsw_case;

static void print_writer(const char *name, const writer *w)
{
    fprintf(stderr, "%s: nbits %lld, acc %llu, buf (%zu):", name, (long long)w->nbits,
            (unsigned long long)w->acc, w->size);
    for (size_t i = 0; i < w->size; i++)
        fprintf(stderr, " %lld", (long long)w->buf[i]);
    fprintf(stderr, "\n");
}

static void print_case(const bsw_case *c)
{
    fprintf(stderr, "bsBuff 0x%08x, bsLive %d, numZ %d, n %d, v 0x%x, zbits (%zu):", c->bs_buff,
            c->bs_live, c->num_z, c->n, c->v, c->total);
    for (size_t i = 0; i < c->total; i++)
        fprintf(stderr, " %d", c->zbits[i]);
    fprintf(stderr, "\n");
    print_writer("w", c->w);
}

/* The Rocq side's writer `rocq` (m ints) against `expected`; on a difference, print the case,
   both writers and the first field that differs, and fail with `what`. */
static void compare(const char *what, const bsw_case *c, const int64_t *rocq, size_t m,
                    const char *name, const writer *expected)
{
    const char *field = NULL;
    size_t byte = 0;
    if (m < 3 || rocq[2] < 0 || m != 3 + (size_t)rocq[2])
        field = "the number of words";
    else if (rocq[0] != expected->nbits)
        field = "nbits";
    else if (rocq[1] < 0 || (uint64_t)rocq[1] != expected->acc)
        field = "acc";
    else if ((size_t)rocq[2] != expected->size)
        field = "the size of buf";
    else
        for (size_t i = 0; i < expected->size && field == NULL; i++)
            if (rocq[3 + i] != expected->buf[i]) {
                field = "a byte of buf, at";
                byte = i;
            }
    if (field == NULL)
        return;
    print_case(c);
    fprintf(stderr, "Rocq (%zu words):", m);
    for (size_t i = 0; i < m; i++)
        fprintf(stderr, " %lld", (long long)rocq[i]);
    fprintf(stderr, "\n");
    print_writer(name, expected);
    fprintf(stderr, "first difference: %s", field);
    if (strcmp(field, "a byte of buf, at") == 0)
        fprintf(stderr, " %zu", byte);
    fprintf(stderr, "\n");
    unit_fail(what);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    uint8_t mode = difffuzz_u8(&in);
    int live = difffuzz_u8(&in) % 33;
    uint32_t buff_bytes = difffuzz_u32(&in);
    uint8_t n_byte = difffuzz_u8(&in);
    uint32_t v_bytes = difffuzz_u32(&in);
    int num_z = difffuzz_u8(&in) % (MAX_NUMZ + 1);
    size_t total = (size_t)num_z + 4 + ((mode >> 5) & 3);
    uint8_t zbits[MAX_ZBITS];
    int64_t zbits64[MAX_ZBITS];
    for (size_t i = 0; i < total; i++) {
        zbits[i] = difffuzz_u8(&in);
        zbits64[i] = zbits[i];
    }

    /* bsBuff: its top bsLive bits, the others 0. */
    uint32_t pending = (mode & 0x10) ? 0xffffffffu : buff_bytes;
    uint32_t buff = live == 0 ? 0 : (uint32_t)(((uint64_t)pending >> (32 - live)) << (32 - live));
    int m = live % 8;
    int n;
    switch (mode & 3) {
    case 2: n = m == 0 ? 1 + n_byte % 32 : n_byte % (33 - m); break;
    case 3: n = 32 - m; break;
    default: n = 1 + n_byte % 24; break;
    }
    uint32_t mask = (uint32_t)((UINT64_C(1) << n) - 1);
    uint32_t v;
    switch ((mode >> 2) & 3) {
    case 2: v = mask; break;
    case 3: v = 0; break;
    default: v = v_bytes & mask; break;
    }

    /* w, the writer the state holds. */
    writer w;
    w.size = 0;
    for (int i = 0; i < num_z; i++)
        w.buf[w.size++] = zbits[i];
    for (int k = 0; k < live / 8; k++)
        w.buf[w.size++] = (uint8_t)(buff >> (24 - 8 * k));
    w.nbits = m;
    w.acc = live == 0 ? 0 : (buff >> (32 - live)) & ((1u << m) - 1);
    bsw_case c = {buff, live, num_z, n, v, total, zbits, &w};

    /* The Oracle: w.writeBits n v. */
    uint8_t wbytes[MAX_BUF];
    for (size_t i = 0; i < w.size; i++)
        wbytes[i] = (uint8_t)w.buf[i];
    lean_object *r = bzip2_difffuzz_lean_write_bits(unit_bytes(wbytes, w.size),
                                                    (uint32_t)w.acc, (uint32_t)(w.acc >> 32),
                                                    (uint32_t)w.nbits, (uint32_t)n, v);
    writer lean;
    if (unit_size(r) < 16 || unit_word(r, 3) > MAX_BUF ||
        unit_size(r) != 4 * (4 + (size_t)unit_word(r, 3))) {
        print_case(&c);
        fprintf(stderr, "%zu bytes\n", unit_size(r));
        unit_fail("bsW: the Lean Oracle returned a writer of a wrong size");
    }
    lean.nbits = unit_word(r, 0);
    lean.acc = (uint64_t)unit_word(r, 1) | (uint64_t)unit_word(r, 2) << 32;
    lean.size = unit_word(r, 3);
    for (size_t i = 0; i < lean.size; i++)
        lean.buf[i] = unit_word(r, 4 + i);
    lean_dec(r);

    /* 1. write_bits against writeBits, every field. */
    int64_t rocq[MAX_WORDS];
    difffuzz_arg args1[] = {DIFFFUZZ_ARRAY(w.buf, w.size), DIFFFUZZ_INT(w.acc),
                            DIFFFUZZ_INT(w.nbits), DIFFFUZZ_INT(n), DIFFFUZZ_INT(v)};
    size_t k = difffuzz_ocaml("bsW.write_bits", 5, args1, rocq, MAX_WORDS);
    compare("bsW: write_bits and writeBits differ", &c, rocq, k, "Lean", &lean);

    /* 2. bs_writer on the state before (against w) and on the state bsW leaves (against
       writeBits). */
    difffuzz_arg args2[] = {DIFFFUZZ_ARRAY(zbits64, total), DIFFFUZZ_INT(num_z),
                            DIFFFUZZ_INT(buff), DIFFFUZZ_INT(live)};
    k = difffuzz_ocaml("bsW.bs_writer", 4, args2, rocq, MAX_WORDS);
    compare("bsW: bs_writer is not the writer the state holds", &c, rocq, k, "w", &w);

    static EState s;
    uint8_t zbits_after[MAX_ZBITS];
    int64_t zbits_after64[MAX_ZBITS];
    for (size_t i = 0; i < total; i++)
        zbits_after[i] = zbits[i];
    s.zbits = zbits_after;
    s.numZ = num_z;
    s.bsBuff = buff;
    s.bsLive = live;
    bsW(&s, n, v);
    for (size_t i = 0; i < total; i++)
        zbits_after64[i] = zbits_after[i];
    difffuzz_arg args3[] = {DIFFFUZZ_ARRAY(zbits_after64, total), DIFFFUZZ_INT(s.numZ),
                            DIFFFUZZ_INT(s.bsBuff), DIFFFUZZ_INT(s.bsLive)};
    k = difffuzz_ocaml("bsW.bs_writer", 4, args3, rocq, MAX_WORDS);
    compare("bsW: bs_writer after bsW and writeBits differ", &c, rocq, k, "Lean", &lean);
    return 0;
}
