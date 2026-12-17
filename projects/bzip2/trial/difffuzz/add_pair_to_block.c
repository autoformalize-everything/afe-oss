/* Differential fuzzing of the Rocq copy of add_pair_to_block's Oracle function against the Lean
   Oracle (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Compress.Blocks.addPairToBlock, through
          bzip2_difffuzz_lean_add_pair_to_block, and Bzip2.Oracle.Crc.table, the table its CRC
          step reads, through bzip2_difffuzz_lean_crc_table
          (ffi/Bzip2/DiffFuzz/add_pair_to_block.lean).
   Rocq:  Bzip2Spec.AddPairToBlock (rocqspec/theories/AddPairToBlock.v): add_pair_to_block and
          crc_table, extracted to OCaml (rocqspec/ocaml/AddPairToBlock.ml), through the closures
          of add_pair_to_block.ml.

   Preconditions. Neither Rocq track has a theorem about add_pair_to_block yet
   (vst/results/add_pair_to_block.toml and refinedc/results/add_pair_to_block.toml are at L0,
   with no preconditions), so the harness keeps those trial/oracle-map.tsv gives and what the C
   needs to have no undefined behaviour, which a proof has to assume at least. In the words of a
   proof about add_pair_to_block(s), with st the rl_state that s's fields stand for
   (rl_block st = s->block[0 .. s->nblock-1], rl_crc st = s->blockCRC, rl_in_use st = s->inUse,
   rl_ch st = Some s->state_in_ch, rl_len st = s->state_in_len), each with how the decoding below
   keeps it:
     - s points to an EState that the function may read and write: each side takes the state
       as a value.
     - s->state_in_ch < 256, so rl_ch st = Some ch with 0 <= ch < 256: the callers test it
       (bzlib.c:254, 277), and the Oracle's None case is that test (s->inUse[256] would be past
       the array, bzlib.c:223). ch is a byte.
     - 1 <= s->state_in_len <= 255, i.e. 1 <= rl_len st <= 255: at 0 the switch's default writes
       s->inUse[-4] (bzlib.c:238), and ADD_CHAR_TO_BLOCK cuts a run at 255 (bzlib.c:276). len is
       drawn in 1..255.
     - s->blockCRC is any UInt32: 0 <= rl_crc st < 2^32. Any 4 bytes, or 0xffffffff.
     - s->inUse has 256 entries (bzlib_private.h:237), each True (1) or False (0)
       (bzlib_private.h:49-50), and rl_in_use st is those 256 as bools: 256 flags.
     - s->nblock = length (rl_block st), every s->block[i] below it is a byte, and the array
       s->block points to has room for 5 more bytes (the most a run writes: the default case
       writes s->block[nblock .. nblock+4], bzlib.c:239-244), with nblock + 5 <= 2^31 - 1 (nblock
       is an Int32): nblock is 0..4095, each byte any. Both sides' blocks grow as they are
       written, so the room needs no decoding.
     - s->block's array and *s do not overlap (it is arr2, bzlib.c:178, 198): here the block and
       inUse are separate arrays.
     - BZ2_crc32Table holds crc_table (crctable.c:31-99): check 0 compares crc_table with the
       Oracle's Crc.table, and fuzz/unit/crc_diff.c compares Crc.table with BZ2_crc32Table.
   The Oracle and the copy are defined outside these too (state_in_ch = 256, len 0 or above
   255), but no input is drawn there.

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments:
     1 byte   mode: bits 0-1, how len is drawn from its byte b:
                1  1 + b % 6: 1..6, the switch's cases 1, 2 and 3 and its default
                   (bzlib.c:224-246), with the count bytes 0..2;
                2  255 - b % 8: 248..255, up to the longest run (count bytes 244..251);
                0, 3  1 + b % 255: any length;
              bit 2: if len >= 4, ch = len - 4, so that both inUse writes (bzlib.c:223, 238) are
              to one entry;
              bits 3-4: inUse on entry: 0 all False (as prepare_new_block leaves it,
              bzlib.c:124); 2 all True; 1 and 3 one flag per bit of its 32 bytes;
              bit 5: blockCRC = 0xffffffff (BZ_INITIALISE_CRC, as at the start of a block,
              bzlib.c:123) instead of its 4 bytes;
              bit 6: nblock = u16 % 4096 instead of u16 % 16
     1 byte   ch (bit 2 may replace it)
     1 byte   len's byte b
     4 bytes  blockCRC, little-endian (bit 5 replaces it)
     2 bytes  nblock's u16, little-endian
     32 bytes inUse: entry 8k + j is bit j of byte k (bits 3-4 1 or 3)
     nblock bytes  block[0 .. nblock-1]

   Checks, each printing `AFE-FUZZ: add_pair_to_block: ...` on a disagreement:
     0. Once, in LLVMFuzzerInitialize: crc_table, the copy of the table BZ_UPDATE_CRC reads,
        equals the Oracle's Crc.table: 256 entries, every entry.
     1. add_pair_to_block st, the copy of the Oracle function, equals the Oracle's
        addPairToBlock on the same state, on every field: the sizes of block and inUse,
        blockCRC, ch and len, every byte of block and every entry of inUse. */

#include <stdint.h>
#include <stdio.h>

#include "difffuzz.h"

/* Generated from Bzip2.DiffFuzz.add_pair_to_block's @[export] declarations; Lean's name mangling
   doubles every `_` of the module name. */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_add__pair__to__block(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_add_pair_to_block(lean_object *block, uint32_t crc,
                                                          lean_object *in_use, uint32_t ch,
                                                          uint32_t len);
extern lean_object *bzip2_difffuzz_lean_crc_table(lean_object *unit);

#define MAX_NBLOCK 4095
#define IN_USE 256    /* EState's inUse (bzlib_private.h:237) */
#define CRC_TABLE 256 /* BZ2_crc32Table (crctable.c:31) */
/* Both sides' states, as words: the sizes of block and inUse, blockCRC, state_in_ch,
   state_in_len, then block and inUse. A run adds at most 5 bytes to the block. */
#define HEADER 5
#define MAX_WORDS (HEADER + MAX_NBLOCK + 5 + IN_USE)

/* 0. crc_table against Crc.table, every entry. */
static void check_crc_table(void)
{
    lean_object *r = bzip2_difffuzz_lean_crc_table(lean_box(0));
    int64_t rocq[CRC_TABLE + 1];
    difffuzz_arg args[] = {DIFFFUZZ_INT(0)};
    size_t n = difffuzz_ocaml("add_pair_to_block.crc_table", 1, args, rocq, CRC_TABLE + 1);
    if (n != CRC_TABLE || unit_size(r) != 4 * CRC_TABLE) {
        fprintf(stderr, "crc_table: Rocq %zu entries, Lean %zu bytes\n", n, unit_size(r));
        unit_fail("add_pair_to_block: crc_table and Crc.table have different sizes");
    }
    for (size_t i = 0; i < CRC_TABLE; i++)
        if (rocq[i] != (int64_t)unit_word(r, i)) {
            fprintf(stderr, "crc_table[%zu]: Rocq %lld, Lean %u\n", i, (long long)rocq[i],
                    unit_word(r, i));
            unit_fail("add_pair_to_block: crc_table and Crc.table differ");
        }
    lean_dec(r);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_add__pair__to__block);
    check_crc_table();
    return 0;
}

typedef struct {
    uint8_t mode;
    int ch, len;
    uint32_t crc;
    size_t nblock;
    const uint8_t *in_use;
} apb_case;

static void print_case(const apb_case *c)
{
    fprintf(stderr,
            "mode 0x%02x: state_in_ch %d, state_in_len %d, blockCRC 0x%08x, nblock %zu, "
            "inUse[ch] %d",
            c->mode, c->ch, c->len, (unsigned)c->crc, c->nblock, c->in_use[c->ch]);
    if (c->len >= 4)
        fprintf(stderr, ", inUse[len - 4] %d", c->in_use[c->len - 4]);
    fprintf(stderr, " on entry\n");
}

/* Word k of a state whose block has nblock bytes, by name. */
static void print_word(size_t k, size_t nblock)
{
    static const char *const header[HEADER] = {"the size of block", "the size of inUse",
                                               "blockCRC", "state_in_ch", "state_in_len"};
    if (k < HEADER)
        fprintf(stderr, "%s", header[k]);
    else if (k < HEADER + nblock)
        fprintf(stderr, "block[%zu]", k - HEADER);
    else
        fprintf(stderr, "inUse[%zu]", k - HEADER - nblock);
}

static void differ(const apb_case *c, size_t k, size_t nblock, int64_t rocq, int64_t lean)
{
    print_case(c);
    print_word(k, nblock);
    fprintf(stderr, ": Rocq %lld, Lean %lld\n", (long long)rocq, (long long)lean);
    unit_fail("add_pair_to_block: add_pair_to_block and addPairToBlock differ");
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    uint8_t in_use[IN_USE];
    apb_case c;
    c.mode = difffuzz_u8(&in);
    c.ch = difffuzz_u8(&in);
    uint8_t len_byte = difffuzz_u8(&in);
    switch (c.mode & 3) {
    case 1: c.len = 1 + len_byte % 6; break;
    case 2: c.len = 255 - len_byte % 8; break;
    default: c.len = 1 + len_byte % 255; break;
    }
    if ((c.mode & 0x04) && c.len >= 4)
        c.ch = c.len - 4;
    c.crc = difffuzz_u32(&in);
    if (c.mode & 0x20)
        c.crc = 0xffffffffu;
    uint16_t nblock_word = difffuzz_u16(&in);
    c.nblock = (c.mode & 0x40) ? nblock_word % (MAX_NBLOCK + 1u) : nblock_word % 16u;
    c.in_use = in_use;

    int64_t in_use64[IN_USE];
    for (size_t k = 0; k < IN_USE / 8; k++) {
        uint8_t bits = difffuzz_u8(&in);
        for (size_t j = 0; j < 8; j++) {
            uint8_t flag;
            switch ((c.mode >> 3) & 3) {
            case 0: flag = 0; break;
            case 2: flag = 1; break;
            default: flag = (bits >> j) & 1; break;
            }
            in_use[8 * k + j] = flag;
            in_use64[8 * k + j] = flag;
        }
    }
    uint8_t block[MAX_NBLOCK];
    int64_t block64[MAX_NBLOCK];
    for (size_t i = 0; i < c.nblock; i++) {
        block[i] = difffuzz_u8(&in);
        block64[i] = block[i];
    }

    /* The Oracle. */
    lean_object *r = bzip2_difffuzz_lean_add_pair_to_block(
        unit_bytes(block, c.nblock), c.crc, unit_bytes(in_use, IN_USE), (uint32_t)c.ch,
        (uint32_t)c.len);
    size_t lean_n = unit_size(r) / 4;
    if (unit_size(r) % 4 != 0 || lean_n < HEADER || lean_n > MAX_WORDS ||
        lean_n != HEADER + (size_t)unit_word(r, 0) + unit_word(r, 1)) {
        print_case(&c);
        fprintf(stderr, "%zu bytes\n", unit_size(r));
        unit_fail("add_pair_to_block: the Lean Oracle returned a malformed state");
    }
    int64_t lean[MAX_WORDS];
    for (size_t k = 0; k < lean_n; k++)
        lean[k] = unit_word(r, k);
    lean_dec(r);

    /* The Rocq copy. */
    int64_t rocq[MAX_WORDS];
    difffuzz_arg args[] = {DIFFFUZZ_ARRAY(block64, c.nblock), DIFFFUZZ_INT(c.crc),
                           DIFFFUZZ_ARRAY(in_use64, IN_USE), DIFFFUZZ_INT(c.ch),
                           DIFFFUZZ_INT(c.len)};
    size_t n = difffuzz_ocaml("add_pair_to_block.add_pair_to_block", 5, args, rocq, MAX_WORDS);
    if (n < HEADER || rocq[0] < 0 || rocq[1] < 0 || n != (size_t)(HEADER + rocq[0] + rocq[1])) {
        print_case(&c);
        fprintf(stderr, "%zu words\n", n);
        unit_fail("add_pair_to_block: the Rocq copy returned a malformed state");
    }

    /* 1. add_pair_to_block against addPairToBlock: the header (so both have the same sizes),
       then every byte of block and every entry of inUse. */
    for (size_t k = 0; k < HEADER; k++)
        if (rocq[k] != lean[k])
            differ(&c, k, (size_t)lean[0], rocq[k], lean[k]);
    for (size_t k = HEADER; k < n; k++)
        if (rocq[k] != lean[k])
            differ(&c, k, (size_t)lean[0], rocq[k], lean[k]);
    return 0;
}
