/* Differential fuzzing of the Rocq copy of unRLE_obuf_to_output_FAST's Oracle function against
   the Lean Oracle (trial/README.md, "The Rocq–Lean differential fuzzer").

   Lean:  Bzip2.Oracle.Stream.Decompress.Output.run with small = false, through
          bzip2_difffuzz_lean_output_run, and Bzip2.Oracle.Decompress.Block.Rand.rNums, the
          table its randomisation mask reads, through bzip2_difffuzz_lean_rand_nums
          (ffi/Bzip2/DiffFuzz/unRLE_obuf_to_output_FAST.lean).
   Rocq:  Bzip2Spec.OutputRun (rocqspec/theories/OutputRun.v): output_run false, the copy of
          run false, and rand_nums, extracted to OCaml (rocqspec/ocaml/OutputRun.ml), through
          the closures of unRLE_obuf_to_output_FAST.ml.
   C:     unRLE_obuf_to_output_FAST itself (upstream/bzlib.c:535-682), from bzlib.c included
          below.

   Preconditions. Neither Rocq track has a theorem about unRLE_obuf_to_output_FAST yet
   (vst/results/unRLE_obuf_to_output_FAST.toml and refinedc/results/unRLE_obuf_to_output_FAST.toml
   are at L0, with no preconditions; VST's L1 is blocked by the function's gotos). So the harness
   keeps what trial/oracle-map.tsv gives (small = false) and the conditions under which the C has
   no undefined behaviour and computes the Oracle's run (OutputRun.v's header states what it
   then computes), which a proof has to assume at least. In the words of a proof about
   unRLE_obuf_to_output_FAST(s), with st the out_state that s's fields stand for
   (out_tt st = s->tt[0 .. nblock-1] for nblock = s->save_nblock = out_nblock st,
   out_randomised st = s->blockRandomised, walk_t_pos = s->tPos, walk_used = s->nblock_used,
   rand_n_to_go = s->rNToGo, rand_t_pos = s->rTPos, out_k0 st = s->k0,
   out_state_out_len st = s->state_out_len, out_state_out_ch st = s->state_out_ch,
   out_crc st = s->calculatedBlockCRC, out_stored_crc st = s->storedBlockCRC) and
   avail = s->strm->avail_out, each with how the decoding below keeps it:
     - small = false: the caller calls this function only when s->smallDecompress is False
       (bzlib.c:820-822). Both sides are called with small = false.
     - 1 <= s->blockSize100k <= 9 (decompress.c:207-209) and 1 <= nblock <= 100000 *
       s->blockSize100k (the decoder stops a block at nblockMAX, decompress.c:358, 410-427, and
       needs origPtr < nblock, decompress.c:497-498): nblock is drawn in 1..16, 1..64, 1..512
       or 1..4096, or, for one input in 4096 (by a hash of it), in 65536..262143, where links
       and tPos go past 16 bits (up to 18 of the 24 bits a link has); blockSize100k in the
       levels that hold nblock. Not up to 900000: the Rocq side holds tt as a list of binary
       numbers, and with nblock up to 900000 an input took up to 8.7 s and the process 1.5 GB
       (libFuzzer stops at 2 GB), while nothing in the C, the Oracle or the copy depends on
       the size between 2^16 and 900000 (UInt32 tPos, 24-bit links, Nat, Z).
     - s->tt points to at least nblock UInt32s, the first nblock of which are out_tt st, so
       length (out_tt st) = nblock (the decoder allocates 100000 * blockSize100k,
       decompress.c:218). The C side gets exactly nblock, in an allocation of their own, so
       that AddressSanitizer reports any read past them.
     - Every link is below nblock (Z.shiftr e 8 < nblock for each entry e of out_tt st, so
       e < 2^32), and so is s->tPos. The decoder's links are a permutation of 0..nblock-1
       (decompress.c:566-570) and its tPos one of them (decompress.c:572-580). Under this the
       bound check of BZ_GET_FAST and BZ_GET_FAST_C (bzlib_private.h:446, 453) never fails, as
       the Oracle assumes (Output.lean's module doc), and every read of s->tt is below nblock.
       Links are drawn in three ways, all below nblock (mode, below), and tPos below nblock.
     - 0 <= s->nblock_used <= nblock + 2: the decoder starts it at 1 (decompress.c:573-580),
       and a call leaves it at most nblock + 2: four equal bytes that end the block make the
       walk take the count and the byte after it from past the end (bzlib.c:582-586,
       658-660), and the call can run out of room while it writes that run, before it finds
       the corruption (bzlib.c:560-561, 633-634). Drawn in that range.
     - 0 <= s->k0 <= 255: an Int32 that holds a byte (BZ_GET_FAST stores a UChar,
       bzlib_private.h:448, 455; bzlib.c:585-586, 660). Drawn as a byte.
     - 0 <= s->state_out_len <= 2^31 - 1, an Int32 (the decoder leaves 0..259 between calls,
       bzlib.c:584, 659): mostly 0..259, sometimes up to 2^31 - 1.
     - s->state_out_ch is a byte; s->calculatedBlockCRC and s->storedBlockCRC are any UInt32.
     - For a randomised block: 0 <= s->rTPos <= 511 (BZ2_rNums has 512 entries,
       randtable.c:26) and 0 <= s->rNToGo <= 2^31 - 1, an Int32 (BZ_RAND_UPD_MASK leaves it in
       0..998 between calls, bzlib_private.h:143-149). Kept for every block (the plain fast loop
       does not touch them): rTPos in 0..511, rNToGo mostly 0..999, sometimes up to 2^31 - 1.
     - 0 <= avail <= 2^32 - 1, an unsigned int, with avail writable bytes at s->strm->next_out,
       apart from *s, *s->strm and s->tt. avail is drawn in 0..1, 0..7, 0..255, 0..65535, or
       is 2^32 - 1, and then cut (cut_room): to at most 63 for nblock > 512, and 255 for
       nblock > 64 or state_out_len > 259; for a large block it is set to state_out_len (0 if
       that is over 259) + 1 + avail % 63, room for the pending run and 1..63 bytes more, so
       that the walk takes steps, in links past 2^16 (what a large block is for). The cuts are
       for the Rocq side's time: about 6 us a byte written (its CRC step, crc_update_byte of
       AddPairToBlock.v, works on binary numbers), and a step of the walk that reads tt[i]
       walks the list to entry i. A call writes at most state_out_len + 52 * (nblock + 2)
       bytes (a walk takes at most nblock + 2 steps, and writes at most 259 bytes per 5 of
       them: four equal bytes and a count), so an uncut call (nblock <= 64, state_out_len <=
       259) writes at most 259 + 52 * 66 < 4096 bytes, and a large block's call at most
       259 + 63. The C side gets a buffer of min(avail, 4096) bytes of its own, so
       AddressSanitizer reports a write past the room.
     - s->strm points to a bz_stream; total_out_lo32 and total_out_hi32 are any values (not
       modelled; their sums wrap as unsigned ints, bzlib.c:552-553, 664-667). Drawn as any.
   The Oracle and the copy are defined outside these too, but no input is drawn there.

   Input, read front to back; past its end the bytes come from a generator seeded by the input
   (difffuzz.h), so every input gives full-size arguments:
     1 byte   mode: bits 0-1, nblock = 1 + u % 16, 64, 512 or 4096 (u the 2 bytes below), or a
              large block (header, above): if the input has 4 bytes or more and the top 12 bits
              of its 32-bit FNV-1a hash are 0, nblock = 65536 + u32 % 196608, u32 the 4 bytes
              after u. Not shorter inputs: libFuzzer runs the inputs of one byte again and
              again;
              bits 2-3, the links: 0 and 1, the cycle i -> (i + 1) % nblock, so that the walk
              reads the bytes in index order and their pattern is the walk's; 2, the links of
              the inverse transform of the bytes, as decompress.c:566-570 makes them (a
              permutation); 3, each any number below nblock;
              bits 4-6, the bytes' pattern (below); bit 7, blockRandomised
     1 byte   mode2: bits 0-1, the state on entry: 0 and 1, as the decoder leaves it after a
              block (decompress.c:524-526, 572-580; Parser.finishBlock): the walk's first step
              from origPtr taken, state_out_len 0, state_out_ch 0, the CRC 0xffffffff; 2, near
              the end, nblock_used in nblock - 5 .. nblock + 2; 3, anywhere, nblock_used in
              0..nblock + 2;
              bits 2-4, the room of each call (below);
              bits 5-7, the number of calls, 1..8 (1 for a large block, 1..2 for nblock > 512,
              by bit 5): each from the state the one before left, as BZ2_bzDecompress calls it
              again with more room (bzlib.c:817-823), until one returns True or finishes the
              block (bzlib.c:824)
     2 bytes  u (and 4 bytes u32 for a large block), for nblock
     1 byte   blockSize100k: the least level that holds nblock, plus byte % the levels left
     4 bytes  v[0..3], the bytes the patterns use
     the bytes, by mode's bits 4-6:
              0, 5, 6, 7  runs, the walk's run-length coding: per run 1 byte r, the run is of
                          v[r >> 3 & 1], 1 + r % 4 long (pattern 7: 1 + r % 8, which merges
                          into a run of four and a count; pattern 6: 4), and a run of 4 is
                          followed by its count, 1 byte (pattern 5: % 4). The last run is cut at
                          the block's end, so a block can end in four equal bytes, whose count
                          is read past the end: the one corruption the walk finds
              1           v[0] or v[1], one bit per byte
              2           every byte v[0]
              3           1 byte each
              4           v[0..3], two bits per byte
     links, for mode's bits 2-3 = 3: 2 bytes each (4 for a large block), % nblock
     the state, by mode2's bits 0-1:
              0, 1  1 byte o: origPtr = nblock - 1 if o is odd and the block is not large (with
                    the cycle, the walk then starts at entry 0 and reads the pattern from its
                    start; a large block's would stay below 2^16), else 2 bytes (4 for a large
                    block) % nblock; then 4 bytes, storedBlockCRC. rNToGo and rTPos
                    as BZ_RAND_INIT_MASK and the first step leave them (618 and 1 for a
                    randomised block, 0 and 0 for another)
              2, 3  nblock_used: 1 byte b, nblock + 2 - b % 8 (2), or 2 bytes (4 for a large
                    block) % (nblock + 3) (3); tPos: 2 bytes (4) % nblock; k0: 2 bytes, the
                    first odd: the byte at tt[tPos], which the walk reads next, else the second;
                    state_out_len: 1 byte l: l % 4 = 0, 0; 1, 1 + (l >> 2) % 3; 2, a byte %
                    260; 3, 4 + a byte, or if l's bit 2 is set 4 bytes % 2^31; state_out_ch: 1
                    byte; calculatedBlockCRC and storedBlockCRC: 4 bytes each; rNToGo and rTPos:
                    1 byte m: m % 4 = 0, (m >> 2) % 4; 1, 2 bytes % 1000; 2, 4 bytes % 2^31; 3,
                    (m >> 2) % 16; rTPos 511 if m's bit 6 is set, else 2 bytes % 512
     8 bytes  total_out_lo32 and total_out_hi32
     per call, the room, by mode2's bits 2-4: 0, 1 byte % 8; 1, 1 byte; 2, 2 bytes; 3, 2^32 - 1
              (unlimited); 4, 1 byte % 2; 5..7, 1 byte c and, by c % 4: 0, (c >> 2) % 8; 1, 1
              byte; 2, 2 bytes; 3, unlimited. Then cut (cut_room, above).

   Checks, each printing the case and the values, then `AFE-FUZZ: unRLE_obuf_to_output_FAST:
   ...`, on a disagreement:
     0. Once, in LLVMFuzzerInitialize: rand_nums, the copy of the table BZ_RAND_UPD_MASK reads,
        equals the Oracle's Rand.rNums and the C's BZ2_rNums (randtable.c:26-79): 512 entries,
        every entry.
     1. Per call, output_run false st avail, the copy of the Oracle function, equals the
        Oracle's run false st avail, on everything the result holds: corrupt, avail, the
        number of bytes and every byte, and every field of the state, every entry of tt
        included.
     2. Per call, unRLE_obuf_to_output_FAST(s) on the same state does what OutputRun.v's header
        states, with run for output_run, which check 1 equates: it returns corrupt (True is 1),
        leaves s's fields standing for the result's state (state_out_len, state_out_ch, k0,
        tPos, nblock_used, rNToGo, rTPos and calculatedBlockCRC, and blockRandomised,
        save_nblock, storedBlockCRC and every entry of tt as they were), avail_out = the
        result's avail, and next_out moved on by the number of bytes, which are the ones it
        wrote. When a plain block's call returns True the bytes it wrote are not reported
        (bzlib.c:633-634): the result has none, and next_out and avail_out are as on entry, so
        the same comparisons hold. Not proved yet by either track; checked here by testing,
        with AddressSanitizer and UndefinedBehaviorSanitizer watching the C's reads, writes and
        Int32s, which tests that the preconditions are enough.
   At exit, the harness prints how many calls returned True, finished their block, or stopped
   for want of room, how many were on randomised blocks, and how many inputs had a large
   block. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "difffuzz.h"

/* bzlib.c's static unRLE_obuf_to_output_FAST: the file is included to run it, as mainGtU.c
   includes blocksort.c, with the two tables it reads (crctable.c, randtable.c). The rest of
   libbz2 is not linked here: bzlib.c's two calls into it are the stubs below, which nothing this
   harness calls reaches. */
#include "bzlib.c"
#include "crctable.c"
#include "randtable.c"

void BZ2_compressBlock(EState *s, Bool is_last_block)
{
    (void)s;
    (void)is_last_block;
    unit_fail("unRLE_obuf_to_output_FAST: the harness's stub BZ2_compressBlock was called");
}

Int32 BZ2_decompress(DState *s)
{
    (void)s;
    unit_fail("unRLE_obuf_to_output_FAST: the harness's stub BZ2_decompress was called");
    return BZ_OK;
}

/* Generated from Bzip2.DiffFuzz.unRLE_obuf_to_output_FAST's @[export] declarations; Lean's name
   mangling doubles every `_` of the module name. */
extern lean_object *initialize_bzip2_Bzip2_DiffFuzz_unRLE__obuf__to__output__FAST(uint8_t builtin);
extern lean_object *bzip2_difffuzz_lean_output_run(lean_object *tt, lean_object *fields);
extern lean_object *bzip2_difffuzz_lean_rand_nums(lean_object *unit);

#define LARGE_MIN 65536u
#define LARGE_MAX 262143u           /* 2^18 - 1, not 100000 * 9 (header) */
#define MAX_BYTES 4096u             /* more than any call here writes (header) */
#define UNLIMITED 0xffffffffu
#define RNUMS 512                   /* BZ2_rNums (randtable.c:26) */
#define NFIELDS 12                  /* the state's fields but tt, then avail */
/* A result as words (the Lean side's resultWords): corrupt, avail, the number of bytes, then
   the state's randomised, nblock, tPos, nblock_used, rNToGo, rTPos, k0, state_out_len,
   state_out_ch, calculatedBlockCRC, storedBlockCRC and the size of tt; then tt and the bytes. */
#define HEADER 15
#define MAX_WORDS (HEADER + LARGE_MAX + MAX_BYTES)

enum { W_CORRUPT, W_AVAIL, W_NBYTES, W_RANDOMISED, W_NBLOCK, W_TPOS, W_USED, W_RNTOGO, W_RTPOS,
       W_K0, W_LEN, W_CH, W_CRC, W_STORED, W_TTSIZE };

static const char *const word_names[HEADER] = {
    "corrupt", "avail", "the number of bytes", "randomised", "nblock", "tPos", "nblock_used",
    "rNToGo", "rTPos", "k0", "state_out_len", "state_out_ch", "calculatedBlockCRC",
    "storedBlockCRC", "the size of tt"};

/* The Oracle's State but tt (Output.lean:60-79), as the C's fields. */
typedef struct {
    uint32_t randomised, nblock, tpos, used, rntogo, rtpos, k0, len, ch, crc, stored;
} out_st;

/* What a failure prints: the input's choices and the call's state on entry. */
typedef struct {
    uint8_t mode, mode2;
    uint32_t nblock, bs100k, call, ncalls, avail;
    out_st st;
} out_case;

static uint32_t tt[LARGE_MAX];
static int64_t tt64[LARGE_MAX];
static uint8_t bytes[LARGE_MAX];
static int64_t rocq[MAX_WORDS];
static DState ds;
static bz_stream strm;

static unsigned long count_calls, count_corrupt, count_finished, count_room, count_randomised,
    count_large;

static void print_counts(void)
{
    fprintf(stderr,
            "unRLE_obuf_to_output_FAST: %lu calls: %lu returned True, %lu finished their block, "
            "%lu stopped for want of room; %lu on randomised blocks; %lu inputs with a large "
            "block\n",
            count_calls, count_corrupt, count_finished, count_room, count_randomised,
            count_large);
}

/* 0. rand_nums against Rand.rNums and BZ2_rNums, every entry. */
static void check_rand_nums(void)
{
    lean_object *r = bzip2_difffuzz_lean_rand_nums(lean_box(0));
    int64_t words[RNUMS + 1];
    difffuzz_arg args[] = {DIFFFUZZ_INT(0)};
    size_t n = difffuzz_ocaml("unRLE_obuf_to_output_FAST.rand_nums", 1, args, words, RNUMS + 1);
    if (n != RNUMS || unit_size(r) != 4 * RNUMS) {
        fprintf(stderr, "rand_nums: Rocq %zu entries, Lean %zu bytes\n", n, unit_size(r));
        unit_fail("unRLE_obuf_to_output_FAST: rand_nums and Rand.rNums have different sizes");
    }
    for (size_t i = 0; i < RNUMS; i++) {
        if (words[i] != (int64_t)unit_word(r, i)) {
            fprintf(stderr, "rNums[%zu]: Rocq %lld, Lean %u\n", i, (long long)words[i],
                    unit_word(r, i));
            unit_fail("unRLE_obuf_to_output_FAST: rand_nums and Rand.rNums differ");
        }
        if (words[i] != BZ2_rNums[i]) {
            fprintf(stderr, "rNums[%zu]: Rocq %lld, C %d\n", i, (long long)words[i],
                    BZ2_rNums[i]);
            unit_fail("unRLE_obuf_to_output_FAST: rand_nums and BZ2_rNums differ");
        }
    }
    lean_dec(r);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    difffuzz_init(initialize_bzip2_Bzip2_DiffFuzz_unRLE__obuf__to__output__FAST);
    check_rand_nums();
    atexit(print_counts);
    return 0;
}

/* Whether the input has 4 bytes or more and the top 12 bits of its 32-bit FNV-1a hash are 0:
   one such input in 4096, which libFuzzer cannot steer towards by changing a few bytes. */
static int large_block(const uint8_t *data, size_t size)
{
    if (size < 4)
        return 0;
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < size; i++)
        h = (h ^ data[i]) * 16777619u;
    return h >> 20 == 0;
}

/* A number below n from 2 bytes, or 4 for a large block. */
static uint32_t below(difffuzz_input *in, uint32_t n, int large)
{
    return (large ? difffuzz_u32(in) : difffuzz_u16(in)) % n;
}

/* The block's bytes, in index order, by pattern (header). */
static void fill_bytes(difffuzz_input *in, int pattern, uint32_t nb)
{
    uint8_t v[4];
    for (int j = 0; j < 4; j++)
        v[j] = difffuzz_u8(in);
    uint8_t cur = 0;
    switch (pattern) {
    case 1:
        for (uint32_t i = 0; i < nb; i++) {
            if (i % 8 == 0)
                cur = difffuzz_u8(in);
            bytes[i] = v[(cur >> (i % 8)) & 1];
        }
        break;
    case 2:
        memset(bytes, v[0], nb);
        break;
    case 3:
        for (uint32_t i = 0; i < nb; i++)
            bytes[i] = difffuzz_u8(in);
        break;
    case 4:
        for (uint32_t i = 0; i < nb; i++) {
            if (i % 4 == 0)
                cur = difffuzz_u8(in);
            bytes[i] = v[(cur >> (2 * (i % 4))) & 3];
        }
        break;
    default: { /* 0, 5, 6, 7: runs */
        uint32_t i = 0;
        while (i < nb) {
            uint8_t r = difffuzz_u8(in);
            uint32_t len = pattern == 6 ? 4 : pattern == 7 ? 1 + r % 8 : 1 + r % 4;
            uint8_t c = v[(r >> 3) & 1];
            for (uint32_t j = 0; j < len && i < nb; j++)
                bytes[i++] = c;
            if (len == 4 && i < nb) {
                uint8_t count = difffuzz_u8(in);
                bytes[i++] = pattern == 5 ? count % 4 : count;
            }
        }
        break;
    }
    }
}

/* tt: the bytes, and the links by how (header). */
static void make_links(difffuzz_input *in, int how, uint32_t nb, int large)
{
    switch (how) {
    case 2: { /* decompress.c:566-570: entry cftab[b] + j links to the j-th b */
        uint32_t cftab[257] = {0};
        for (uint32_t i = 0; i < nb; i++)
            cftab[bytes[i] + 1]++;
        for (int b = 1; b <= 256; b++)
            cftab[b] += cftab[b - 1];
        for (uint32_t i = 0; i < nb; i++)
            tt[i] = bytes[i];
        for (uint32_t i = 0; i < nb; i++)
            tt[cftab[bytes[i]]++] |= i << 8;
        break;
    }
    case 3:
        for (uint32_t i = 0; i < nb; i++)
            tt[i] = below(in, nb, large) << 8 | bytes[i];
        break;
    default:
        for (uint32_t i = 0; i < nb; i++)
            tt[i] = (i + 1) % nb << 8 | bytes[i];
        break;
    }
}

/* BZ_RAND_UPD_MASK, then BZ_RAND_MASK (bzlib_private.h:141-149). */
static uint32_t rand_step(out_st *st)
{
    if (st->rntogo == 0) {
        st->rntogo = (uint32_t)BZ2_rNums[st->rtpos];
        st->rtpos++;
        if (st->rtpos == 512)
            st->rtpos = 0;
    }
    st->rntogo--;
    return st->rntogo == 1;
}

/* The state as the decoder leaves it after a block (decompress.c:524-526, 572-580). */
static void fresh_state(difffuzz_input *in, out_st *st, int large)
{
    uint8_t o = difffuzz_u8(in);
    uint32_t nb = st->nblock;
    uint32_t orig = o & 1 && !large ? nb - 1 : below(in, nb, large);
    uint32_t e = tt[tt[orig] >> 8];
    st->tpos = e >> 8;
    st->k0 = e & 0xff;
    st->used = 1;
    st->rntogo = 0;
    st->rtpos = 0;
    if (st->randomised)
        st->k0 ^= rand_step(st);
    st->len = 0;
    st->ch = 0;
    st->crc = 0xffffffffu;
    st->stored = difffuzz_u32(in);
}

/* A state drawn field by field, near the end of the block or anywhere (header). */
static void drawn_state(difffuzz_input *in, out_st *st, int near_end, int large)
{
    uint32_t nb = st->nblock;
    if (near_end) {
        uint32_t back = difffuzz_u8(in) % 8;
        st->used = nb + 2 >= back ? nb + 2 - back : 0;
    } else {
        st->used = below(in, nb + 3, large);
    }
    st->tpos = below(in, nb, large);
    uint8_t ks = difffuzz_u8(in), kv = difffuzz_u8(in);
    st->k0 = ks & 1 ? tt[st->tpos] & 0xff : kv;
    uint8_t l = difffuzz_u8(in);
    switch (l & 3) {
    case 0: st->len = 0; break;
    case 1: st->len = 1 + (l >> 2) % 3; break;
    case 2: st->len = difffuzz_u8(in) % 260; break;
    default:
        st->len = l & 4 ? difffuzz_u32(in) % 0x80000000u : 4u + difffuzz_u8(in);
        break;
    }
    st->ch = difffuzz_u8(in);
    st->crc = difffuzz_u32(in);
    st->stored = difffuzz_u32(in);
    uint8_t m = difffuzz_u8(in);
    switch (m & 3) {
    case 0: st->rntogo = (m >> 2) % 4; break;
    case 1: st->rntogo = difffuzz_u16(in) % 1000; break;
    case 2: st->rntogo = difffuzz_u32(in) % 0x80000000u; break;
    default: st->rntogo = (m >> 2) % 16; break;
    }
    st->rtpos = m & 0x40 ? 511 : difffuzz_u16(in) % 512;
}

/* The room a call gets here, from the drawn avail (header): what it writes is the Rocq side's
   cost, and a large block's call gets past the pending run. */
static uint32_t cut_room(const out_case *c, int large, uint32_t avail)
{
    uint32_t cap = UNLIMITED;
    if (large)
        return (c->st.len <= 259 ? c->st.len : 0) + 1 + avail % 63;
    if (c->nblock > 512)
        cap = 63;
    else if (c->nblock > 64 || c->st.len > 259)
        cap = 255;
    return avail < cap ? avail : cap;
}

static uint32_t draw_avail(difffuzz_input *in, int how)
{
    if (how >= 5) {
        uint8_t c = difffuzz_u8(in);
        switch (c & 3) {
        case 0: return (c >> 2) % 8;
        case 1: return difffuzz_u8(in);
        case 2: return difffuzz_u16(in);
        default: return UNLIMITED;
        }
    }
    switch (how) {
    case 0: return difffuzz_u8(in) % 8;
    case 1: return difffuzz_u8(in);
    case 2: return difffuzz_u16(in);
    case 3: return UNLIMITED;
    default: return difffuzz_u8(in) % 2;
    }
}

static void print_case(const out_case *c)
{
    const out_st *s = &c->st;
    fprintf(stderr,
            "mode 0x%02x, mode2 0x%02x: nblock %u, blockSize100k %u, call %u of %u, avail %u\n"
            "on entry: randomised %u, tPos %u, nblock_used %u, rNToGo %u, rTPos %u, k0 %u, "
            "state_out_len %u, state_out_ch %u, calculatedBlockCRC 0x%08x, storedBlockCRC "
            "0x%08x\ntt[0..]:",
            c->mode, c->mode2, c->nblock, c->bs100k, c->call + 1, c->ncalls, c->avail,
            s->randomised, s->tpos, s->used, s->rntogo, s->rtpos, s->k0, s->len, s->ch, s->crc,
            s->stored);
    for (uint32_t i = 0; i < c->nblock && i < 64; i++)
        fprintf(stderr, " %06x:%02x", tt[i] >> 8, tt[i] & 0xff);
    fprintf(stderr, c->nblock > 64 ? " ...\n" : "\n");
}

/* The name of word k of a result whose tt has ttsize entries. */
static void print_word(size_t k, size_t ttsize)
{
    if (k < HEADER)
        fprintf(stderr, "%s", word_names[k]);
    else if (k < HEADER + ttsize)
        fprintf(stderr, "tt[%zu]", k - HEADER);
    else
        fprintf(stderr, "byte %zu", k - HEADER - ttsize);
}

/* 2. The C function on the state st with avail bytes of room, against the Oracle's result
   (the Lean words r, which check 1 has equated with the copy's). */
static void check_c(const out_case *c, uint32_t *c_tt, int32_t bs100k, uint32_t avail,
                    lean_object *r, uint32_t total_lo, uint32_t total_hi)
{
    const out_st *st = &c->st;
    size_t cap = avail < MAX_BYTES ? avail : MAX_BYTES;
    uint8_t *buf = malloc(cap ? cap : 1);
    ds.strm = &strm;
    ds.blockRandomised = st->randomised ? True : False;
    ds.state_out_len = (Int32)st->len;
    ds.state_out_ch = (UChar)st->ch;
    ds.calculatedBlockCRC = st->crc;
    ds.storedBlockCRC = st->stored;
    ds.nblock_used = (Int32)st->used;
    ds.save_nblock = (Int32)st->nblock;
    ds.k0 = (Int32)st->k0;
    ds.tt = c_tt;
    ds.tPos = st->tpos;
    ds.blockSize100k = bs100k;
    ds.rNToGo = (Int32)st->rntogo;
    ds.rTPos = (Int32)st->rtpos;
    strm.next_out = (char *)buf;
    strm.avail_out = avail;
    strm.total_out_lo32 = total_lo;
    strm.total_out_hi32 = total_hi;

    Bool ret = unRLE_obuf_to_output_FAST(&ds);

    int64_t cw[HEADER];
    cw[W_CORRUPT] = ret;
    cw[W_AVAIL] = strm.avail_out;
    cw[W_NBYTES] = (uint8_t *)strm.next_out - buf;
    cw[W_RANDOMISED] = ds.blockRandomised;
    cw[W_NBLOCK] = ds.save_nblock;
    cw[W_TPOS] = ds.tPos;
    cw[W_USED] = ds.nblock_used;
    cw[W_RNTOGO] = ds.rNToGo;
    cw[W_RTPOS] = ds.rTPos;
    cw[W_K0] = ds.k0;
    cw[W_LEN] = ds.state_out_len;
    cw[W_CH] = ds.state_out_ch;
    cw[W_CRC] = ds.calculatedBlockCRC;
    cw[W_STORED] = ds.storedBlockCRC;
    cw[W_TTSIZE] = ds.tt == c_tt ? (int64_t)st->nblock : -1; /* s->tt itself is kept */
    for (size_t k = 0; k < HEADER; k++)
        if (cw[k] != (int64_t)unit_word(r, k)) {
            print_case(c);
            fprintf(stderr, "%s: C %lld, Lean %u\n", word_names[k], (long long)cw[k],
                    unit_word(r, k));
            unit_fail("unRLE_obuf_to_output_FAST: unRLE_obuf_to_output_FAST and Output.run "
                      "differ");
        }
    for (uint32_t i = 0; i < st->nblock; i++)
        if (c_tt[i] != unit_word(r, HEADER + i)) {
            print_case(c);
            fprintf(stderr, "tt[%u]: C 0x%08x, Lean 0x%08x\n", i, c_tt[i],
                    unit_word(r, HEADER + i));
            unit_fail("unRLE_obuf_to_output_FAST: unRLE_obuf_to_output_FAST and Output.run "
                      "differ");
        }
    for (size_t j = 0; j < (size_t)cw[W_NBYTES]; j++)
        if (buf[j] != unit_word(r, HEADER + st->nblock + j)) {
            print_case(c);
            fprintf(stderr, "byte %zu: C %u, Lean %u\n", j, buf[j],
                    unit_word(r, HEADER + st->nblock + j));
            unit_fail("unRLE_obuf_to_output_FAST: unRLE_obuf_to_output_FAST and Output.run "
                      "differ");
        }
    free(buf);
}

/* One call: 1. the copy against the Oracle, 2. the C against the Oracle; then st becomes the
   state the call leaves. Returns whether the calls go on. */
static int one_call(out_case *c, uint32_t *c_tt, int32_t bs100k, uint32_t avail,
                    uint32_t total_lo, uint32_t total_hi)
{
    out_st *st = &c->st;
    uint32_t nb = st->nblock;
    c->avail = avail;
    uint32_t fields[NFIELDS] = {st->randomised, nb,     st->tpos, st->used, st->rntogo, st->rtpos,
                                st->k0,         st->len, st->ch,  st->crc,  st->stored, avail};

    /* The Lean Oracle: run false st avail. */
    lean_object *r =
        bzip2_difffuzz_lean_output_run(unit_words(tt, nb), unit_words(fields, NFIELDS));
    size_t lean_n = unit_size(r) / 4;
    if (unit_size(r) % 4 != 0 || lean_n < HEADER || lean_n > MAX_WORDS ||
        lean_n != HEADER + (size_t)unit_word(r, W_TTSIZE) + unit_word(r, W_NBYTES) ||
        unit_word(r, W_TTSIZE) != nb) {
        print_case(c);
        fprintf(stderr, "%zu bytes\n", unit_size(r));
        unit_fail("unRLE_obuf_to_output_FAST: the Lean Oracle returned a malformed result");
    }

    /* The Rocq copy: output_run false st avail. */
    int64_t f64[NFIELDS];
    for (size_t k = 0; k < NFIELDS; k++)
        f64[k] = fields[k];
    difffuzz_arg args[] = {DIFFFUZZ_ARRAY(tt64, nb), DIFFFUZZ_ARRAY(f64, NFIELDS)};
    size_t n = difffuzz_ocaml("unRLE_obuf_to_output_FAST.output_run", 2, args, rocq, MAX_WORDS);
    if (n < HEADER || rocq[W_TTSIZE] < 0 || rocq[W_NBYTES] < 0 ||
        n != (size_t)(HEADER + rocq[W_TTSIZE] + rocq[W_NBYTES])) {
        print_case(c);
        fprintf(stderr, "%zu words\n", n);
        unit_fail("unRLE_obuf_to_output_FAST: the Rocq copy returned a malformed result");
    }

    /* 1. output_run against run: the header (so both have the same sizes), then every entry
       of tt and every byte. */
    for (size_t k = 0; k < HEADER; k++)
        if (rocq[k] != (int64_t)unit_word(r, k)) {
            print_case(c);
            fprintf(stderr, "%s: Rocq %lld, Lean %u\n", word_names[k], (long long)rocq[k],
                    unit_word(r, k));
            unit_fail("unRLE_obuf_to_output_FAST: output_run and Output.run differ");
        }
    for (size_t k = HEADER; k < n; k++)
        if (rocq[k] != (int64_t)unit_word(r, k)) {
            print_case(c);
            print_word(k, nb);
            fprintf(stderr, ": Rocq %lld, Lean %u\n", (long long)rocq[k], unit_word(r, k));
            unit_fail("unRLE_obuf_to_output_FAST: output_run and Output.run differ");
        }

    /* 2. The C function against run. */
    check_c(c, c_tt, bs100k, avail, r, total_lo, total_hi);

    int corrupt = unit_word(r, W_CORRUPT) != 0;
    st->tpos = unit_word(r, W_TPOS);
    st->used = unit_word(r, W_USED);
    st->rntogo = unit_word(r, W_RNTOGO);
    st->rtpos = unit_word(r, W_RTPOS);
    st->k0 = unit_word(r, W_K0);
    st->len = unit_word(r, W_LEN);
    st->ch = unit_word(r, W_CH);
    st->crc = unit_word(r, W_CRC);
    lean_dec(r);

    count_calls++;
    count_randomised += st->randomised;
    /* State.finished (Output.lean:89-90), which BZ2_bzDecompress tests (bzlib.c:824) */
    int finished = st->used == nb + 1 && st->len == 0;
    if (corrupt)
        count_corrupt++;
    else if (finished)
        count_finished++;
    else
        count_room++;
    return !corrupt && !finished;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    difffuzz_input in = difffuzz_start(data, size);
    out_case c;
    memset(&c, 0, sizeof c);
    c.mode = difffuzz_u8(&in);
    c.mode2 = difffuzz_u8(&in);
    uint16_t u = difffuzz_u16(&in);
    int large = large_block(data, size);
    uint32_t nb;
    if (large) {
        nb = LARGE_MIN + difffuzz_u32(&in) % (LARGE_MAX - LARGE_MIN + 1);
        count_large++;
    } else {
        static const uint32_t max_nb[4] = {16, 64, 512, 4096};
        nb = 1 + u % max_nb[c.mode & 3];
    }
    uint32_t least = (nb + 99999) / 100000;
    c.bs100k = least + difffuzz_u8(&in) % (10 - least);
    c.nblock = nb;

    fill_bytes(&in, (c.mode >> 4) & 7, nb);
    make_links(&in, (c.mode >> 2) & 3, nb, large);
    for (uint32_t i = 0; i < nb; i++)
        tt64[i] = tt[i];
    uint32_t *c_tt = malloc((size_t)nb * sizeof *c_tt);
    memcpy(c_tt, tt, (size_t)nb * sizeof *c_tt);

    c.st.randomised = c.mode >> 7;
    c.st.nblock = nb;
    if ((c.mode2 & 3) < 2)
        fresh_state(&in, &c.st, large);
    else
        drawn_state(&in, &c.st, (c.mode2 & 3) == 2, large);
    uint32_t total_lo = difffuzz_u32(&in), total_hi = difffuzz_u32(&in);

    c.ncalls = large ? 1 : nb > 512 ? 1 + (c.mode2 >> 5) % 2 : 1 + (c.mode2 >> 5);
    for (c.call = 0; c.call < c.ncalls; c.call++) {
        uint32_t avail = cut_room(&c, large, draw_avail(&in, (c.mode2 >> 2) & 7));
        if (!one_call(&c, c_tt, (int32_t)c.bs100k, avail, total_lo, total_hi))
            break;
        total_lo = strm.total_out_lo32;
        total_hi = strm.total_out_hi32;
    }
    free(c_tt);
    return 0;
}
