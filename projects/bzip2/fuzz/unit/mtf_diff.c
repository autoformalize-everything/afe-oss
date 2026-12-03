/* Differential fuzzing of libbz2's symbol map and move-to-front stage, makeMaps_e and
   generateMTFValues (compress.c:106-231), against the oracle's (Bzip2.Oracle.Compress.Mtf,
   makeMaps and generateMtf), called directly, with no stream around them. Both C functions
   are static, so this file includes compress.c (the build's copy, build/upstream/).

   Input, read front to back; missing bytes are 0, so every input is used:
     32 bytes  extra symbol map: bit b % 8 of byte b / 8 marks byte value b in use, whether
               or not the block has it (docs/DEVIATIONS.md, "Not deviations")
     1 byte    flags: bit 0 takes the stride below from the input (otherwise 1), bit 1 reads
               the body as runs, bit 2 takes nblock below from the input (otherwise the
               expanded body's length), bits 3-7 a shift k, taken modulo 20, for that nblock
     3 bytes   stride, little-endian (with bit 0)
     3 bytes   offset, little-endian
     3 bytes   v for nblock = 1 + ((v % 900000) >> k), little-endian (with bit 2): k spreads
               the sizes over every scale, so that most executions stay fast
     the rest  body: its bytes, or with bit 1 runs of 3 bytes each, a byte and a 16-bit
               little-endian count c for c + 1 copies of it; an empty body is one byte 0

   The block is the expanded body repeated, or cut, to nblock bytes, and nblock is at most
   900000 = 100000 * blockSize100k for blockSize100k = 9, the size of arr1 (bzlib.c:176-177).
   So a short input makes a long block, a run of one byte up to the whole block in particular,
   whose RUNA/RUNB digits (compress.c:170-188, compress.c:212-226) are the point. nblock is at
   least 1: BZ2_compressBlock calls generateMTFValues only on a block that is not empty
   (compress.c:630-651).

   s->ptr: any permutation of 0..nblock-1 will do (generateMTFValues uses ptr[i] only to
   pick the byte before position ptr[i], compress.c:166-167, and needs no sorted order), so
   it is ptr[i] = (offset + stride * i) % nblock, with offset reduced modulo nblock and
   stride = 1 + (stride % nblock), raised to the next number coprime to nblock (nblock
   itself becoming 1). The all-zero header gives ptr[i] = i, so ptr[0] = 0 and the C wraps
   j = -1 to nblock - 1 (compress.c:166).

   s->inUse: the block's bytes, as add_pair_to_block marks them (bzlib.c:223, bzlib.c:238),
   and those of the extra map.

   The EState is set up as BZ2_bzCompressInit does it (bzlib.c:198-201): s->block is arr2,
   and s->mtfv and s->ptr are both arr1, so generateMTFValues writes the symbols over the
   sort map it is still reading (compress.c:129-148 says why that is safe). arr1 holds
   exactly nblock words and arr2 exactly nblock bytes, which is all the function reads or
   writes (at most nblock + 1 16-bit symbols), so ASan reports any access past them.

   The oracle gets the last column the C reads, block[ptr[i] - 1] wrapping (compress.c:166-167),
   and the same symbol map. Checks, each printing `AFE-FUZZ: mtf: ...` on a disagreement:
     1. makeMaps_e (compress.c:106-115, run by generateMTFValues at compress.c:154) and
        makeMaps give the same nInUse and the same unseqToSeq for every byte in use (the C
        sets no others).
     2. generateMTFValues (compress.c:120-231) and generateMtf give the same nInUse, the same
        symbols mtfv[0..nMTF-1], EOB included, the same nMTF, and the same mtfFreq over the
        whole alphabet, nInUse + 2 entries (compress.c:157). */

#include <stdint.h>
#include <stdio.h>

#include "compress.c"
#include "unit.h"

/* Generated from Bzip2.Ffi.Unit.Mtf's @[export] declarations. */
extern lean_object *initialize_bzip2_Bzip2_Ffi_Unit_Mtf(uint8_t builtin);
extern lean_object *bzip2_unit_lean_make_maps(lean_object *in_use);
extern lean_object *bzip2_unit_lean_generate_mtf(lean_object *bwt, lean_object *in_use);

#define MAX_NBLOCK 900000

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_bzip2_Bzip2_Ffi_Unit_Mtf);
    return 0;
}

static uint32_t unit_u24(unit_input *in)
{
    uint32_t lo = unit_u16(in);
    return lo | (uint32_t)unit_u8(in) << 16;
}

static uint32_t gcd(uint32_t a, uint32_t b)
{
    while (b != 0) {
        uint32_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* Expands the body (the input from in->pos on) into body[0..), at most MAX_NBLOCK bytes, and
   returns its length, at least 1. */
static size_t expand_body(unit_input *in, int runs, UChar *body)
{
    size_t n = 0;
    if (!runs) {
        while (in->pos < in->size && n < MAX_NBLOCK)
            body[n++] = unit_u8(in);
    } else {
        while (in->pos < in->size && n < MAX_NBLOCK) {
            UChar b = unit_u8(in);
            uint32_t count = (uint32_t)unit_u16(in) + 1;
            while (count-- > 0 && n < MAX_NBLOCK)
                body[n++] = b;
        }
    }
    if (n == 0)
        body[n++] = 0;
    return n;
}

static void check_maps(const EState *s)
{
    lean_object *r = bzip2_unit_lean_make_maps(unit_bytes(s->inUse, 256));
    if (unit_size(r) != 4 * (1 + 256))
        unit_fail("mtf: make_maps: the oracle returned a map of a wrong size");
    if ((uint32_t)s->nInUse != unit_word(r, 0)) {
        fprintf(stderr, "nInUse: libbz2 %d, oracle %u\n", s->nInUse, unit_word(r, 0));
        unit_fail("mtf: make_maps: nInUse differs");
    }
    for (int b = 0; b < 256; b++) {
        if (!s->inUse[b])
            continue;
        if (s->unseqToSeq[b] != unit_word(r, (size_t)(1 + b))) {
            fprintf(stderr, "unseqToSeq[%d]: libbz2 %d, oracle %u\n", b, s->unseqToSeq[b],
                    unit_word(r, (size_t)(1 + b)));
            unit_fail("mtf: make_maps: unseqToSeq differs");
        }
    }
    lean_dec(r);
}

static void check_mtf(const EState *s, const UChar *bwt, Int32 nblock)
{
    lean_object *r = bzip2_unit_lean_generate_mtf(unit_bytes(bwt, (size_t)nblock),
                                                  unit_bytes(s->inUse, 256));
    size_t size = unit_size(r);
    if (size < 8)
        unit_fail("mtf: generate_mtf: the oracle returned a result of a wrong size");
    uint32_t n_in_use = unit_word(r, 0), n_mtf = unit_word(r, 1);
    if (n_mtf > (uint32_t)nblock + 1 || n_in_use > 256
        || size != 4 * (2 + (size_t)n_mtf + (size_t)n_in_use + 2))
        unit_fail("mtf: generate_mtf: the oracle returned a result of a wrong size");
    if ((uint32_t)s->nInUse != n_in_use) {
        fprintf(stderr, "nInUse: libbz2 %d, oracle %u\n", s->nInUse, n_in_use);
        unit_fail("mtf: generate_mtf: nInUse differs");
    }
    uint32_t common = (uint32_t)s->nMTF < n_mtf ? (uint32_t)s->nMTF : n_mtf;
    for (uint32_t i = 0; i < common; i++) {
        uint32_t want = unit_word(r, 2 + (size_t)i);
        if (s->mtfv[i] != want) {
            fprintf(stderr, "mtfv[%u] (nblock %d, nInUse %d): libbz2 %u, oracle %u\n", i,
                    nblock, s->nInUse, s->mtfv[i], want);
            unit_fail("mtf: generate_mtf: symbols differ");
        }
    }
    if ((uint32_t)s->nMTF != n_mtf) {
        fprintf(stderr, "nMTF (nblock %d, nInUse %d): libbz2 %d, oracle %u\n", nblock,
                s->nInUse, s->nMTF, n_mtf);
        unit_fail("mtf: generate_mtf: nMTF differs");
    }
    for (Int32 i = 0; i < s->nInUse + 2; i++) {
        uint32_t want = unit_word(r, 2 + (size_t)n_mtf + (size_t)i);
        if ((uint32_t)s->mtfFreq[i] != want) {
            fprintf(stderr, "mtfFreq[%d] (nblock %d, nInUse %d): libbz2 %d, oracle %u\n", i,
                    nblock, s->nInUse, s->mtfFreq[i], want);
            unit_fail("mtf: generate_mtf: mtfFreq differs");
        }
    }
    lean_dec(r);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    static UChar body[MAX_NBLOCK];
    unit_input in = {data, size, 0};
    Bool extra[256];
    for (int b = 0; b < 256; b += 8) {
        uint8_t bits = unit_u8(&in);
        for (int k = 0; k < 8; k++)
            extra[b + k] = (bits >> k) & 1;
    }
    uint8_t flags = unit_u8(&in);
    uint32_t stride_in = unit_u24(&in), offset_in = unit_u24(&in), nblock_in = unit_u24(&in);
    size_t body_len = expand_body(&in, flags & 2, body);
    Int32 nblock = (flags & 4) ? (Int32)(1 + ((nblock_in % MAX_NBLOCK) >> ((flags >> 3) % 20)))
                               : (Int32)body_len;

    EState *s = calloc(1, sizeof(EState));
    UInt32 *arr1 = malloc((size_t)nblock * sizeof(UInt32));
    UChar *arr2 = malloc((size_t)nblock);
    UChar *bwt = malloc((size_t)nblock);
    if (s == NULL || arr1 == NULL || arr2 == NULL || bwt == NULL)
        unit_fail("mtf: out of memory");
    s->arr1 = arr1;
    s->arr2 = (UInt32 *)arr2;
    s->block = arr2;
    s->mtfv = (UInt16 *)arr1;
    s->ptr = arr1;
    s->nblock = nblock;

    for (Int32 i = 0; i < nblock; i++)
        s->block[i] = body[(size_t)i % body_len];
    for (int b = 0; b < 256; b++)
        s->inUse[b] = extra[b];
    for (Int32 i = 0; i < nblock; i++)
        s->inUse[s->block[i]] = True;

    uint64_t n = (uint64_t)nblock;
    uint64_t stride = (flags & 1) ? 1 + stride_in % n : 1;
    while (gcd((uint32_t)(stride % n), (uint32_t)n) != 1)
        stride = stride % n + 1;
    uint64_t offset = offset_in % n;
    for (Int32 i = 0; i < nblock; i++) {
        s->ptr[i] = (UInt32)((offset + stride * (uint64_t)i) % n);
        Int32 j = (Int32)s->ptr[i] - 1; /* compress.c:166 */
        if (j < 0)
            j += nblock;
        bwt[i] = s->block[j];
    }

    generateMTFValues(s);
    check_maps(s);
    check_mtf(s, bwt, nblock);

    free(bwt);
    free(arr2);
    free(arr1);
    free(s);
    return 0;
}
