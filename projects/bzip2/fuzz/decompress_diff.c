/*
 * Differential decompression: libbz2 against the Lean oracle, one stream.
 *
 * The C side is BZ2_bzBuffToBuffDecompress (bzlib.c:1302-1351), small = 0, into a 16 MiB
 * buffer. It decodes the first stream of the input and ignores what follows
 * (bzlib.c:1330-1337). The oracle side is Bzip2.Oracle.decompressStream through the FFI
 * (ffi/bzip2_oracle.h). The harness aborts unless both give the same verdict:
 *
 *   ok     BZ_OK                (BZ_STREAM_END from BZ2_bzDecompress, bzlib.c:1332-1337)
 *   magic  BZ_DATA_ERROR_MAGIC  (a bad stream header, decompress.c:197-208)
 *   data   BZ_DATA_ERROR        (anything else corrupt, block and combined CRCs included)
 *   eof    BZ_UNEXPECTED_EOF    (BZ_OK with output space left, bzlib.c:1339-1342)
 *
 * and, on ok, the same bytes and the same number of input bytes consumed.
 *
 * BZ_OUTBUFF_FULL (bzlib.c:1343-1345), the 16 MiB filled, is skipped: the oracle has no
 * output limit, so there is nothing to compare. Any other C status, or an oracle status
 * outside the four verdicts (BZ_PARAM_ERROR, BZIP2_ORACLE_UNIMPLEMENTED), aborts.
 *
 * BZ2_bzBuffToBuffDecompress does not report how much input it read, so for an ok input the
 * harness repeats its calls (bzlib.c:1319-1330) on a bz_stream of its own and takes the
 * input size less the avail_in that BZ2_bzDecompress leaves; it checks that this second run
 * also ends the stream with the same output length.
 */
#ifndef FIX_CRCS_TEST
#include "bzip2_oracle.h"
#endif

#include <bzlib.h>
#include <bzlib_private.h> /* DState: libbz2's progress, read by fix_crcs */
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define OUTPUT_CAP (16u << 20)

static char *output;

#ifndef FIX_CRCS_TEST
int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    output = malloc(OUTPUT_CAP);
    if (output == NULL || bzip2_oracle_init() != BZ_OK) {
        fprintf(stderr, "decompress_diff: initialisation failed\n");
        abort();
    }
    return 0;
}

static const char *verdict(int status)
{
    switch (status) {
    case BZ_OK: return "ok";
    case BZ_DATA_ERROR_MAGIC: return "magic";
    case BZ_DATA_ERROR: return "data";
    case BZ_UNEXPECTED_EOF: return "eof";
    default: return NULL;
    }
}

static void fail(const char *what)
{
    fprintf(stderr, "AFE-FUZZ: %s\n", what);
    abort();
}

static const char *status_name(int status)
{
    switch (status) {
    case BZ_OK: return "BZ_OK";
    case BZ_RUN_OK: return "BZ_RUN_OK";
    case BZ_FLUSH_OK: return "BZ_FLUSH_OK";
    case BZ_FINISH_OK: return "BZ_FINISH_OK";
    case BZ_STREAM_END: return "BZ_STREAM_END";
    case BZ_SEQUENCE_ERROR: return "BZ_SEQUENCE_ERROR";
    case BZ_PARAM_ERROR: return "BZ_PARAM_ERROR";
    case BZ_MEM_ERROR: return "BZ_MEM_ERROR";
    case BZ_DATA_ERROR: return "BZ_DATA_ERROR";
    case BZ_DATA_ERROR_MAGIC: return "BZ_DATA_ERROR_MAGIC";
    case BZ_IO_ERROR: return "BZ_IO_ERROR";
    case BZ_UNEXPECTED_EOF: return "BZ_UNEXPECTED_EOF";
    case BZ_OUTBUFF_FULL: return "BZ_OUTBUFF_FULL";
    case BZ_CONFIG_ERROR: return "BZ_CONFIG_ERROR";
    case BZIP2_ORACLE_UNIMPLEMENTED: return "BZIP2_ORACLE_UNIMPLEMENTED";
    default: return "unknown";
    }
}

static void unexpected_status(int status)
{
    fprintf(stderr, "AFE-FUZZ: unexpected status %s\n", status_name(status));
    abort();
}

/* The input bytes the stream took, by the calls BZ2_bzBuffToBuffDecompress makes. */
static unsigned c_consumed(char *source, unsigned size, unsigned expected_len)
{
    bz_stream strm;
    memset(&strm, 0, sizeof(strm));
    int init = BZ2_bzDecompressInit(&strm, 0, 0);
    if (init != BZ_OK)
        unexpected_status(init);
    strm.next_in = source;
    strm.avail_in = size;
    strm.next_out = output;
    strm.avail_out = OUTPUT_CAP;
    int ret = BZ2_bzDecompress(&strm);
    unsigned avail_in = strm.avail_in;
    unsigned written = OUTPUT_CAP - strm.avail_out;
    BZ2_bzDecompressEnd(&strm);
    if (ret != BZ_STREAM_END)
        unexpected_status(ret);
    if (written != expected_len)
        fail("output length differs");
    return size - avail_in;
}
#endif /* FIX_CRCS_TEST */

/*
 * The mutator. A mutation inside a block almost always breaks its CRC, and both sides then
 * say "data", so the bytes of a changed block are seldom compared. After libFuzzer's own
 * mutation, half the time, the mutator therefore rewrites every CRC of the stream: fix_crcs.
 *
 * Each block's stored CRC (the 32 bits after its 48-bit block magic, read at
 * decompress.c:241-249) becomes the CRC libbz2 computes over the bytes the block decompresses
 * to, and checks at the block's end (BZ_FINALISE_CRC then the comparison, bzlib.c:825-831).
 * The 32 bits after the end-of-stream magic (decompress.c:601-609) become the combined CRC,
 * which libbz2 builds from the block CRCs by rotating left by one and xoring
 * (bzlib.c:832-835; the compressor's side is compress.c:606-608) and compares at
 * bzlib.c:847-848. Both values are libbz2's own: fix_crcs lets BZ2_bzDecompress decode the
 * stream, and reads calculatedBlockCRC and calculatedCombinedCRC from its state (DState,
 * bzlib_private.h:347-437) instead of computing a CRC of its own.
 *
 * How the blocks are found: by libbz2's progress, not by scanning for the block magic. Blocks
 * start at any bit offset and a block's data can hold the 48 bits of the magic, so a bit scan
 * could take a position inside a block for a block start. libbz2 cannot be fooled that way: it
 * reads one block after another, the next one starting exactly where the Huffman data of the
 * last one ended (decompress.c:222-235). The mutator never goes on until a block is complete:
 *
 *  1. The first block's magic is at bit 32 (after "BZh" and the level digit, decompress.c:197-
 *     208). Its CRC field is at bit 80. Before decoding, fix_crcs overwrites that field with a
 *     placeholder, which is almost surely not the block's CRC.
 *  2. BZ2_bzDecompress decodes the stream into one buffer and returns at the first CRC error.
 *     That is the case when it returns BZ_DATA_ERROR in state BZ_X_OUTPUT with the block fully
 *     written (nblock_used == save_nblock + 1 and state_out_len == 0, bzlib.c:824-831); any
 *     other BZ_DATA_ERROR is not one (a bad magic, a bad table, an inconsistent run).
 *  3. The block CRC (calculatedBlockCRC, already finalised) is written to its field. The state
 *     is still BZ_X_OUTPUT with the block output, so fix_crcs sets storedBlockCRC to that CRC
 *     and calculatedBlockCRC to its complement (the check complements it again,
 *     bzlib.c:825), and calls BZ2_bzDecompress again: it accepts the block and goes on, the
 *     output continuing in the same buffer.
 *  4. libbz2 has consumed the input up to the end of the block and nothing more than the
 *     bits it holds in bsLive (fewer than 8, decompress.c:43-65), so the end of the block, bit
 *     (size - avail_in) * 8 - bsLive, is where the next magic starts. If the 48 bits there are
 *     the block magic, the next block's CRC field is 48 bits on, not read yet: it gets the
 *     placeholder (step 1) and decoding goes on. If they are the end-of-stream magic, the
 *     combined CRC field follows it; when BZ2_bzDecompress ends the stream with
 *     BZ_DATA_ERROR in state BZ_X_IDLE (decompress.c:611, bzlib.c:847-848), the field is the
 *     32 bits before the position then reached, and gets calculatedCombinedCRC.
 *
 * So only the fields right after a block magic that libbz2 has just reached, and the 32 bits
 * ending the stream, change, and every other bit stays. When the decoder stops for another
 * reason (a broken block, a missing magic, the end of the input, the 16 MiB output buffer
 * full) the field of the block it stopped in gets its old bits back, and the rest of the
 * stream is left alone. A block whose CRC is exactly the placeholder passes unnoticed; the
 * next error then is for a later block number (currBlockNo), the mutator stops there and
 * leaves what it has: that block's field already holds its right CRC.
 *
 * Work is bounded: the input is decoded once, into the 16 MiB buffer that the harness fills
 * for the comparison, and decoding stops when that is full; a stream whose output is longer
 * is skipped as BZ_OUTBUFF_FULL anyway.
 */
#ifndef FIX_CRCS_TEST
size_t LLVMFuzzerMutate(uint8_t *data, size_t size, size_t max_size);
#endif

#define BLOCK_MAGIC 0x314159265359ull
#define END_MAGIC 0x177245385090ull
#define PLACEHOLDER 0u

static int get_bit(const uint8_t *data, size_t bit)
{
    return (data[bit / 8] >> (7 - bit % 8)) & 1;
}

static uint64_t get_bits(const uint8_t *data, size_t bit, int count)
{
    uint64_t value = 0;
    for (int k = 0; k < count; k++)
        value = (value << 1) | (uint64_t)get_bit(data, bit + (size_t)k);
    return value;
}

static void put_bits32(uint8_t *data, size_t bit, uint32_t value)
{
    for (int k = 0; k < 32; k++, bit++) {
        uint8_t mask = (uint8_t)(0x80 >> (bit % 8));
        if ((value >> (31 - k)) & 1)
            data[bit / 8] |= mask;
        else
            data[bit / 8] &= (uint8_t)~mask;
    }
}

/* BZ2_bzDecompress returned `status` with the block just output, its CRC not matching
 * (bzlib.c:824-831). */
static int block_crc_error(const DState *s, int status)
{
    return status == BZ_DATA_ERROR && s->state == BZ_X_OUTPUT &&
           s->nblock_used == s->save_nblock + 1 && s->state_out_len == 0 &&
           s->calculatedBlockCRC != s->storedBlockCRC;
}

/* BZ2_bzDecompress returned `status` after the stream's last field, the combined CRC, not
 * matching (decompress.c:611 sets BZ_X_IDLE, bzlib.c:847-848 returns BZ_DATA_ERROR). */
static int combined_crc_error(const DState *s, int status)
{
    return status == BZ_DATA_ERROR && s->state == BZ_X_IDLE;
}

/* The bit of the input where libbz2 reads next: the bytes it took, less the bits it holds. */
static size_t bit_position(const bz_stream *strm, const DState *s, size_t size)
{
    return (size - strm->avail_in) * 8 - (size_t)s->bsLive;
}

/* The CRC field of the block whose decoding is under way, and its bits before the placeholder. */
typedef struct {
    int pending;
    size_t bit;
    uint32_t old;
} crc_field;

/* libbz2 is about to read a magic at `bit`: if it is a block's, put the placeholder in the
 * 32 bits after it, which libbz2 has not read yet (it holds under 8 bits past `bit`). */
static void arm(uint8_t *data, size_t size, size_t bit, crc_field *field)
{
    field->pending = 0;
    if (bit + 80 > size * 8 || get_bits(data, bit, 48) != BLOCK_MAGIC)
        return;
    field->pending = 1;
    field->bit = bit + 48;
    field->old = (uint32_t)get_bits(data, field->bit, 32);
    put_bits32(data, field->bit, PLACEHOLDER);
}

static void fix_crcs(uint8_t *data, size_t size)
{
    if (size < 4 + 6 + 4 || size > UINT_MAX || memcmp(data, "BZh", 3) != 0 ||
        data[3] < '1' || data[3] > '9')
        return;
    bz_stream strm;
    memset(&strm, 0, sizeof(strm));
    if (BZ2_bzDecompressInit(&strm, 0, 0) != BZ_OK)
        return;
    DState *s = strm.state;
    strm.next_in = (char *)data;
    strm.avail_in = (unsigned)size;
    strm.next_out = output;
    strm.avail_out = OUTPUT_CAP;

    crc_field field;
    int block = 1; /* the number (currBlockNo) of the block whose field is armed */
    arm(data, size, 32, &field);
    for (;;) {
        int status = BZ2_bzDecompress(&strm);
        if (block_crc_error(s, status) && field.pending && s->currBlockNo == block) {
            uint32_t crc = s->calculatedBlockCRC;
            put_bits32(data, field.bit, crc);
            field.pending = 0;
            s->storedBlockCRC = crc;
            s->calculatedBlockCRC = ~crc;
            block++;
            arm(data, size, bit_position(&strm, s, size), &field);
            continue;
        }
        if (combined_crc_error(s, status))
            put_bits32(data, bit_position(&strm, s, size) - 32, s->calculatedCombinedCRC);
        break;
    }
    /* Stopped inside the armed block: its field is as it was. A currBlockNo beyond `block`
     * means the placeholder was the right CRC. */
    if (field.pending && s->currBlockNo <= block)
        put_bits32(data, field.bit, field.old);
    BZ2_bzDecompressEnd(&strm);
}

#ifndef FIX_CRCS_TEST
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    size = LLVMFuzzerMutate(data, size, max_size);
    if (seed % 2 == 0)
        fix_crcs(data, size);
    return size;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    if (size > UINT_MAX)
        return 0;
    /* BZ2_bzBuffToBuffDecompress takes a mutable, non-NULL source (bzlib.c:1313-1317). */
    char *source = malloc(size == 0 ? 1 : size);
    if (source == NULL)
        abort();
    if (size != 0)
        memcpy(source, data, size);

    unsigned c_len = OUTPUT_CAP;
    int c_status = BZ2_bzBuffToBuffDecompress(output, &c_len, source, (unsigned)size, 0, 0);
    if (c_status == BZ_OUTBUFF_FULL) {
        free(source);
        return -1; /* skipped: libFuzzer does not add it to the corpus */
    }
    if (verdict(c_status) == NULL)
        unexpected_status(c_status);

    bzip2_oracle_result result = {0};
    int oracle_status = bzip2_oracle_decompress_stream(data, size, &result);
    if (verdict(oracle_status) == NULL)
        unexpected_status(oracle_status);
    if (oracle_status != c_status) {
        fprintf(stderr, "AFE-FUZZ: verdict libbz2=%s oracle=%s\n",
                verdict(c_status), verdict(oracle_status));
        abort();
    }

    if (c_status == BZ_OK) {
        if (result.size != c_len)
            fail("output length differs");
        if (c_len != 0 && memcmp(output, result.data, c_len) != 0)
            fail("output differs");
        unsigned consumed = c_consumed(source, (unsigned)size, c_len);
        if (result.consumed != consumed)
            fail("consumed differs");
    }
    bzip2_oracle_result_free(&result);
    free(source);
    return 0;
}
#else /* FIX_CRCS_TEST */
/*
 * Test entry point of fuzz/test_fix_crcs.sh, built with -DFIX_CRCS_TEST and run without
 * libFuzzer or the oracle:
 *
 *   fix IN OUT      writes IN with fix_crcs applied to OUT
 *   status IN       decodes IN as the harness does (BZ2_bzDecompress into the 16 MiB buffer)
 *                   and prints ok, crc (a block or the combined CRC did not match), or
 *                   other STATUS
 */
static unsigned char *read_file(const char *path, size_t *size)
{
    FILE *file = fopen(path, "rb");
    if (file == NULL)
        return NULL;
    size_t capacity = 1 << 20, used = 0;
    unsigned char *bytes = malloc(capacity);
    size_t got;
    while (bytes != NULL && (got = fread(bytes + used, 1, capacity - used, file)) > 0) {
        used += got;
        if (used == capacity)
            bytes = realloc(bytes, capacity *= 2);
    }
    fclose(file);
    *size = used;
    return bytes;
}

int main(int argc, char **argv)
{
    size_t size;
    unsigned char *bytes;
    output = malloc(OUTPUT_CAP);
    if (argc < 3 || output == NULL || (bytes = read_file(argv[2], &size)) == NULL ||
        size > UINT_MAX) {
        fprintf(stderr, "usage: decompress_diff-test fix IN OUT | status IN\n");
        return 2;
    }
    int result = 2;
    if (strcmp(argv[1], "fix") == 0 && argc == 4) {
        fix_crcs(bytes, size);
        FILE *file = fopen(argv[3], "wb");
        if (file != NULL && fwrite(bytes, 1, size, file) == size && fclose(file) == 0)
            result = 0;
    }
    if (strcmp(argv[1], "status") == 0 && argc == 3) {
        bz_stream strm;
        memset(&strm, 0, sizeof(strm));
        if (BZ2_bzDecompressInit(&strm, 0, 0) != BZ_OK)
            abort();
        strm.next_in = (char *)bytes;
        strm.avail_in = (unsigned)size;
        strm.next_out = output;
        strm.avail_out = OUTPUT_CAP;
        int status = BZ2_bzDecompress(&strm);
        const DState *s = strm.state;
        if (status == BZ_STREAM_END)
            printf("ok\n");
        else if (block_crc_error(s, status) || combined_crc_error(s, status))
            printf("crc\n");
        else
            printf("other %d\n", status);
        BZ2_bzDecompressEnd(&strm);
        result = 0;
    }
    free(bytes);
    free(output);
    if (result == 2)
        fprintf(stderr, "usage: decompress_diff-test fix IN OUT | status IN\n");
    return result;
}
#endif /* FIX_CRCS_TEST */
