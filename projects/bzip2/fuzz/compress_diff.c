/*
 * Differential compression at a level selected by the first fuzz byte.
 * BZ2_bzCompressInit accepts levels 1..9 and treats workFactor 0 as 30
 * (`bzlib.c:159-166`). BZ_RUN followed by BZ_FINISH matches the vendored
 * bzip2 program's write and close sequence (`bzlib.c:984-1003`,
 * `bzlib.c:1048-1065`). Its output is checked with the oracle's one-stream
 * decompressor; the oracle's output is checked with BZ2_bzBuffToBuffDecompress.
 * Both decoded results must equal the input after the level byte. Exact
 * compressed-byte comparison is on by default (AFE_FUZZ_BYTE_EXACT 0 turns it off).
 */
#include "bzip2_oracle.h"

#include <bzlib.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef AFE_FUZZ_BYTE_EXACT
#define AFE_FUZZ_BYTE_EXACT 1
#endif

static void fail(const char *reason)
{
    fprintf(stderr, "AFE-FUZZ: %s\n", reason);
    abort();
}

static const char *status_name(int status)
{
    switch (status) {
    case BZ_OK: return "BZ_OK";
    case BZ_PARAM_ERROR: return "BZ_PARAM_ERROR";
    case BZ_MEM_ERROR: return "BZ_MEM_ERROR";
    case BZ_DATA_ERROR: return "BZ_DATA_ERROR";
    case BZ_DATA_ERROR_MAGIC: return "BZ_DATA_ERROR_MAGIC";
    case BZ_UNEXPECTED_EOF: return "BZ_UNEXPECTED_EOF";
    case BZ_OUTBUFF_FULL: return "BZ_OUTBUFF_FULL";
    case BZ_CONFIG_ERROR: return "BZ_CONFIG_ERROR";
    case BZIP2_ORACLE_UNIMPLEMENTED: return "BZIP2_ORACLE_UNIMPLEMENTED";
    default: return "unexpected status";
    }
}

static void fail_status(const char *reason, int status)
{
    fprintf(stderr, "AFE-FUZZ: %s (%s)\n", reason, status_name(status));
    abort();
}

/* Compress the input as BZ2_bzWrite followed by BZ2_bzWriteClose64 does:
 * feed it under BZ_RUN, then finish with no input (`bzlib.c:984-1003`,
 * `bzlib.c:1048-1065`). The one-shot wrapper starts directly with BZ_FINISH
 * (`bzlib.c:1274-1282`), which changes an exact full-block boundary. */
static unsigned compress_stream(char *dest, unsigned cap, char *source,
                                unsigned source_len, unsigned level)
{
    bz_stream strm = {0};
    int status = BZ2_bzCompressInit(&strm, (int)level, 0, 0);
    if (status != BZ_OK)
        fail_status("libbz2 compression initialization failed", status);

    strm.next_in = source;
    strm.avail_in = source_len;
    strm.next_out = dest;
    strm.avail_out = cap;
    if (source_len != 0) {
        do {
            status = BZ2_bzCompress(&strm, BZ_RUN);
            if (status != BZ_RUN_OK)
                fail_status("libbz2 running compression failed", status);
            if (strm.avail_out == 0)
                fail("libbz2 compression output buffer full");
        } while (strm.avail_in != 0);
    }
    do {
        status = BZ2_bzCompress(&strm, BZ_FINISH);
        if (status != BZ_FINISH_OK && status != BZ_STREAM_END)
            fail_status("libbz2 finishing compression failed", status);
        if (status == BZ_FINISH_OK && strm.avail_out == 0)
            fail("libbz2 compression output buffer full");
    } while (status != BZ_STREAM_END);

    unsigned length = cap - strm.avail_out;
    status = BZ2_bzCompressEnd(&strm);
    if (status != BZ_OK)
        fail_status("libbz2 compression cleanup failed", status);
    return length;
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    int status = bzip2_oracle_init();
    if (status != BZ_OK)
        fail_status("oracle initialization failed", status);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    if (size == 0 || size - 1 >= UINT_MAX)
        return 0;

    unsigned level = 1 + data[0] % 9;
    unsigned source_len = (unsigned)(size - 1);
    /* The C wrapper takes non-NULL mutable pointers (`bzlib.c:1262-1267`). */
    char *source = malloc(source_len == 0 ? 1 : source_len);
    if (source == NULL)
        fail("input allocation failed");
    if (source_len != 0)
        memcpy(source, data + 1, source_len);

    /* Leave room for compression overhead. */
    size_t c_cap = (size_t)source_len + source_len / 100 + 601;
    if (c_cap > UINT_MAX) {
        free(source);
        return 0;
    }
    char *c_compressed = malloc(c_cap);
    char *c_decoded = malloc(source_len == 0 ? 1 : source_len);
    if (c_compressed == NULL || c_decoded == NULL)
        fail("output allocation failed");
    unsigned c_len = compress_stream(c_compressed, (unsigned)c_cap, source, source_len, level);

    bzip2_oracle_result oracle_compressed = {0};
    int status = bzip2_oracle_compress(level, (const uint8_t *)source, source_len,
                                       &oracle_compressed);
    if (status != BZ_OK)
        fail_status("oracle compression failed", status);
    if (oracle_compressed.size > UINT_MAX)
        fail("oracle compressed output exceeds libbz2 limit");

    unsigned decoded_len = source_len == 0 ? 1 : source_len;
    status = BZ2_bzBuffToBuffDecompress(c_decoded, &decoded_len,
                                        (char *)oracle_compressed.data,
                                        (unsigned)oracle_compressed.size, 0, 0);
    if (status != BZ_OK)
        fail_status("libbz2 rejects the oracle's output", status);
    if (decoded_len != source_len ||
        (source_len != 0 && memcmp(c_decoded, source, source_len) != 0))
        fail("roundtrip differs");

    bzip2_oracle_result oracle_decoded = {0};
    status = bzip2_oracle_decompress_stream((const uint8_t *)c_compressed, c_len,
                                            &oracle_decoded);
    if (status != BZ_OK)
        fail_status("oracle rejects libbz2's output", status);
    if (oracle_decoded.size != source_len ||
        (source_len != 0 && memcmp(oracle_decoded.data, source, source_len) != 0))
        fail("roundtrip differs");

#if AFE_FUZZ_BYTE_EXACT
    if (oracle_compressed.size != c_len ||
        memcmp(oracle_compressed.data, c_compressed, c_len) != 0)
        fail("compressed bytes differ");
#endif

    bzip2_oracle_result_free(&oracle_decoded);
    bzip2_oracle_result_free(&oracle_compressed);
    free(c_decoded);
    free(c_compressed);
    free(source);
    return 0;
}
