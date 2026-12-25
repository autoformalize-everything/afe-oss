/*
 * BZ2_bzBuffToBuffDecompress, lifted and native, on arbitrary bytes.
 *
 * Input: byte 0, bit 0: `small`; bytes 1-3, little-endian: the size of the destination, modulo
 * MAX_DEST + 1; the rest: the compressed stream.
 */
#include "lifted.h"

#include <bzlib.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * The largest input: the lifted code needs seconds for each of these. A longer stream is ignored.
 * So is one with a block of more than MAX_BLOCK bytes: 40 bytes of input can hold a block of
 * 900000, which is a minute's work. 100000 is all of a level 1 block (`nblockMAX`, decompress.c),
 * so the check for a block that is too long is reached. README.md, "Fuzzing the lifted code".
 */
#define MAX_SOURCE 8192
#define MAX_DEST 20000
#define MAX_BLOCK 100000

/*
 * block_size.c: the size in memory of the block libbz2 was at when it stopped, with `cap` bytes of
 * room for the output. The blocks before it are in the output, so they are not large.
 */
unsigned last_block_size(char *source, unsigned source_len, char *dest, unsigned cap);

/* How many inputs were compared, and how many left out for a large block; printed at the end. */
static unsigned long compared, left_out;

static void print_counts(void)
{
    fprintf(stderr, "decompress_lifted: %lu streams compared, %lu left out for a large block\n",
            compared, left_out);
}

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
#ifndef NATIVE_ONLY
    lifted_init();
    atexit(print_counts);
#endif
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    if (size < 4 || size - 4 > MAX_SOURCE)
        return 0;
    int small = data[0] & 1;
    unsigned cap = (data[1] | (unsigned)data[2] << 8 | (unsigned)data[3] << 16) % (MAX_DEST + 1);
    unsigned source_len = (unsigned)(size - 4);

    /* Its own block, so that ASan sees a read past the stream. */
    char *source = malloc(source_len);
    if (source == NULL)
        abort();
    memcpy(source, data + 4, source_len);
    char scratch[MAX_DEST];
    if (last_block_size(source, source_len, scratch, cap) > MAX_BLOCK) {
        free(source);
        left_out++;
        return 0;
    }

    run_result native = {.dest = native_dest(cap), .dest_len = cap};
    native.ret = BZ2_bzBuffToBuffDecompress((char *)native.dest, &native.dest_len, source,
                                            source_len, small, 0);
#ifndef NATIVE_ONLY /* coverage.sh: which code of libbz2 these inputs reach */
    run_result lifted = lifted_decompress(data + 4, source_len, cap, small);
    compare_runs(&lifted, &native, cap);
    compared++;
    run_free(&lifted);
#endif

    run_free(&native);
    free(source);
    return 0;
}
