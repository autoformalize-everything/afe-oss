/*
 * BZ2_bzBuffToBuffCompress, lifted and native.
 *
 * Input: byte 0: the level, `byte % 12 - 1`, so -1 to 10, of which 1 to 9 are accepted
 * (bzlib.c:1262-1267); byte 1: the work factor (`work_factor` below; 0 to 250 are accepted,
 * bzlib.c:1266); bytes 2-3, little-endian: how many bytes the destination is short of
 * the size that always suffices (manual.xml:2290: 1% more than the data plus 600 bytes), down to
 * an empty destination; the rest: the data.
 */
#include "lifted.h"

#include <bzlib.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

/*
 * The most data; a longer input is ignored. mainSort runs from 10000 bytes on (blocksort.c,
 * BZ2_blockSort), and the lifted code needs about 10 s for that many. README.md, "Fuzzing the
 * lifted code".
 */
#define MAX_SOURCE 12000

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
#ifndef NATIVE_ONLY
    lifted_init();
#endif
    return 0;
}

/* 0 to 250 as they are; the other bytes are values the library rejects. */
static int work_factor(uint8_t byte)
{
    switch (byte) {
    case 252: return -1;
    case 253: return INT_MIN;
    case 254: return INT_MAX;
    default: return byte;
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    if (size < 4 || size - 4 > MAX_SOURCE)
        return 0;
    int level = data[0] % 12 - 1;
    int factor = work_factor(data[1]);
    unsigned source_len = (unsigned)(size - 4);
    unsigned enough = source_len + source_len / 100 + 1 + 600;
    unsigned shortfall = data[2] | (unsigned)data[3] << 8;
    unsigned cap = shortfall < enough ? enough - shortfall : 0;

    /* Its own block, so that ASan sees a read past the data. */
    char *source = malloc(source_len);
    if (source == NULL)
        abort();
    memcpy(source, data + 4, source_len);
    run_result native = {.dest = native_dest(cap), .dest_len = cap};
    native.ret = BZ2_bzBuffToBuffCompress((char *)native.dest, &native.dest_len, source,
                                          source_len, level, 0, factor);
#ifndef NATIVE_ONLY /* coverage.sh: which code of libbz2 these inputs reach */
    run_result lifted = lifted_compress(data + 4, source_len, cap, level, factor);
    compare_runs(&lifted, &native, cap);
    run_free(&lifted);
#endif

    run_free(&native);
    free(source);
    return 0;
}
