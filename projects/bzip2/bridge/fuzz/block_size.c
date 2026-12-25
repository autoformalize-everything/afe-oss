/*
 * How large a block the decompressor meets, found by running libbz2 alone. build.sh links this file
 * with a copy of libbz2 of its own that is not instrumented and whose names are hidden, so an
 * input that is left out for its size leaves no trace in the fuzzer's coverage.
 */
#include "bzlib_private.h"

unsigned last_block_size(char *source, unsigned source_len, char *dest, unsigned cap)
{
    bz_stream strm = {0};
    if (BZ2_bzDecompressInit(&strm, 0, 0) != BZ_OK)
        return 0;
    strm.next_in = source;
    strm.avail_in = source_len;
    strm.next_out = dest;
    strm.avail_out = cap;
    BZ2_bzDecompress(&strm);
    unsigned size = (unsigned)((DState *)strm.state)->save_nblock;
    BZ2_bzDecompressEnd(&strm);
    return size;
}
