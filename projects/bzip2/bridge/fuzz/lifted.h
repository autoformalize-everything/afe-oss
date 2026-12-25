/*
 * What the two harnesses share: the lifted library as C functions (ffi/Bzip2/BridgeFfi.lean),
 * and the comparison of a lifted run with a native one.
 */
#ifndef BRIDGE_FUZZ_LIFTED_H
#define BRIDGE_FUZZ_LIFTED_H

#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/*
 * The model's stack, in bytes (`Env.stack`): exactly the bounds that bridge/README.md ("The
 * stack") computes for the two functions, on every input. A Stop.stack says that table is wrong.
 */
#define LIFTED_DECOMPRESS_STACK 112
#define LIFTED_COMPRESS_STACK 5408

/* The byte the native destination is filled with before the call. */
#define NATIVE_FILL 0xAA

/* What a call of BZ2_bzBuffToBuff* left, on either side. `dest` has `cap` bytes. */
typedef struct {
    int ret;
    unsigned dest_len;
    uint8_t *dest;
    /* Lifted only: 1 for each byte of `dest` that was written. NULL for a native run. */
    uint8_t *defined;
} run_result;

/* Start the Lean runtime. Call once, from LLVMFuzzerInitialize. */
void lifted_init(void);

/*
 * The lifted functions, with verbosity 0. A run that stops (Stop.ub, Stop.fuel, Stop.stack,
 * Stop.exit) is a failure: these print the stop's message and abort.
 */
run_result lifted_decompress(const uint8_t *source, unsigned source_len, unsigned cap, int small);
run_result lifted_compress(const uint8_t *source, unsigned source_len, unsigned cap, int level,
                           int work_factor);

/*
 * Abort unless the runs agree on the return value, on *destLen and on all `cap` bytes of the
 * destination: a byte the lifted run wrote has its value in the native one, and a byte it did
 * not write still has NATIVE_FILL there. So the bytes written before an error are compared too.
 */
void compare_runs(const run_result *lifted, const run_result *native, unsigned cap);

/* A native destination: `cap` bytes of NATIVE_FILL, with ASan's redzone right after them. */
static inline uint8_t *native_dest(unsigned cap)
{
    uint8_t *dest = malloc(cap); /* ASan's malloc(0) is not NULL */
    if (dest == NULL)
        abort();
    memset(dest, NATIVE_FILL, cap);
    return dest;
}

static inline void run_free(run_result *result)
{
    free(result->dest);
    free(result->defined);
}

#endif
