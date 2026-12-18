/* read_diff: libpng's progressive reader against the oracle, on whole datastreams. The input is
   the datastream, whole; the two sides must give the same canonical bytes (docs/PLAN.md, "How the
   decoder and the oracle meet"; the format is in fuzz/ffi/libpng_app.h: `00` for an error, else
   `01`, the header fields, the palette, the tRNS data and every sample, two bytes each).

   Input layout: the bytes of the input are the datastream, from its first byte, whatever they
   are (a file of corpus/seed, or a mutation of one: LLVMFuzzerCustomMutator is png_custom_mutate,
   fuzz/ffi/png_mutator.h, which keeps most mutated inputs' CRCs and zlib streams valid). Every
   input fits the layout, an empty one too; it is skipped only for the reason below. The inputs
   are at most 64 kB (plan/fuzz.toml runs the campaigns with -max_len=4096 and 65536).

   What each side is given: the same `size` bytes.
   - libpng gets them through libpng_app_decode (fuzz/ffi/libpng_app.c): a read struct in the
     default configuration with no transform, the whole input in one png_process_data call
     (pngpread.c:49-62), the sanitizers on. A memory error in libpng is itself a finding (an
     upstream bug): the sanitizer aborts the run;
   - the oracle gets them through Png.Ffi.Unit.Read (png_read_lean_decode): Png.Oracle.App.decodeAll
     with real zlib (Png.Ffi.Zlib.real), encoded by Png.Oracle.Outcome.encode.

   Preconditions of libpng_app_decode (libpng_app.h): `data` is not NULL unless `size` is 0, and
   `out` and `out_size` are not NULL. libFuzzer may pass NULL for an empty input, so the harness
   passes the address of a byte then. The call may fail with LIBPNG_APP_FAILED (out of memory): the
   oracle does not model that, so the input is skipped.

   Skipped: an input whose first IHDR claims more than 2^24 samples (libpng_app_skip, libpng_app.h),
   because the oracle may allocate by the claim and the application does not. A skipped input is
   not compared.

   A disagreement prints both outcomes on lines of their own (unit_show: the canonical bytes, cut
   at 256) and the size of the input, then one of
       AFE-FUZZ: read: libpng accepts and the oracle rejects
       AFE-FUZZ: read: libpng rejects and the oracle accepts
       AFE-FUZZ: read: both accept and the images differ
   An outcome accepts when its first byte is 1 (an image). With AFE_FUZZ_DUMP=PATH the harness
   writes libpng's canonical bytes to PATH and compares nothing.

   AFE_FUZZ_READ_FAULT=N (N = 1, 2 or 3) makes the oracle deliberately wrong, to test the harness:
   Png.Ffi.Unit.Read says how (1 flips a sample, 2 rejects what it accepts, 3 accepts what it
   rejects). It is for checking that each of the three findings is reported, and not set otherwise. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libpng_app.h"
#include "unit.h"
#include "../ffi/png_mutator.h"

/* Png.Ffi.Unit.Read (Lean's own prototypes: the arguments are owned, the fault a byte). */
extern lean_object *initialize_libpng_Png_Ffi_Unit_Read(uint8_t builtin);
extern lean_object *png_read_lean_decode(uint8_t fault, lean_object *input);

static uint8_t fault;

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    const char *env = getenv("AFE_FUZZ_READ_FAULT");

    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Read);
    if (env != NULL)
        fault = (uint8_t)atoi(env);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    static const uint8_t none = 0;
    uint8_t *theirs = NULL;
    size_t theirs_size = 0;
    lean_object *ours;

    if (data == NULL)
        data = &none;
    if (libpng_app_skip(data, size))
        return 0;
    if (libpng_app_decode(data, size, &theirs, &theirs_size) != LIBPNG_APP_OK)
        return 0;
    if (unit_dump("AFE_FUZZ_DUMP", theirs, theirs_size)) {
        free(theirs);
        return 0;
    }
    ours = png_read_lean_decode(fault, unit_bytes(data, size));
    if (!unit_equal(ours, theirs, theirs_size)) {
        int theirs_ok = theirs_size != 0 && theirs[0] == 1;
        int ours_ok = unit_size(ours) != 0 && unit_byte(ours, 0) == 1;

        unit_show("libpng", theirs, theirs_size);
        unit_show("oracle", unit_data(ours), unit_size(ours));
        fprintf(stderr, "input (%zu bytes)\n", size);
        fflush(stderr);
        /* The harness aborts below, so what it holds is not released. */
        if (theirs_ok && !ours_ok)
            unit_fail("read: libpng accepts and the oracle rejects");
        if (!theirs_ok && ours_ok)
            unit_fail("read: libpng rejects and the oracle accepts");
        unit_fail("read: both accept and the images differ");
    }
    lean_dec(ours);
    free(theirs);
    return 0;
}

/* The mutator: libFuzzer's own, then CRCs and IDAT repaired, so that most inputs keep going. */
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    return png_custom_mutate(data, size, max_size, seed);
}
