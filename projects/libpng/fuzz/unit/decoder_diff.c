/* decoder_diff: the decoder (Png.Decoder, written from the standard) under Quirks.libpng against
   the oracle (Png.Oracle, libpng's C mirrored in Lean), on whole-input decodes, with libpng's
   reference application as the arbiter when they differ (docs/PLAN.md, "How the decoder and the
   oracle meet").

   Input: the whole input is the datastream. It is skipped (the harness returns 0) when it is
   more than 64 kB (65536 bytes), and when its first IHDR claims more than 2^24 samples
   (libpng_app_skip, fuzz/ffi/libpng_app.h): no other input is skipped.

   What each side is given:

   - the decoder: the datastream, to Png.Decoder.Decode.decode Png.Ffi.Zlib.inflate
     Png.Spec.Quirks.libpng (libpng's default limits, Png.Decoder.Decode.Limits.libpng), with the
     system zlib called step by step through the shim of fuzz/ffi (Png.Ffi.Zlib.inflate);
   - the oracle: the datastream, to Png.Oracle.App.decodeAll Png.Ffi.Zlib.real: the progressive
     reader given the whole input in one png_process_data call (pngpread.c:49-62) and the
     reference application's assembly of its events, on the same zlib;
   - libpng, only when those two differ: the datastream, to libpng_app_decode
     (fuzz/ffi/libpng_app.c), the reference application over the vendored libpng.
   The two Lean calls are png_decoder_lean_decoder and png_decoder_lean_oracle
   (Png.Ffi.Unit.Decoder, ../ffi/Png/Ffi/Unit/Decoder.lean); each returns the canonical bytes of
   its outcome (Png.Decoder.Outcome.encode, Png.Oracle.Outcome.encode), and libpng_app_decode
   returns the same encoding (libpng_app.h), so the three are compared byte for byte.

   The preconditions of the C function, libpng_app_decode (libpng_app.h), and how they are met:
   `data` is not NULL unless `size` is 0, and `out` and `out_size` are not NULL (both are this
   harness's locals). The application itself meets those of png_process_data: a read struct and an
   info struct (pngpread.c:53-54), made by png_create_read_struct and png_create_info_struct
   (libpng_app.c:359-365), and the progressive callbacks installed by png_set_progressive_read_fn
   (pngpread.c:922-935, libpng_app.c:366) before the one png_process_data call
   (libpng_app.c:368-373), whose errors longjmp back to the application. Its result is
   LIBPNG_APP_OK for an image and for an error alike; LIBPNG_APP_FAILED means the application
   could not do its work (out of memory), and then there is nothing to arbitrate with.

   On a disagreement the harness prints the size of the input, the first byte at which the
   decoder's and the oracle's bytes differ, and each of the three results, from the start and from
   a little before that byte, on lines of their own, and then one of these (unit_fail):
     `decoder: the decoder differs from the oracle and libpng`   (libpng agrees with the oracle)
     `decoder: the oracle differs from the decoder and libpng`   (libpng agrees with the decoder)
     `decoder: the three differ`                                 (libpng agrees with neither)
     `decoder: the reference application failed`                 (LIBPNG_APP_FAILED)
   A crash of either Lean call (a sanitizer's report, such as a stack overflow) is a finding as
   well; the harness gives the report room to complete (ALT_STACK_SIZE below).
   The custom mutator is png_custom_mutate (fuzz/ffi/png_mutator.h), which repairs the CRCs a
   mutation breaks and mutates the image data under a valid zlib stream. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libpng_app.h"
#include "png_mutator.h"
#include "unit.h"

/* The largest input the harness runs: 64 kB. */
#define DECODER_MAX_INPUT 65536
/* How many bytes before the first difference the second dump of each Lean result starts. */
#define CONTEXT 16

/* Png.Ffi.Unit.Decoder (Lean's own prototypes: the byte arrays are owned). */
extern lean_object *initialize_libpng_Png_Ffi_Unit_Decoder(uint8_t builtin);
extern lean_object *png_decoder_lean_decoder(lean_object *input);
extern lean_object *png_decoder_lean_oracle(lean_object *input);

/* The alternate signal stack the harness installs once the Lean runtime has started. The
   runtime's start (png_ffi_init) leaves one of 8 kB in place of AddressSanitizer's 32 kB (as
   sigaltstack reports them before and after unit_init), and on a stack overflow in the Lean code
   (a loop that is not tail recursive, over a long list) ASan's report overflows that one in turn:
   the process dies of a second SIGSEGV before libFuzzer has written the input to build/artifacts/.
   With this stack the report completes and the input is kept. */
#define ALT_STACK_SIZE (4u << 20)

/* The memory of that stack, kept for the life of the process (and seen by LeakSanitizer). */
static void *alt_stack;

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    stack_t ss = {0};

    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_Decoder);
    alt_stack = malloc(ALT_STACK_SIZE);
    ss.ss_sp = alt_stack;
    ss.ss_size = ALT_STACK_SIZE;
    if (alt_stack == NULL || sigaltstack(&ss, NULL) != 0)
        unit_fail("decoder: cannot install the alternate signal stack");
    return 0;
}

/* The first index at which a[0..na) and b[0..nb) differ: the shorter size when one is a prefix of
   the other. */
static size_t first_difference(const uint8_t *a, size_t na, const uint8_t *b, size_t nb)
{
    size_t n = na < nb ? na : nb;
    size_t i = 0;

    while (i < n && a[i] == b[i])
        i++;
    return i;
}

/* unit_show of data[from..size), `from` at most `size`. */
static void show_from(const char *label, const uint8_t *data, size_t size, size_t from)
{
    fprintf(stderr, "%s from byte %zu:\n", label, from);
    unit_show(label, data + from, size - from);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    lean_object *input, *dec, *ora;
    const uint8_t *d, *o;
    size_t nd, no, diff, from;
    uint8_t *lib = NULL;
    size_t nl = 0;
    int dec_is_lib, ora_is_lib;

    if (size > DECODER_MAX_INPUT || libpng_app_skip(data, size))
        return 0;

    input = unit_bytes(data, size);
    lean_inc(input); /* the first call consumes one reference, the second the other */
    dec = png_decoder_lean_decoder(input);
    ora = png_decoder_lean_oracle(input);
    d = unit_data(dec);
    nd = unit_size(dec);
    o = unit_data(ora);
    no = unit_size(ora);
    if (nd == no && (nd == 0 || memcmp(d, o, nd) == 0)) {
        lean_dec(dec);
        lean_dec(ora);
        return 0;
    }

    diff = first_difference(d, nd, o, no);
    from = diff < CONTEXT ? 0 : diff - CONTEXT;
    fprintf(stderr, "decoder_diff: an input of %zu bytes; the decoder's and the oracle's results "
                    "first differ at byte %zu\n", size, diff);
    unit_show("decoder", d, nd);
    unit_show("oracle", o, no);
    show_from("decoder", d, nd, from < nd ? from : nd);
    show_from("oracle", o, no, from < no ? from : no);
    if (libpng_app_decode(data, size, &lib, &nl) != LIBPNG_APP_OK)
        unit_fail("decoder: the reference application failed");
    unit_show("libpng", lib, nl);
    show_from("libpng", lib, nl, from < nl ? from : nl);
    dec_is_lib = nd == nl && memcmp(d, lib, nl) == 0;
    ora_is_lib = no == nl && memcmp(o, lib, nl) == 0;
    if (ora_is_lib)
        unit_fail("decoder: the decoder differs from the oracle and libpng");
    if (dec_is_lib)
        unit_fail("decoder: the oracle differs from the decoder and libpng");
    unit_fail("decoder: the three differ");
    return 0;
}

/* The harness's own fuzzing: libFuzzer's mutation, with the CRCs repaired and the image data
   mutated under a valid zlib stream (png_custom_mutate, fuzz/ffi/png_mutator.h). */
size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    return png_custom_mutate(data, size, max_size, seed);
}
