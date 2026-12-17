/* The reference application over libpng (docs/PLAN.md, "The reference application").
   It assembles the progressive reader's callbacks into a single outcome for comparison
   with the planned Lean assembly of the oracle's events (Png.Oracle.App.assemble).

   The outcome is returned as the canonical bytes of Png.Spec.Outcome.encode (docs/PLAN.md, "How
   the decoder and the oracle meet"):

     outcome = 00                                          an error (the cause is never compared)
             | 01 width height bitDepth colorType interlaced palette trns samples
     width, height          4 bytes big-endian
     bitDepth, colorType, interlaced    1 byte each (interlaced is 0 or 1)
     palette = count (4 bytes big-endian), then count * (red green blue)
     trns    = 00 | 01 length (4 bytes big-endian) bytes
     samples = width * height * channels samples, row by row, de-interlaced, 2 bytes big-endian each

   The 2x2 grey image with the samples 16, 32, 48, 64 is
   01 00000002 00000002 08 00 00 00000000 00 0010 0020 0030 0040 (25 bytes). */
#ifndef LIBPNG_APP_H
#define LIBPNG_APP_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status of libpng_app_decode. An error of libpng, or of the datastream, is not a failure of the
   application: it is the outcome 00. */
#define LIBPNG_APP_OK 0
/* The application could not do its work (out of memory, or arguments that cannot be a datastream:
   `data` NULL with a non-zero `size`, `out` or `out_size` NULL). Nothing is returned. */
#define LIBPNG_APP_FAILED (-1)

/* The most samples (width * height * channels of the IHDR) a header may claim for the harnesses
   to run an input: 2^24. libpng_app_skip says when an input claims more. */
#define LIBPNG_APP_MAX_SAMPLES ((uint64_t)1 << 24)

/* Runs libpng's progressive reader (`png_process_data`, the whole input in one call) on the
   datastream `data[0..size)`, in libpng's default configuration with no transforms. Benign
   errors are warnings (pngread.c:61-62, pngerror.c:308-319). On LIBPNG_APP_OK `*out` holds
   the canonical bytes in a malloc'd buffer of `*out_size` (at least one) bytes, which the
   caller releases with `free`. On failure, if both output arguments are valid, `*out` is NULL
   and `*out_size` is 0.

   Warnings are counted per decode and omitted from the outcome. Errors `longjmp` to the
   application. The outcome is an image only if libpng raised no error, both the info and end
   callbacks ran and every row arrived. The application requires one row per scanline for a
   non-interlaced image and every row of each non-empty pass for Adam7. It places each pixel
   itself (png-3.md §8.1).

   The application never allocates by the header's claim: it keeps the rows as they arrive and
   builds the output only once all have. (libpng's own row buffers are libpng's: they follow the
   width.) The caller still skips the inputs libpng_app_skip names, because the other side of a
   comparison may not be as careful. The call keeps no state between calls, and so can be made
   from any thread. */
int libpng_app_decode(const uint8_t *data, size_t size, uint8_t **out, size_t *out_size);

/* Whether the harnesses should skip this input: whether the first IHDR chunk of the datastream
   claims more than LIBPNG_APP_MAX_SAMPLES samples (width * height * channels, with the channels
   of its colour type: 1, 3, 1, 2, 4 for the types 0, 2, 3, 4, 6; an invalid colour type claims
   none). Walk chunks by length from byte 8, stopping at the first incomplete chunk. The
   progressive reader requires 13 IHDR data bytes and all four CRC bytes before handling IHDR
   (pngpread.c:27-29, pngpread.c:240-246). A short or wrong-length IHDR claims nothing.
   The guard checks neither the signature nor the CRC value. Returns 1 to skip, 0 to run. */
int libpng_app_skip(const uint8_t *data, size_t size);

#ifdef __cplusplus
}
#endif

#endif
