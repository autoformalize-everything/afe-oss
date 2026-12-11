/* The reference application over libpng (docs/PLAN.md, "The reference application"): what
   "libpng's outcome" for a datastream is. libpng does not decode a PNG, it calls an application
   back; this is the small application whose callbacks define the outcome, in C over the library.
   It exists twice: here, and in Lean over the oracle's events (Png.Oracle.App.assemble). The
   `read` harness compares the two on every input.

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
   datastream `data[0..size)`, in libpng's default configuration (benign errors are warnings:
   pngread.c:61-62, the user limits 1,000,000 by 1,000,000, no transform), and returns the outcome
   in the canonical bytes: on LIBPNG_APP_OK `*out` is a malloc'd buffer of `*out_size` (at least
   one) bytes, which the caller releases with `free`. On any other status `*out` is NULL and
   `*out_size` 0.

   The outcome is an image only if libpng raised no error (errors `longjmp` to the application;
   warnings are dropped), the info callback ran, the end callback ran and every row of the image
   arrived (its height for a non-interlaced image, the rows of the non-empty Adam7 passes for an
   interlaced one: "every row arrived" is the application's rule and not libpng's, which can end
   without error having delivered fewer: docs/PLAN.md). Rows are delivered as stored, pass by pass
   for an interlaced image, and the application places each pixel itself (png-3.md §8.1).

   The application never allocates by the header's claim: it keeps the rows as they arrive and
   builds the output only once all have. (libpng's own row buffers are libpng's: they follow the
   width.) The caller still skips the inputs libpng_app_skip names, because the other side of a
   comparison may not be as careful. The call keeps no state between calls, and so can be made
   from any thread. */
int libpng_app_decode(const uint8_t *data, size_t size, uint8_t **out, size_t *out_size);

/* Whether the harnesses should skip this input: whether the first IHDR chunk of the datastream
   claims more than LIBPNG_APP_MAX_SAMPLES samples (width * height * channels, with the channels
   of its colour type: 1, 3, 1, 2, 4 for the types 0, 2, 3, 4, 6; an invalid colour type claims
   none). The chunks are walked by their length fields from byte 8, as libpng reads them; the
   walk ends at the first chunk that does not lie whole inside the input, and an IHDR that is not
   13 bytes long or is cut short claims nothing (libpng rejects the first and never reads the
   second). The signature is not checked. Returns 1 to skip, 0 to run. */
int libpng_app_skip(const uint8_t *data, size_t size);

#ifdef __cplusplus
}
#endif

#endif
