/* A structure-aware mutator for PNG datastreams, for the harnesses that feed PNG files to libpng
   and to the Lean formalization (read_diff, decoder_diff). A byte-level mutation of a PNG nearly
   always breaks a checksum, and a broken one can keep the image from reaching the comparison of
   rows. In libpng's progressive reader with the default flags (docs/PLAN.md, "The reference
   application"), a wrong CRC on a chunk checked as critical ends the read
   (`png_crc_finish_critical`, `pngrutil.c:342-351`: `png_chunk_error(png_ptr, "CRC error")`
   unless the CRC action says to use the data), though an optional PLTE and the IEND chunk are
   checked as ancillary, so only a warning (`pngrutil.c:1049-1051`, `pngrutil.c:1101`). A zlib
   error in the IDAT data (a wrong Adler-32 among them) that inflate reports before the last row
   has been delivered ends the stream there, and the rows not yet delivered never arrive: the
   last row too when the error comes from the inflate call that produced it, since the error is
   checked first (`pngpread.c:541-566`). After the last row it is a warning. The functions here repair the CRCs a byte-level mutation breaks, or mutate the
   filtered image bytes under a valid zlib stream, so that the fuzzer reaches the filters, Adam7
   and the palette code.

   The layout they work on is the chunk layout of `png-3.md §5.3`: after the 8 bytes of the
   signature (which they copy and never look at), chunks of a 4-byte big-endian length, a 4-byte
   type, `length` bytes of data and a 4-byte CRC over the type and the data (`png-3.md §5.5`). The
   standard caps the length at 2^31 - 1 (`png-3.md §5.3`; libpng's reader enforces it: the
   length is read by `png_get_uint_31` (`pngrutil.c:197`), which raises an error above that,
   `pngrutil.c:40-48`); these functions do not: a chunk "lies inside" the input when all of its
   12 + length bytes do, the length being the field read as an unsigned 32-bit number, whatever
   its value. Every function accepts any bytes: it stops at the first chunk that runs past the end
   and copies the bytes from there on. */
#ifndef LIBPNG_PNG_MUTATOR_H
#define LIBPNG_PNG_MUTATOR_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Writes into `data[0..size)` the CRC (zlib's crc32 over the type and the data) of every chunk
   that lies inside it, walking the chunks by their length fields from byte 8, and stops at the
   first that runs past `size`. Changes no other byte. Returns `size`. */
size_t png_mutate_fix_crcs(uint8_t *data, size_t size);

/* png_mutate_fix_crcs, giving zlib's crc32 at most `step` bytes a call (0, or more than a uInt
   holds: as many as a uInt holds, which is what png_mutate_fix_crcs does). A chunk's type and
   data can be more bytes than one call takes; this is the way a test runs the loop that feeds
   them in pieces on small inputs. */
size_t png_mutate_fix_crcs_in_steps(uint8_t *data, size_t size, size_t step);

/* What png_mutate_idat_report says about the mutation it made. */
typedef struct {
    /* 1 when the IDAT chunks were replaced; 0 when the input is returned unchanged, and then
       `filtered` is NULL and `filtered_size` 0. */
    int mutated;
    /* The mutated filtered bytes (the scanlines, each with its filter byte, png-3.md §7.3) that
       the new IDAT data inflates to, in memory the caller releases with free(). */
    uint8_t *filtered;
    size_t filtered_size;
} png_idat_report;

/* Inflates the concatenation of the data of the IDAT chunks that lie inside `data[0..size)`
   with zlib, applies one to four mutations chosen from `seed` to the filtered bytes (flip a bit;
   set the filter byte of a row to 0..5; truncate; extend; duplicate a row: rows come from the
   fields of the IHDR, `png-3.md §11.2.1`, `png-3.md §7.2`, and the passes of Adam7,
   `png-3.md §8.1`, taken as a guess that only aims the mutations), deflates them again (level
   and strategy chosen from `seed`, level 0 being stored blocks; level 9 if that does not fit)
   with a correct Adler-32, and writes them back as one IDAT chunk or several (a seeded split,
   empty ones included, none longer than 2^31 - 1 bytes) with correct CRCs at the place of the
   first IDAT chunk. The other chunks are copied as they are
   (their CRCs too) in order, and so are the bytes after the last chunk that lies inside.

   Precondition: `data` holds `max_size` bytes (libFuzzer's custom-mutator contract), of which
   the first `size` are the datastream; the result is written in place over the first
   result-size of them, at most `max_size` (the memcpy after the loop that builds the result in
   png_mutate_idat_report, png_mutator.c).

   The result is at most `max_size` bytes, and `data` is changed only when the result is
   written: when it would not fit even at level 9, or there is no IDAT chunk, or no IDAT data
   inflates (an error before any output, or a preset dictionary), or memory runs out, `data` is
   unchanged and `size` is returned. There is no other limit: the inflated bytes take what they
   take (at most 1032 times the IDAT data, deflate's largest expansion). A stream that ends with
   no output (`compress("")`) is mutated like any other. Returns the new size. */
size_t png_mutate_idat(uint8_t *data, size_t size, size_t max_size, unsigned seed);

/* png_mutate_idat, and in `*report` (not NULL) what it did: the way a test sees the mutated
   filtered bytes. */
size_t png_mutate_idat_report(uint8_t *data, size_t size, size_t max_size, unsigned seed,
                              png_idat_report *report);

/* libFuzzer's own mutator, defined by libFuzzer in a program linked with it. */
extern size_t LLVMFuzzerMutate(uint8_t *data, size_t size, size_t max_size);

/* What a harness's `LLVMFuzzerCustomMutator` calls: libFuzzer's mutation first, then half the
   time png_mutate_fix_crcs and one time in four png_mutate_idat (which writes correct CRCs for
   the IDAT chunks it makes), chosen from `seed` by bits that do not overlap. Returns the new
   size, at most `max_size`. */
static inline size_t png_custom_mutate(uint8_t *data, size_t size, size_t max_size, unsigned seed)
{
    unsigned h = seed * 2654435761u;

    h ^= h >> 15;
    h *= 2246822519u;
    h ^= h >> 13;
    size = LLVMFuzzerMutate(data, size, max_size);
    if ((h & 1) != 0)
        size = png_mutate_fix_crcs(data, size);
    if (((h >> 1) & 3) == 0)
        size = png_mutate_idat(data, size, max_size, seed);
    return size;
}

#ifdef __cplusplus
}
#endif

#endif
