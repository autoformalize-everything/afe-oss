/* A structure-aware mutator for PNG datastreams, for the harnesses that feed PNG files to libpng
   and to the Lean formalization (read_diff, decoder_diff): a byte-level mutation of a PNG nearly
   always breaks a CRC (libpng ends on the first critical chunk with a wrong one,
   `png_crc_finish_critical`, pngrutil.c:311-357: `png_chunk_error(png_ptr, "CRC error")` unless
   the CRC action says to use the data) or the Adler-32 of the zlib stream, and then both sides
   only say "error". The functions here repair what a byte-level mutation breaks, or mutate the
   filtered image bytes under a valid zlib stream, so that the fuzzer reaches the filters, Adam7
   and the palette code.

   The layout they work on is the chunk layout of png-3.md §5.3: after the 8 bytes of the
   signature (which they copy and never look at), chunks of a 4-byte big-endian length, a 4-byte
   type, `length` bytes of data and a 4-byte CRC over the type and the data (png-3.md §5.5). A
   chunk "lies inside" the input when all of its 12 + length bytes do, the length taken as an
   unsigned 32-bit number. Every function accepts any bytes: it stops at the first chunk that
   runs past the end and copies the bytes from there on. */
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
   IHDR, png-3.md §11.2.1, §7.2, and the passes of Adam7, png-3.md §8.1), deflates them again
   (level and strategy chosen from `seed`, level 0 being stored blocks) with a correct Adler-32,
   and writes them back as one IDAT chunk or several (a seeded split, empty ones included) with
   correct CRCs at the place of the first IDAT chunk. The other chunks are copied as they are
   (their CRCs too) in order, and so are the bytes after the last chunk that lies inside.

   Precondition: `data` holds `max_size` bytes (libFuzzer's custom-mutator contract), of which
   the first `size` are the datastream; the result is written in place over the first
   result-size of them, at most `max_size` (png_mutator.c:442-447).

   The result is at most `max_size` bytes, and `data` is changed only when the result is
   written: when it would not fit, or there is no IDAT chunk, or no IDAT data inflates (an error
   before any output, a preset dictionary, or more than the cap), `data` is unchanged and `size`
   is returned. A stream that ends with no output (`compress("")`) is mutated like any other.
   Returns the new size. */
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
