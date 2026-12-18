import Png.Spec.Header
import Png.Spec.Adam7

/-!
# PNG: scanline layout and samples

How the filtered image data is laid out, and how the samples of a scanline are read: the
`(width, height)` of each pass that has scanlines (`passSizes`), the size in bytes of each scanline
(`rowSizes`), the size of the whole decompressed image data (`dataSize`), and the samples of a
reconstructed scanline (`unpackRow`).

## What the standard says

A PNG image, or a pass of an interlaced one, is a rectangle of pixels, scanlines from top to bottom
(`png-3.md §7.2`, `png-3.md §4.6.2`). Pixels are packed into a scanline with no bit between them,
and a scanline begins on a byte boundary, so that a scanline of `w` pixels takes
`(w * bitsPerPixel + 7) / 8` bytes (`Header.rowBytes`); the filter type byte comes before them
(`png-3.md §7.3`). With interlace method 0 the image is one reduced image; with method 1 it is the
seven reduced images of Adam7, a pass after a pass, and a scanline that does not fill whole bytes is
padded as `png-3.md §7.2` says, at the end of *each pass's* scanline and not of a row of the whole
image (`png-3.md §8.1`). An empty pass (no column or no row) has no scanline, so no filter type
byte (`png-3.md §8.1`, `png-3.md §13.10`).

Samples of depth 1, 2 or 4 are packed with the leftmost sample in the high-order bits of a byte
(`png-3.md §7.2`); samples of depth 16 are two bytes, most significant first (`png-3.md §7.2`);
the bits of the last byte after the last pixel are unused and their contents are not specified
(`png-3.md §7.2`).

## What libpng does

libpng sizes a scanline as `Header.rowBytes` does, with `PNG_ROWBYTES` (`pngpriv.h:754-757`):
`(width * pixel_bits + 7) >> 3` below 8 bits per pixel, `width * (pixel_bits >> 3)` from 8 on.
Both readers inflate `rowbytes + 1` bytes per scanline, the filter type byte and the row: the
sequential reader in `png_read_row` (`pngread.c:310`, `pngread.c:448`), the progressive reader in
`png_process_IDAT_data` (`pngpread.c:528-529`), where `rowbytes` is that of the width of the
current pass. Both skip an empty pass, as `passSizes` does; `Png.Spec.Adam7` says where
(`png_read_finish_row`, `pngrutil.c:4380-4401`). When the application asks for one sample per
byte (`png_set_packing`), `png_do_unpack` (`pngrtran.c:2293-2381`) reads the samples of depths 1,
2 and 4 most significant bit first and only `width` of them, so it never reads the padding bits.

## Choices made here

* This module is about the datastream, so it has no `Quirks` argument and does not say what a reader
  does with the data. `Png.Spec.Adam7` gives the pass sizes; `passSizes` keeps those with a pixel in
  every scanline and a scanline.
* `passSizes` takes any interlace method other than 1 to be method 0: the header parser accepts no
  other (`Png.Spec.Header.parse`), so the value for a header with another method is a value nothing
  reads.
* `rowSizes` is the `rows` argument of `Png.Spec.Zlib.decompress`, and `dataSize` is its sum.
* `unpackRow` is total: a byte the row does not have reads as 0, so a row that is too short gives
  samples from what is there and zeros after it. Its depths are the five of `png-3.md §11.2.1`;
  for any other depth, which no valid header has, the samples are some value nothing reads.
-/

namespace Png.Spec.Scanline

open Png.Spec Png.Spec.Adam7

/-- The `(width, height)` of each pass of the image of header `h` that has scanlines, in the order
the data holds them: the image itself for interlace method 0, and for method 1 the reduced images of
the seven passes of Adam7 without the empty ones (`png-3.md §8.1`). -/
def passSizes (h : Header) : List (Nat × Nat) :=
  if h.interlaceMethod = 1 then
    ((List.range 7).map fun p => (passWidth h.width p, passHeight h.height p)).filter
      fun s => 0 < s.1 && 0 < s.2
  else [(h.width, h.height)]

/-- The size in bytes of each scanline of the image data of header `h`, filter type byte included,
in the order the data holds them: for each pass `(width, height)` of `passSizes h`, `height`
scanlines of `1 + h.rowBytes width` bytes (`png-3.md §7.2`, `png-3.md §7.3`, `png-3.md §8.1`). -/
def rowSizes (h : Header) : List Nat :=
  (passSizes h).flatMap fun s => List.replicate s.2 (1 + h.rowBytes s.1)

/-- The number of bytes the decompressed image data of header `h` must have: the sizes of all its
scanlines. -/
def dataSize (h : Header) : Nat :=
  (rowSizes h).sum

/-- Sample `i` of a scanline of samples of `bitDepth` bits: for depths 1, 2 and 4 the `bitDepth`
bits from bit `i * bitDepth` of the row, counted from the most significant bit of the first byte;
for depth 8 the byte `i`; for depth 16 the bytes `2 * i` and `2 * i + 1`, most significant first
(`png-3.md §7.2`). A byte the row lacks reads as 0. -/
def sample (bitDepth : Nat) (row : List UInt8) (i : Nat) : Nat :=
  if 16 ≤ bitDepth then
    (row.getD (2 * i) 0).toNat * 256 + (row.getD (2 * i + 1) 0).toNat
  else if 8 ≤ bitDepth then
    (row.getD i 0).toNat
  else
    ((row.getD (i * bitDepth / 8) 0).toNat >>> (8 - bitDepth - i * bitDepth % 8)) %
      2 ^ bitDepth

/-- The first `count` samples of a reconstructed scanline `row` (the bytes after its filter type
byte) of samples of `bitDepth` bits: `bitDepth` bits each, most significant bit first for depths 1,
2 and 4, one byte for 8, two bytes big-endian for 16. The bits after the last sample are padding
and are ignored, whatever they hold (`png-3.md §7.2`). -/
def unpackRow (bitDepth count : Nat) (row : List UInt8) : List Nat :=
  (List.range count).map (sample bitDepth row)

/-- `unpackRow` returns exactly `count` samples. -/
theorem length_unpackRow (bitDepth count : Nat) (row : List UInt8) :
    (unpackRow bitDepth count row).length = count := by
  simp [unpackRow]

/-- Every sample of a valid depth is below `2 ^ bitDepth`. -/
theorem sample_lt {bitDepth : Nat} (hd : bitDepth ∈ [1, 2, 4, 8, 16]) (row : List UInt8)
    (i : Nat) : sample bitDepth row i < 2 ^ bitDepth := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have h0 := (row.getD i 0).toNat_lt
  have h1 := (row.getD (2 * i) 0).toNat_lt
  have h2 := (row.getD (2 * i + 1) 0).toNat_lt
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp only [sample] <;> split_ifs <;> omega

/-- Without interlacing, the image data is `height` scanlines of `1 + rowBytes width` bytes. -/
theorem dataSize_of_interlaceMethod_ne {h : Header} (hi : h.interlaceMethod ≠ 1) :
    dataSize h = h.height * (1 + h.rowBytes h.width) := by
  simp [dataSize, rowSizes, passSizes, hi]

/-- The scanlines of the image data of header `h` are those of `rowSizes h`, one per row of each
pass: their number is the sum of the heights of the passes. -/
theorem length_rowSizes (h : Header) : (rowSizes h).length = ((passSizes h).map Prod.snd).sum := by
  simp [rowSizes, List.length_flatMap]

end Png.Spec.Scanline
