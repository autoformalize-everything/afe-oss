import Png.Decoder.Adam7
import Png.Decoder.Header

/-!
# PNG decoder: the layout of the image data

How the decompressed image data is laid out (`png-3.md §7.2`, `png-3.md §8.1`): the size of each
reduced image, the number of bytes the data must have, and the samples of a reconstructed
scanline. The names and types are those of `Png.Spec.Scanline`, and `libpng/proofs/adam7` proves
each equal to the spec's; nothing is proved here. The decoder is written from the standard and
takes no `Quirks`.

## What the standard says

* An image that is not interlaced is one rectangular pass of `width` by `height` pixels; an
  interlaced one (method 1) is the seven reduced images of `Png.Decoder.Adam7`, in order
  (`png-3.md §8.1`). Some are empty when the image has fewer than five columns or rows
  (`png-3.md §8.1`); an empty pass has no scanline, so no filter type byte (`png-3.md §9.1`).
* Each scanline of a pass is a filter type byte and the pixels of the row packed with no wasted
  bits and padded to a byte boundary at its end, so it is `1 + rowBytes` bytes with
  `rowBytes = (w * bitsPerPixel + 7) / 8` for a pass `w` pixels wide (`png-3.md §7.2`: the
  padding is of each scanline of the pass, not of the image's row, `png-3.md §8.1`).
* Samples of 1, 2 and 4 bits are packed in a byte leftmost first, in the high-order bits; 8-bit
  samples are a byte; 16-bit samples are two bytes, most significant first (`png-3.md §7.2`).
  The unused low-order bits at the end of a scanline are not specified, so they are never read.

## Choices made here

* `passSizes` lists the `(width, height)` of the passes that have scanlines: one `(width, height)`
  for interlace method 0, and for any other method the non-empty ones of the seven passes (the
  header's validity, `Png.Decoder.Header.parse`, limits the method to 0 and 1).
* `dataSize` adds up `height * (1 + rowBytes width)` over the passes of `passSizes`, without
  building the list of row sizes.
* `unpackRow` walks the bytes of the scanline once, tail recursively, producing the samples of each
  byte (sub-byte depths) or of each one or two bytes; samples the row has no bytes for read as 0,
  and a bit depth other than 1, 2, 4, 8 and 16, which no header has (`png-3.md §11.2.1`,
  Table 12), gives no samples.
-/

namespace Png.Decoder.Scanline

open Png.Decoder.Header Png.Decoder.Adam7

/-- The `(width, height)` of each pass of the image that has scanlines, in order: the one pass
of an image that is not interlaced, and the non-empty reduced images of an Adam7 image
(`png-3.md §8.1`). An interlace method other than 0 and 1 (`parse` never gives one) is one pass, as
in `Png.Spec.Scanline`. -/
def passSizes (h : Header) : List (Nat × Nat) :=
  if h.interlaceMethod = 1 then
    (List.range 7).filterMap fun p =>
      let w := passWidth h.width p
      let ht := passHeight h.height p
      if w = 0 ∨ ht = 0 then none else some (w, ht)
  else [(h.width, h.height)]

/-- The number of bytes the decompressed image data must have: for each pass, `height` scanlines
of a filter type byte and `rowBytes width` bytes (`png-3.md §7.2`, `png-3.md §9.1`). -/
def dataSize (h : Header) : Nat :=
  (passSizes h).foldl (fun n (w, ht) => n + ht * (1 + h.rowBytes w)) 0

/-- The first `count` samples of 1, 2 or 4 bits (`depth`) of the bytes `row`, leftmost sample in
the high-order bits (`png-3.md §7.2`), after the samples `acc` already read (latest first); reads
as 0 where `row` has no more bytes. -/
def unpackBits (depth : Nat) : Nat → List UInt8 → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | count, [], acc => acc.reverse ++ List.replicate count 0
  | count, b :: rest, acc =>
    let n := min (8 / depth) count
    let samples := (List.range n).map fun i => (b.toNat >>> (8 - depth * (i + 1))) % 2 ^ depth
    unpackBits depth (count - n) rest (samples.reverse ++ acc)

/-- The first `count` samples of one byte (`wide = false`) or two bytes, most significant first
(`wide = true`), of the bytes `row` (`png-3.md §7.2`), after the samples `acc` already read
(latest first); reads as 0 where `row` has no more bytes. -/
def unpackBytes (wide : Bool) : Nat → List UInt8 → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | count, [], acc => acc.reverse ++ List.replicate count 0
  | count + 1, [b], acc =>
    unpackBytes wide count [] ((if wide then b.toNat * 256 else b.toNat) :: acc)
  | count + 1, b :: c :: rest, acc =>
    if wide then unpackBytes wide count rest ((b.toNat * 256 + c.toNat) :: acc)
    else unpackBytes wide count (c :: rest) (b.toNat :: acc)

/-- The first `count` samples of a reconstructed scanline `row` at bit depth `bitDepth`:
`bitDepth` bits each, most significant bit first for depths 1, 2 and 4, one byte for 8, two
bytes, most significant first, for 16 (`png-3.md §7.2`); the padding bits after the last sample are
not read. Other depths (`parse` never gives one) read as `Png.Spec.Scanline.unpackRow` does: two
bytes from 16 bits on, one from 8, and below 8 the `bitDepth` bits at bit `i * bitDepth`. -/
def unpackRow (bitDepth count : Nat) (row : List UInt8) : List Nat :=
  if bitDepth = 1 ∨ bitDepth = 2 ∨ bitDepth = 4 then unpackBits bitDepth count row []
  else if 16 ≤ bitDepth then unpackBytes true count row []
  else if 8 ≤ bitDepth then unpackBytes false count row []
  else (List.range count).map fun i =>
    ((row.getD (i * bitDepth / 8) 0).toNat >>> (8 - bitDepth - i * bitDepth % 8)) % 2 ^ bitDepth

end Png.Decoder.Scanline
