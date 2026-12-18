/-!
# PNG decoder: the image header

The IHDR chunk as a decoder reads it (`png-3.md §11.2.1`): width and height as four-byte integers,
then the bit depth, colour type, compression method, filter method and interlace method as one
byte each. The names and types are those of `Png.Spec.Header`, and `libpng/proofs/header` proves
`parse = Png.Spec.Header.parse`; nothing is proved here. The decoder is written from the standard
and takes no `Quirks`: libpng accepts and rejects the same headers.

## What is accepted

`parse` accepts the 13 data bytes of an IHDR chunk exactly when the chunk is valid:

* 13 bytes, no more and no fewer (`png-3.md §11.2.1`);
* width and height in `1 .. 2 ^ 31 - 1`: zero is invalid (`png-3.md §11.2.1`), and PNG four-byte
  integers are limited to `0 .. 2 ^ 31 - 1` (`png-3.md §7.1`);
* a colour type and bit depth that go together, as `png-3.md §11.2.1` Table 12 lists them: type 0
  with 1, 2, 4, 8 or 16, type 2 with 8 or 16, type 3 with 1, 2, 4 or 8, types 4 and 6 with 8 or 16;
* compression method 0, filter method 0 and interlace method 0 or 1 (`png-3.md §11.2.1`).

The 1,000,000 column and row limit of libpng's configuration is not here: it is
`Png.Decoder.Decode.Limits`, `libpng/decoder/decode`'s.

## Choices

* The fields are `Nat`, as in the spec, though every one of them fits a byte but the dimensions:
  this keeps `Header` the same type on both sides. `parse` matches the 13 bytes as a list pattern,
  so a list of any other length falls through to `none` without a length test.
* `Header.rowBytes h w` is the bytes of a scanline of `w` pixels without its filter byte,
  `(w * bitsPerPixel + 7) / 8` (`png-3.md §7.2`: pixels are packed with no wasted bits between them
  and scanlines begin on byte boundaries). It takes the width as an argument because an interlaced
  image's passes (`png-3.md §8.1`) have scanlines of other widths.
-/

namespace Png.Decoder.Header

/-- The image header of a PNG datastream (`png-3.md §11.2.1`): the fields of the IHDR chunk, each
as the number it spells. -/
structure Header where
  /-- The width of the image in pixels. -/
  width : Nat
  /-- The height of the image in pixels. -/
  height : Nat
  /-- The number of bits per sample, or per palette index for colour type 3. -/
  bitDepth : Nat
  /-- The colour type: 0 greyscale, 2 truecolour, 3 indexed, 4 greyscale with alpha, 6 truecolour
  with alpha. -/
  colorType : Nat
  /-- The compression method; only 0 is defined. -/
  compressionMethod : Nat
  /-- The filter method; only 0 is defined. -/
  filterMethod : Nat
  /-- The interlace method: 0 none, 1 Adam7. -/
  interlaceMethod : Nat
  deriving DecidableEq, Repr

/-- Whether bit depth `d` is allowed with colour type `c` (`png-3.md §11.2.1`, Table 12). -/
def validDepth (c d : Nat) : Bool :=
  match c with
  | 0 => d == 1 || d == 2 || d == 4 || d == 8 || d == 16
  | 2 | 4 | 6 => d == 8 || d == 16
  | 3 => d == 1 || d == 2 || d == 4 || d == 8
  | _ => false

/-- The number of the four bytes `a b c d` read as a PNG four-byte unsigned integer, most
significant byte first (`png-3.md §7.1`). -/
def uint32 (a b c d : UInt8) : Nat :=
  ((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat

/-- The header of the 13 data bytes of an IHDR chunk, or `none` when the chunk is invalid: not 13
bytes, a width or height outside `1 .. 2 ^ 31 - 1` (`png-3.md §7.1`), a bit depth that does not go
with the colour type, a compression or filter method other than 0 or an interlace method above 1
(`png-3.md §11.2.1`). -/
def parse : List UInt8 → Option Header
  | [w0, w1, w2, w3, h0, h1, h2, h3, depth, color, comp, filt, inter] =>
    let width := uint32 w0 w1 w2 w3
    let height := uint32 h0 h1 h2 h3
    if 0 < width ∧ width < 2 ^ 31 ∧ 0 < height ∧ height < 2 ^ 31 ∧
        validDepth color.toNat depth.toNat ∧ comp = 0 ∧ filt = 0 ∧ inter ≤ 1 then
      some { width, height, bitDepth := depth.toNat, colorType := color.toNat,
             compressionMethod := 0, filterMethod := 0, interlaceMethod := inter.toNat }
    else none
  | _ => none

/-- The number of samples per pixel: 1, 3, 1, 2 and 4 for colour types 0, 2, 3, 4 and 6
(`png-3.md §11.2.1`, Table 12: a greyscale sample, an R,G,B triple, a palette index, a grey and an
alpha sample, an R,G,B triple and an alpha sample). Other colour types (`parse` never gives
one) have 4, as in `Png.Spec.Header`, so that the two agree on every header. -/
def Header.channels (h : Header) : Nat :=
  match h.colorType with
  | 0 | 3 => 1
  | 2 => 3
  | 4 => 2
  | _ => 4

/-- The number of bits per pixel: the channels times the bit depth (`png-3.md §7.2`). -/
def Header.bitsPerPixel (h : Header) : Nat :=
  h.channels * h.bitDepth

/-- The bytes of a scanline of `w` pixels, without its filter byte: the pixels are packed with no
wasted bits between them and the scanline ends on a byte boundary (`png-3.md §7.2`). -/
def Header.rowBytes (h : Header) (w : Nat) : Nat :=
  (w * h.bitsPerPixel + 7) / 8

end Png.Decoder.Header
