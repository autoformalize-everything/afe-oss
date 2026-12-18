/-!
# PNG decoder: what a decode produces, and its canonical encoding

`Image` is the decoded image: the file's samples as stored, de-interlaced, with the palette and the
tRNS data that were kept (`png-3.md §11.2.2` for PLTE, `png-3.md §11.3.1.1` for tRNS). `encode`
writes an `Option Image` (`none` is an error) as the canonical byte string that the spec, the
decoder, the oracle and the C reference application all print, so that the four are compared by
`==` on bytes (`docs/PLAN.md`, "How the decoder and the oracle meet"). This module is the decoder's
own copy of `Png.Spec.Outcome`, with the same names, fields and types, because the decoder
imports no spec module but `Png.Spec.Quirks`; `libpng/proofs/decode` relates the two by a
structure-preserving map and proves the encodings equal. Nothing is proved here.

The encoding is `[0]` for an error, else `[1]`, the width and height as four bytes big-endian,
the bit depth, the colour type and the interlace flag as one byte each, the palette (its length as
four bytes, then red, green, blue per entry), the tRNS data (`0`, or `1` then its length as four
bytes and its bytes), and every sample as two bytes big-endian.

Choices made here, those of the spec's module:

* The fields are `Nat`: the structure does not say they are in range. A width, height, palette
  length or tRNS length of `2 ^ 32` or more, or a sample of `2 ^ 16` or more, does not fit its
  field; `encode` keeps the low bytes (`be32`, `be16`). `Png.Decoder.Decode.decodeWith` produces
  no such value: a width and a height are PNG four-byte integers, below `2 ^ 31`
  (`png-3.md §7.1`), a palette has at most 256 entries and a tRNS chunk at most 256 bytes, and a
  sample has at most 16 bits.
* Sixteen-bit samples are numbers, not byte pairs, and a sample is the file's, unscaled: a 1-bit
  sample is 0 or 1. `encode` always writes two bytes per sample, whatever the bit depth.
* `palette` and `trns` are what a decode kept, not what the file had: the palette is empty when
  there was none or it was dropped, and `trns` is `none` when there was none or it was dropped.
* `interlaced` is a `Bool`; `encode` writes 0 or 1.
* The encoding is a list of bytes, as the spec's is, built by `List.append` and `List.flatMap`,
  both of which run in constant stack and in time linear in the result.
-/

namespace Png.Decoder.Outcome

/-- A decoded image: its header fields, the palette and tRNS data kept, and its samples. -/
structure Image where
  /-- The width in pixels. -/
  width : Nat
  /-- The height in pixels. -/
  height : Nat
  /-- The number of bits per sample (or per palette index). -/
  bitDepth : Nat
  /-- The colour type (0, 2, 3, 4 or 6). -/
  colorType : Nat
  /-- Whether the image is Adam7-interlaced. -/
  interlaced : Bool
  /-- The PLTE entries kept as red, green, blue; for an indexed image at most `2 ^ bitDepth`
  of them, empty when there is none or it was dropped. -/
  palette : List (UInt8 × UInt8 × UInt8)
  /-- The tRNS data kept, as the chunk's bytes: for colour type 3 one alpha byte for each of the
  first palette entries (at most as many as the palette has), two bytes for grey, six for
  truecolour. -/
  trns : Option (List UInt8)
  /-- The `width * height * channels` samples, row by row, pixel by pixel, de-interlaced, each
  below `2 ^ bitDepth`, without padding bits. -/
  samples : List Nat
  deriving DecidableEq, Repr

/-- The four bytes, big-endian, of a number below `2 ^ 32` (the low bytes of a larger one). -/
def be32 (n : Nat) : List UInt8 :=
  [(n / 2 ^ 24 % 256).toUInt8, (n / 2 ^ 16 % 256).toUInt8, (n / 2 ^ 8 % 256).toUInt8,
    (n % 256).toUInt8]

/-- The two bytes, big-endian, of a number below `2 ^ 16` (the low bytes of a larger one). -/
def be16 (n : Nat) : List UInt8 :=
  [(n / 2 ^ 8 % 256).toUInt8, (n % 256).toUInt8]

/-- A palette as bytes: its length as four bytes, then red, green, blue for each entry. -/
def encodePalette (palette : List (UInt8 × UInt8 × UInt8)) : List UInt8 :=
  be32 palette.length ++ palette.flatMap fun (r, g, b) => [r, g, b]

/-- The tRNS data as bytes: `0` if there is none, else `1`, its length as four bytes and the
bytes. -/
def encodeTrns : Option (List UInt8) → List UInt8
  | none => [0]
  | some bytes => 1 :: be32 bytes.length ++ bytes

/-- The canonical encoding of a decode's outcome: `[0]` for an error (`none`, whose cause is never
compared), else `[1]`, the width and height, the bit depth, colour type and interlace flag, the
palette, the tRNS data and every sample as two bytes big-endian. -/
def encode : Option Image → List UInt8
  | none => [0]
  | some img =>
    1 :: be32 img.width ++ be32 img.height ++
      [img.bitDepth.toUInt8, img.colorType.toUInt8, if img.interlaced then 1 else 0] ++
      encodePalette img.palette ++ encodeTrns img.trns ++ img.samples.flatMap be16

end Png.Decoder.Outcome
