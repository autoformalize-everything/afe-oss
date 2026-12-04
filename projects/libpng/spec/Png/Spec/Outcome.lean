/-!
# What a decode produces, and its canonical encoding

`Image` is the decoded image: the file's samples as stored, de-interlaced, with the palette and the
tRNS data that were kept (`png-3.md §11.2.2` for PLTE, `png-3.md §11.3.1.1` for tRNS). `encode`
writes an `Option Image` (`none` is an error) as the canonical byte string that the spec, the
decoder, the oracle and the C reference application all print, so that the four are compared by
`==` on bytes (`docs/PLAN.md`, "How the decoder and the oracle meet"). `Png.Decoder.Outcome` and
`Png.Oracle.Outcome` are their own copies of this type and encoding, since those layers import no
spec module.

The encoding is `[0]` for an error, else `[1]`, the width and height as four bytes big-endian,
the bit depth, the colour type and the interlace flag as one byte each, the palette (its length as
four bytes, then red, green, blue per entry), the tRNS data (`0`, or `1` then its length as four
bytes and its bytes), and every sample as two bytes big-endian.

Choices made here:

* The fields are `Nat`, as the task asks: the structure does not say they are in range. A width,
  height, palette length or tRNS length of `2 ^ 32` or more, or a sample of `2 ^ 16` or more, does
  not fit its field; `encode` keeps the low bytes (`be32`, `be16`). No decode of the progressive
  reader in its default configuration produces such a value: its user limits are 1,000,000 by
  1,000,000 (`docs/PLAN.md` section 1).
* Sixteen-bit samples are numbers, not byte pairs, and a sample is the file's, unscaled: a 1-bit
  sample is 0 or 1. `encode` always writes two bytes per sample, whatever the bit depth.
* `palette` and `trns` are what a decode kept, not what the file had: the palette is empty when
  there was none or it was dropped, and `trns` is `none` when there was none or it was dropped.
* `interlaced` is a `Bool`; `encode` writes 0 or 1.
* The module needs nothing beyond Lean core, so it imports nothing (not even Mathlib, which the
  spec may import).
-/

namespace Png.Spec.Outcome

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
  /-- The tRNS data kept, as the chunk's bytes: one alpha byte per palette entry for colour
  type 3, two bytes for grey, six for truecolour. -/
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

/-- An error encodes as the single byte `0`. -/
theorem encode_none : encode none = [0] := rfl

/-- The encoding of an image starts with the byte `1`. -/
theorem encode_some_head (img : Image) : (encode (some img)).head? = some 1 := rfl

/-- Every sample takes two bytes of the encoding. -/
theorem length_flatMap_be16 (samples : List Nat) : (samples.flatMap be16).length =
    2 * samples.length := by
  induction samples with
  | nil => rfl
  | cons s rest ih => simp [be16, ih]; omega

end Png.Spec.Outcome
