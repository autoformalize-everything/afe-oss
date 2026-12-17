/-!
# The oracle's decoded image, and its canonical encoding

`Image` is what a decode produced, as the C reference application (`libpng/oracle/app`) assembles
it from the events of a run: the file's samples as stored, de-interlaced, with the palette and the
tRNS data that were kept (`png-3.md §11.2.2` for PLTE, `png-3.md §11.3.1.1` for tRNS). `encode`
writes an `Option Image` (`none` is an error) as the canonical byte string that the spec, the
decoder, the oracle and the C reference application all print, so that the four are compared by
`==` on bytes (`docs/PLAN.md`, "How the decoder and the oracle meet").

This is a copy of `Png.Spec.Outcome`: the same fields, the same derived instances and the same
bytes, because the oracle imports no spec module. It mirrors no C function: libpng never builds an
`Image` from its `png_struct`, and nothing here reads a PNG or calls zlib. The fuzzers compare the
encodings, not the images.

The encoding is `[0]` for an error, else `[1]`, the width and height as four bytes big-endian,
the bit depth, the colour type and the interlace flag as one byte each, the palette (its length as
four bytes, then red, green, blue per entry), the tRNS data (`0`, or `1` then its length as four
bytes and its bytes), and every sample as two bytes big-endian.

Choices made here:

* The fields are `Nat` and lists, as in the spec: the structure does not say they are in range.
  A width, height, palette length or tRNS length of `2 ^ 32` or more, or a sample of `2 ^ 16` or
  more, does not fit its field; `encode` keeps the low bytes (`be32`, `be16`). No decode of the
  progressive reader in its default configuration produces such a value: its user limits are
  1,000,000 by 1,000,000 (`docs/PLAN.md` section 1).
* Sixteen-bit samples are numbers, not byte pairs, and a sample is the file's, unscaled: a 1-bit
  sample is 0 or 1. `encode` always writes two bytes per sample, whatever the bit depth.
* `palette` and `trns` are what a decode kept, not what the file had: the palette is empty when
  there was none or it was dropped, and `trns` is `none` when there was none or it was dropped.
* `interlaced` is a `Bool`; `encode` writes 0 or 1.
* The oracle's code is written to run: `encode` appends to one `ByteArray` with tail-recursive
  loops (`pushBe32`, `pushEntries`, `pushSamples`) and converts to a `List` once at the end, rather
  than building and concatenating lists as the spec does.
-/

namespace Png.Oracle.Outcome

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

/-- `out` followed by the four bytes, big-endian, of a number below `2 ^ 32` (the low bytes of a
larger one). -/
def pushBe32 (out : ByteArray) (n : Nat) : ByteArray :=
  (((out.push (n / 2 ^ 24 % 256).toUInt8).push (n / 2 ^ 16 % 256).toUInt8).push
    (n / 2 ^ 8 % 256).toUInt8).push (n % 256).toUInt8

/-- `out` followed by the two bytes, big-endian, of a number below `2 ^ 16` (the low bytes of a
larger one). -/
def pushBe16 (out : ByteArray) (n : Nat) : ByteArray :=
  (out.push (n / 2 ^ 8 % 256).toUInt8).push (n % 256).toUInt8

/-- `out` followed by the red, green, blue bytes of each palette entry. -/
def pushEntries (out : ByteArray) : List (UInt8 × UInt8 × UInt8) → ByteArray
  | [] => out
  | (r, g, b) :: rest => pushEntries (((out.push r).push g).push b) rest

/-- `out` followed by a palette as bytes: its length as four bytes, then red, green, blue for each
entry. -/
def pushPalette (out : ByteArray) (palette : List (UInt8 × UInt8 × UInt8)) : ByteArray :=
  pushEntries (pushBe32 out palette.length) palette

/-- `out` followed by the tRNS data as bytes: `0` if there is none, else `1`, its length as four
bytes and the bytes. -/
def pushTrns (out : ByteArray) : Option (List UInt8) → ByteArray
  | none => out.push 0
  | some bytes => bytes.foldl ByteArray.push (pushBe32 (out.push 1) bytes.length)

/-- `out` followed by every sample as two bytes big-endian. -/
def pushSamples (out : ByteArray) : List Nat → ByteArray
  | [] => out
  | s :: rest => pushSamples (pushBe16 out s) rest

/-- The canonical encoding of a decode's outcome: `[0]` for an error (`none`, whose cause is never
compared), else `[1]`, the width and height, the bit depth, colour type and interlace flag, the
palette, the tRNS data and every sample as two bytes big-endian. -/
def encode : Option Image → List UInt8
  | none => [0]
  | some img =>
    let out := pushBe32 (pushBe32 (ByteArray.empty.push 1) img.width) img.height
    let out := ((out.push img.bitDepth.toUInt8).push img.colorType.toUInt8).push
      (if img.interlaced then 1 else 0)
    (pushSamples (pushTrns (pushPalette out img.palette) img.trns) img.samples).toList

end Png.Oracle.Outcome
