import Png.Decoder.Outcome

/-!
Unit tests of `Png.Decoder.Outcome.encode`, the decoder's copy of the canonical encoding: the bytes
of an error and of grey and palette images with and without a tRNS chunk (`docs/PLAN.md`, "How the
decoder and the oracle meet"), the fields of the header as one byte or several, and the low bytes
kept of a number that does not fit its field.
-/

open Png.Decoder.Outcome

namespace Png.Test.DecoderOutcome

/- An error is the single byte 0. -/
#guard encode none == [0]

/-- The 2x2 grey image of `docs/PLAN.md`: the samples 16, 32, 48, 64. -/
def grey2 : Image :=
  { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false,
    palette := [], trns := none, samples := [16, 32, 48, 64] }

/- The 25 bytes `docs/PLAN.md` gives for it. -/
#guard encode (some grey2) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]

/- The same image with a two-byte grey tRNS: the flag 1, the length 2, the bytes 1 and 5. -/
#guard encode (some { grey2 with trns := some [1, 5] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 5, 0, 16, 0, 32, 0, 48, 0, 64]

/-- A two-pixel one-bit palette image. -/
def palette2 : Image :=
  { width := 2, height := 1, bitDepth := 1, colorType := 3, interlaced := false,
    palette := [(255, 0, 0), (0, 255, 0)], trns := none, samples := [0, 1] }

/- Without a tRNS chunk. -/
#guard encode (some palette2) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 0, 0, 0, 0, 1]

/- With a tRNS chunk: one alpha byte, for index 0. -/
#guard encode (some { palette2 with trns := some [128] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 1, 0, 0, 0, 1, 128, 0, 0,
   0, 1]

/- An interlaced 16-bit image: the flag is 1 and a sample is two bytes big-endian. -/
#guard encode (some
    { width := 1, height := 1, bitDepth := 16, colorType := 0, interlaced := true,
      palette := [], trns := none, samples := [0x1234] }) ==
  [1, 0, 0, 0, 1, 0, 0, 0, 1, 16, 0, 1, 0, 0, 0, 0, 0, 0x12, 0x34]

/- A width above 255 takes two of its four bytes. -/
#guard (encode (some { grey2 with width := 0x0102, samples := [] })).take 5 == [1, 0, 0, 1, 2]

/- The four bytes of a number are its low bytes when it does not fit: `2 ^ 32 + 5` is 5. -/
#guard be32 0 == [0, 0, 0, 0]
#guard be32 0x01020304 == [1, 2, 3, 4]
#guard be32 0xFFFFFFFF == [255, 255, 255, 255]
#guard be32 (2 ^ 32 + 5) == [0, 0, 0, 5]
#guard be16 0 == [0, 0]
#guard be16 0xABCD == [0xAB, 0xCD]
#guard be16 (2 ^ 16 + 7) == [0, 7]

/- A palette is its length and its entries; a tRNS chunk is a flag, its length and its bytes. -/
#guard encodePalette [] == [0, 0, 0, 0]
#guard encodePalette [(1, 2, 3), (4, 5, 6)] == [0, 0, 0, 2, 1, 2, 3, 4, 5, 6]
#guard encodeTrns none == [0]
#guard encodeTrns (some []) == [1, 0, 0, 0, 0]
#guard encodeTrns (some [9, 8]) == [1, 0, 0, 0, 2, 9, 8]

/- Every sample takes two bytes, whatever the bit depth: a 1-bit sample is 0 or 1. -/
#guard (encode (some { palette2 with samples := List.replicate 100 1 })).length ==
  1 + 4 + 4 + 3 + (4 + 6) + 1 + 200

/- The images compare field by field. -/
#guard grey2 == { grey2 with samples := [16, 32, 48, 64] }
#guard grey2 != { grey2 with interlaced := true }
#guard grey2 != { grey2 with samples := [16, 32, 48, 65] }

end Png.Test.DecoderOutcome
