import Png.Oracle.Outcome

/-! Unit tests of `Png.Oracle.Outcome.encode`: the bytes of an error and of grey and palette images
with and without a tRNS chunk (`docs/PLAN.md`, "How the decoder and the oracle meet"). -/

open Png.Oracle.Outcome

/- An error is the single byte 0. -/
#guard encode none == [0]

/-- The 2x2 grey image of `docs/PLAN.md`: the samples 16, 32, 48, 64. -/
def oracleGrey2 : Image :=
  { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false,
    palette := [], trns := none, samples := [16, 32, 48, 64] }

/- The 25 bytes `docs/PLAN.md` gives for it. -/
#guard encode (some oracleGrey2) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]

/- The same image with a two-byte grey tRNS: the flag 1, the length 2, the bytes 1 and 5. -/
#guard encode (some { oracleGrey2 with trns := some [1, 5] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 5, 0, 16, 0, 32, 0, 48, 0, 64]

/-- A two-pixel one-bit palette image. -/
def oraclePalette2 : Image :=
  { width := 2, height := 1, bitDepth := 1, colorType := 3, interlaced := false,
    palette := [(255, 0, 0), (0, 255, 0)], trns := none, samples := [0, 1] }

/- Without a tRNS chunk. -/
#guard encode (some oraclePalette2) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 0, 0, 0, 0, 1]

/- With a tRNS chunk: one alpha byte, for index 0. -/
#guard encode (some { oraclePalette2 with trns := some [128] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 1, 0, 0, 0, 1, 128, 0, 0,
   0, 1]

/- An interlaced 16-bit image: the flag is 1 and a sample is two bytes big-endian. -/
#guard encode (some
    { width := 1, height := 1, bitDepth := 16, colorType := 0, interlaced := true,
      palette := [], trns := none, samples := [0x1234] }) ==
  [1, 0, 0, 0, 1, 0, 0, 0, 1, 16, 0, 1, 0, 0, 0, 0, 0, 0x12, 0x34]

/- A width above 255 takes two of its four bytes. -/
#guard (encode (some { oracleGrey2 with width := 0x0102, samples := [] })).take 5 == [1, 0, 0, 1, 2]

/- A width of `2 ^ 32 + 1` and a sample of `2 ^ 16 + 3` keep their low bytes. -/
#guard (encode (some { oracleGrey2 with width := 2 ^ 32 + 1, samples := [2 ^ 16 + 3] })).take 5 ==
  [1, 0, 0, 0, 1]
#guard (encode (some { oracleGrey2 with samples := [2 ^ 16 + 3] })).drop 17 == [0, 3]
