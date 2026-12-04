import Png.Spec.Outcome

/-! What task `libpng/spec/outcome` provides: the decoded image and its canonical encoding. -/

open Png.Spec.Outcome

#check @Image
#check (encode : Option Image → List UInt8)

#guard encode none == [0]

/-- The 2x2 grey image of `docs/PLAN.md`: the samples 16, 32, 48, 64. -/
def grey2 : Image :=
  { width := 2, height := 2, bitDepth := 8, colorType := 0, interlaced := false,
    palette := [], trns := none, samples := [16, 32, 48, 64] }

#guard encode (some grey2) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64]

#guard encode (some { grey2 with trns := some [1, 5] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 5, 0, 16, 0, 32, 0, 48, 0, 64]

/- A two-pixel one-bit palette image. -/
#guard encode (some
    { width := 2, height := 1, bitDepth := 1, colorType := 3, interlaced := false,
      palette := [(255, 0, 0), (0, 255, 0)], trns := none, samples := [0, 1] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 0, 0, 0, 0, 1]

/- The same palette image with a tRNS chunk: one alpha byte, for index 0. -/
#guard encode (some
    { width := 2, height := 1, bitDepth := 1, colorType := 3, interlaced := false,
      palette := [(255, 0, 0), (0, 255, 0)], trns := some [128], samples := [0, 1] }) ==
  [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 1, 0, 0, 0, 1, 128, 0, 0,
   0, 1]
