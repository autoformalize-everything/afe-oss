import Png.Spec.Adam7

/-!
Unit tests of `Png.Spec.Adam7`: the pass parameters, the pass sizes of 1x1, 3x3, 8x8 and other
small images, that the reduced images of a 3x3 and of an 8x8 image cover every position exactly
once, and images put back together from their passes.
-/

open Png.Spec.Adam7

namespace Png.Test.SpecAdam7

-- The pass parameters, the standard's passes 1 to 7 (`png-3.md §8.1`), and none beyond.
#guard (List.range 7).map passParams ==
  [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
#guard passWidth 100 7 == 0 && passHeight 100 7 == 0

-- Pass sizes of a 1x1 image: only pass 0 has a pixel.
#guard (List.range 7).map (passWidth 1) == [1, 0, 1, 0, 1, 0, 1]
#guard (List.range 7).map (passHeight 1) == [1, 1, 0, 1, 0, 1, 0]
-- Pass sizes of a 3x3 image: pass 1 has no column and pass 2 no row.
#guard (List.range 7).map (passWidth 3) == [1, 0, 1, 1, 2, 1, 3]
#guard (List.range 7).map (passHeight 3) == [1, 1, 0, 1, 1, 2, 1]
-- Pass sizes of an 8x8 image: one tile of the pattern.
#guard (List.range 7).map (passWidth 8) == [1, 1, 2, 2, 4, 4, 8]
#guard (List.range 7).map (passHeight 8) == [1, 1, 1, 2, 2, 4, 4]
-- An image of 5 columns and rows has a pixel in every pass, one of 4 has none in passes 1, 2.
#guard (List.range 7).all fun p => passWidth 5 p * passHeight 5 p > 0
#guard (List.range 7).map (fun p => passWidth 4 p * passHeight 4 p) == [1, 0, 0, 1, 2, 4, 8]
-- The third pass of a 16x16 image is two scanlines of four pixels (`png-3.md §8.1`).
#guard (passWidth 16 2, passHeight 16 2) == (4, 2)

-- Positions in the whole image.
#guard position 0 1 1 == (8, 8)
#guard position 1 2 0 == (20, 0)
#guard position 3 0 0 == (2, 0)
#guard position 4 1 0 == (2, 2)
#guard position 5 0 1 == (1, 2)
#guard position 6 2 0 == (2, 1)

/-- The positions of the pixels of the seven reduced images of a `w` by `h` image, sorted. -/
def coveredPositions (w h : Nat) : List (Nat × Nat) :=
  ((List.range 7).flatMap fun p => (List.range (passHeight h p)).flatMap fun j =>
    (List.range (passWidth w p)).map fun i => position p i j).mergeSort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

/-- Every position of a `w` by `h` image, sorted the same way. -/
def allPositions (w h : Nat) : List (Nat × Nat) :=
  ((List.range h).flatMap fun y => (List.range w).map fun x => (x, y)).mergeSort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

-- The reduced images of a 3x3 and of an 8x8 image cover every position exactly once.
#guard coveredPositions 3 3 == allPositions 3 3
#guard coveredPositions 8 8 == allPositions 8 8
-- So do those of other small images, empty ones included.
#guard (List.range 11).all fun w => (List.range 11).all fun h =>
  coveredPositions w h == allPositions w h
-- Each pixel of a pass lies where the pattern puts that pass.
#guard (List.range 7).all fun p => (List.range 8).all fun i => (List.range 8).all fun j =>
  passOf (position p i j).1 (position p i j).2 == p

-- A 3x3 image put back together, and the 1x1 and empty ones.
#guard (deinterlace 3 3 [[[1]], [], [], [[2]], [[3, 4]], [[5], [6]], [[7, 8, 9]]] :
    List (List Nat)) == [[1, 5, 2], [7, 8, 9], [3, 6, 4]]
#guard (deinterlace 1 1 [[[7]], [], [], [], [], [], []] : List (List Nat)) == [[7]]
#guard (deinterlace 0 0 [] : List (List Nat)) == []
-- Missing passes give `default`; surplus pixels are not read.
#guard (deinterlace 2 1 [[[1, 9]]] : List (List Nat)) == [[1, 0]]

/-- The reduced images of the `w` by `h` image whose pixel at `(x, y)` is `x + 100 * y`. -/
def passesOf (w h : Nat) : List (List (List Nat)) :=
  (List.range 7).map fun p => (List.range (passHeight h p)).map fun j =>
    (List.range (passWidth w p)).map fun i => (position p i j).1 + 100 * (position p i j).2

-- Putting the reduced images of an image back together gives the image.
#guard (List.range 10).all fun w => (List.range 10).all fun h =>
  deinterlace w h (passesOf w h) ==
    (List.range h).map fun y => (List.range w).map fun x => x + 100 * y

end Png.Test.SpecAdam7
