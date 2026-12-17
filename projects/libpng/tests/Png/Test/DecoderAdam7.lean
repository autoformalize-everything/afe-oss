import Png.Decoder.Adam7
import Png.Spec.Adam7

/-! Unit tests of `Png.Decoder.Adam7`: the pass parameters and sizes of `png-3.md §8.1`, the
positions of an 8 by 8 image, `deinterlace` on small images, and a cross-check of each function
against `Png.Spec.Adam7` over every small image size. -/

open Png.Decoder.Adam7

#guard (List.range 7).map passParams ==
  [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
#guard passParams 7 == (0, 0, 0, 0)
#guard (List.range 7).map (passWidth 1) == [1, 0, 1, 0, 1, 0, 1]
#guard (List.range 7).map (passHeight 1) == [1, 1, 0, 1, 0, 1, 0]
#guard (List.range 7).map (passWidth 3) == [1, 0, 1, 1, 2, 1, 3]
#guard (List.range 7).map (passHeight 3) == [1, 1, 0, 1, 1, 2, 1]
#guard (List.range 7).map (passWidth 8) == [1, 1, 2, 2, 4, 4, 8]
#guard (List.range 7).map (passHeight 8) == [1, 1, 1, 2, 2, 4, 4]
-- A 16 by 16 image: the third pass is two scanlines of four pixels (`png-3.md §8.1`).
#guard (passWidth 16 2, passHeight 16 2) == (4, 2)
-- There is no pass 7 or above.
#guard passWidth 100 7 == 0 && passHeight 100 7 == 0 && passWidth 100 100 == 0
-- An image of fewer than five columns or rows has an empty pass (`png-3.md §8.1`).
#guard passWidth 4 1 == 0 && passHeight 4 2 == 0

#guard position 0 0 0 == (0, 0)
#guard position 1 0 0 == (4, 0)
#guard position 1 2 0 == (20, 0)
#guard position 3 0 0 == (2, 0)
#guard position 4 1 0 == (2, 2)
#guard position 5 0 1 == (1, 2)
#guard position 6 2 0 == (2, 1)

/-- The positions of the pixels of each pass of a `w` by `h` image. -/
def positions (w h : Nat) : List (Nat × Nat) :=
  (List.range 7).flatMap fun p => (List.range (passHeight h p)).flatMap fun j =>
    (List.range (passWidth w p)).map fun i => position p i j

-- Every position of an image is the position of exactly one pixel of one pass.
#guard (List.range 20).all fun w => (List.range 20).all fun h =>
  (positions w h).mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) ==
    ((List.range h).flatMap fun y => (List.range w).map fun x => (x, y)).mergeSort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))

/-- The reduced images of a `w` by `h` image whose pixel at `(x, y)` is `y * 100 + x`. -/
def reduce (w h : Nat) : List (List (List Nat)) :=
  (List.range 7).map fun p => (List.range (passHeight h p)).map fun j =>
    (List.range (passWidth w p)).map fun i =>
      let (x, y) := position p i j
      y * 100 + x

-- Taking an image apart and putting it back together.
#guard (List.range 20).all fun w => (List.range 20).all fun h =>
  deinterlace w h (reduce w h) ==
    (List.range h).map fun y => (List.range w).map fun x => y * 100 + x

#guard (deinterlace 3 3 [[[1]], [], [], [[2]], [[3, 4]], [[5], [6]], [[7, 8, 9]]] :
    List (List Nat)) == [[1, 5, 2], [7, 8, 9], [3, 6, 4]]
#guard (deinterlace 1 1 [[[7]], [], [], [], [], [], []] : List (List Nat)) == [[7]]
#guard (deinterlace 0 0 [] : List (List Nat)) == []
-- Missing passes, rows and pixels read as `default`; extra ones are ignored.
#guard (deinterlace 3 2 [] : List (List Nat)) == [[0, 0, 0], [0, 0, 0]]
#guard (deinterlace 2 1 [[[1, 9, 9]], [[5]], [[8]]] : List (List Nat)) == [[1, 0]]
#guard (deinterlace 1 1 [[[1], [2]], [], [], [], [], [], [], [[3]]] : List (List Nat)) == [[1]]
#guard (deinterlace 3 0 [[[1]]] : List (List Nat)) == []
#guard (deinterlace 0 2 [[[1]]] : List (List Nat)) == [[], []]

-- The decoder and the spec agree on every size up to 20 by 20, and on pass numbers up to 9.
#guard (List.range 10).all fun p => passParams p == Png.Spec.Adam7.passParams p
#guard (List.range 40).all fun w => (List.range 10).all fun p =>
  passWidth w p == Png.Spec.Adam7.passWidth w p &&
    passHeight w p == Png.Spec.Adam7.passHeight w p
#guard (List.range 10).all fun p => (List.range 5).all fun i => (List.range 5).all fun j =>
  position p i j == Png.Spec.Adam7.position p i j
#guard (List.range 20).all fun w => (List.range 20).all fun h =>
  deinterlace w h (reduce w h) == Png.Spec.Adam7.deinterlace w h (reduce w h)
-- ... also when the passes are too small or too large.
#guard (List.range 12).all fun w => (List.range 12).all fun h =>
  let passes := (reduce (w + 3) (h + 2)).map (·.drop 1) ++ [[[1]]]
  deinterlace w h passes == Png.Spec.Adam7.deinterlace w h passes
#guard (List.range 12).all fun w => (List.range 12).all fun h =>
  let passes := (reduce (w + 3) (h + 2)).map (·.map (·.drop 1))
  deinterlace w h passes == Png.Spec.Adam7.deinterlace w h passes
