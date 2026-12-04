import Png.Spec.Adam7

/-! What task `libpng/spec/adam7` provides. -/

open Png.Spec.Adam7

#check (passParams : Nat → Nat × Nat × Nat × Nat)
#check (passWidth : Nat → Nat → Nat)
#check (passHeight : Nat → Nat → Nat)
#check (position : Nat → Nat → Nat → Nat × Nat)
#check @deinterlace

#guard (List.range 7).map passParams ==
  [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
#guard (List.range 7).map (passWidth 1) == [1, 0, 1, 0, 1, 0, 1]
#guard (List.range 7).map (passHeight 1) == [1, 1, 0, 1, 0, 1, 0]
#guard (List.range 7).map (passWidth 3) == [1, 0, 1, 1, 2, 1, 3]
#guard (List.range 7).map (passHeight 3) == [1, 1, 0, 1, 1, 2, 1]
#guard (List.range 7).map (passWidth 8) == [1, 1, 2, 2, 4, 4, 8]
#guard (List.range 7).map (passHeight 8) == [1, 1, 1, 2, 2, 4, 4]
#guard position 3 0 0 == (2, 0)
#guard position 4 1 0 == (2, 2)
#guard position 5 0 1 == (1, 2)
#guard position 6 2 0 == (2, 1)
#guard (deinterlace 3 3 [[[1]], [], [], [[2]], [[3, 4]], [[5], [6]], [[7, 8, 9]]] : List (List Nat)) ==
  [[1, 5, 2], [7, 8, 9], [3, 6, 4]]
#guard (deinterlace 1 1 [[[7]], [], [], [], [], [], []] : List (List Nat)) == [[7]]
#guard (deinterlace 0 0 [] : List (List Nat)) == []
/- Every position of an 8x8 image is the position of exactly one pixel of one pass. -/
#guard ((List.range 7).flatMap fun p => (List.range (passHeight 8 p)).flatMap fun j =>
    (List.range (passWidth 8 p)).map fun i => position p i j).mergeSort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) ==
  ((List.range 8).flatMap fun y => (List.range 8).map fun x => (x, y)).mergeSort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
