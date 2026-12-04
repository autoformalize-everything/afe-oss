import Png.Decoder.Adam7
import Png.Decoder.Scanline

/-! What task `libpng/decoder/adam7` provides. -/

open Png.Decoder.Adam7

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

open Png.Decoder.Header Png.Decoder.Scanline

#check (passSizes : Header → List (Nat × Nat))
#check (dataSize : Header → Nat)
#check (unpackRow : Nat → Nat → List UInt8 → List Nat)

def grey3 : Header :=
  { width := 3, height := 3, bitDepth := 8, colorType := 0, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }

#guard passSizes { grey3 with width := 2, height := 2 } == [(2, 2)]
#guard dataSize { grey3 with width := 2, height := 2 } == 6
#guard passSizes { grey3 with interlaceMethod := 1 } == [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1)]
#guard dataSize { grey3 with interlaceMethod := 1 } == 15
#guard passSizes { grey3 with width := 1, height := 1, interlaceMethod := 1 } == [(1, 1)]
#guard dataSize { grey3 with width := 5, height := 1, bitDepth := 1, interlaceMethod := 0 } == 2
#guard dataSize { grey3 with colorType := 6, bitDepth := 16, width := 2, height := 1 } == 17
#guard unpackRow 1 3 [0b10100000] == [1, 0, 1]
#guard unpackRow 2 4 [0b11100100] == [3, 2, 1, 0]
#guard unpackRow 4 2 [0x1F] == [1, 15]
#guard unpackRow 8 2 [7, 9] == [7, 9]
#guard unpackRow 16 1 [0x01, 0x02] == [258]
#guard unpackRow 1 9 [0xFF, 0x80] == [1, 1, 1, 1, 1, 1, 1, 1, 1]
