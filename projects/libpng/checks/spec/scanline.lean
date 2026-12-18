import Png.Spec.Scanline

/-! What task `libpng/spec/scanline` provides. -/

open Png.Spec Png.Spec.Header Png.Spec.Scanline

#check (passSizes : Header → List (Nat × Nat))
#check (rowSizes : Header → List Nat)
#check (dataSize : Header → Nat)
#check (unpackRow : Nat → Nat → List UInt8 → List Nat)

def grey3 : Header :=
  { width := 3, height := 3, bitDepth := 8, colorType := 0, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }

#guard passSizes { grey3 with width := 2, height := 2 } == [(2, 2)]
#guard dataSize { grey3 with width := 2, height := 2 } == 6
#guard passSizes { grey3 with interlaceMethod := 1 } == [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1)]
#guard dataSize { grey3 with interlaceMethod := 1 } == 15
#guard rowSizes { grey3 with width := 2, height := 2 } == [3, 3]
#guard rowSizes { grey3 with interlaceMethod := 1 } == [2, 2, 3, 2, 2, 4]
#guard passSizes { grey3 with width := 1, height := 1, interlaceMethod := 1 } == [(1, 1)]
#guard dataSize { grey3 with width := 5, height := 1, bitDepth := 1, interlaceMethod := 0 } == 2
#guard dataSize { grey3 with colorType := 6, bitDepth := 16, width := 2, height := 1 } == 17
#guard unpackRow 1 3 [0b10100000] == [1, 0, 1]
#guard unpackRow 2 4 [0b11100100] == [3, 2, 1, 0]
#guard unpackRow 4 2 [0x1F] == [1, 15]
#guard unpackRow 8 2 [7, 9] == [7, 9]
#guard unpackRow 16 1 [0x01, 0x02] == [258]
#guard unpackRow 1 9 [0xFF, 0x80] == [1, 1, 1, 1, 1, 1, 1, 1, 1]
