import Png.Spec.Scanline

/-!
Unit tests of `Png.Spec.Scanline`: the pass sizes, scanline sizes and data size of a
non-interlaced and an interlaced image, and the samples of a scanline at every bit depth.
-/

open Png.Spec Png.Spec.Scanline

namespace Png.Test.SpecScanline

/-- A 3 by 3, 8-bit greyscale header, without interlacing. -/
private def grey3 : Header :=
  { width := 3, height := 3, bitDepth := 8, colorType := 0, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }

-- A non-interlaced image is one pass of `height` scanlines of `1 + rowBytes` bytes
-- (`png-3.md §7.2`).
#guard passSizes grey3 == [(3, 3)]
#guard rowSizes grey3 == [4, 4, 4]
#guard dataSize grey3 == 12
#guard dataSize { grey3 with colorType := 2, bitDepth := 16 } == 3 * (1 + 18)
-- Scanlines are padded to a byte: 5 pixels of 1 bit take 1 byte, 9 take 2.
#guard rowSizes { grey3 with width := 5, bitDepth := 1 } == [2, 2, 2]
#guard rowSizes { grey3 with width := 9, bitDepth := 1, height := 1 } == [3]
#guard rowSizes { grey3 with width := 3, bitDepth := 4, height := 1 } == [3]

-- A 3 by 3 interlaced image: passes 1 and 2 (standard numbering) are empty (`png-3.md §8.1`).
#guard passSizes { grey3 with interlaceMethod := 1 } == [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1)]
#guard rowSizes { grey3 with interlaceMethod := 1 } == [2, 2, 3, 2, 2, 4]
#guard dataSize { grey3 with interlaceMethod := 1 } == 15
-- An 8 by 8 image has the seven passes of the pattern.
#guard passSizes { grey3 with width := 8, height := 8, interlaceMethod := 1 } ==
  [(1, 1), (1, 1), (2, 1), (2, 2), (4, 2), (4, 4), (8, 4)]
-- The third pass of a 16 by 16 image is two scanlines of four pixels (`png-3.md §8.1`).
#guard (passSizes { grey3 with width := 16, height := 16, interlaceMethod := 1 }).getD 2 (0, 0) ==
  (4, 2)
-- A 1 by 1 image has a single pass.
#guard passSizes { grey3 with width := 1, height := 1, interlaceMethod := 1 } == [(1, 1)]
-- The padding is at the end of each pass's scanline: 5 by 1 pixels of 1 bit, interlaced, have
-- passes of 1, 1, 1 and 2 pixels in the first row, a byte and its filter byte each.
#guard passSizes { grey3 with width := 5, height := 1, bitDepth := 1, interlaceMethod := 1 } ==
  [(1, 1), (1, 1), (1, 1), (2, 1)]
#guard dataSize { grey3 with width := 5, height := 1, bitDepth := 1, interlaceMethod := 1 } == 8
#guard dataSize { grey3 with width := 5, height := 1, bitDepth := 1 } == 2
-- A narrow, tall image: pass 2 (standard numbering) has no column and is left out, though it
-- has a row.
#guard passSizes { grey3 with width := 4, height := 9, interlaceMethod := 1 } ==
  [(1, 2), (1, 1), (1, 3), (2, 2), (2, 5), (4, 4)]

-- Samples at every bit depth, most significant bit first (`png-3.md §7.2`).
#guard unpackRow 1 3 [0b10100000] == [1, 0, 1]
#guard unpackRow 1 8 [0b10110001] == [1, 0, 1, 1, 0, 0, 0, 1]
#guard unpackRow 2 4 [0b11100100] == [3, 2, 1, 0]
#guard unpackRow 4 2 [0x1F] == [1, 15]
#guard unpackRow 4 3 [0xA5, 0x30] == [10, 5, 3]
#guard unpackRow 8 2 [7, 9] == [7, 9]
#guard unpackRow 16 1 [0x01, 0x02] == [258]
#guard unpackRow 16 2 [0xFF, 0xFF, 0x80, 0x00] == [65535, 32768]
-- A scanline crossing a byte boundary, and the padding bits are ignored.
#guard unpackRow 1 9 [0xFF, 0x80] == [1, 1, 1, 1, 1, 1, 1, 1, 1]
#guard unpackRow 1 9 [0xFF, 0x7F] == [1, 1, 1, 1, 1, 1, 1, 1, 0]
#guard unpackRow 2 3 [0b00_01_10_11, 0b11_00_00_00] == [0, 1, 2]
#guard unpackRow 1 3 [0b10111111] == unpackRow 1 3 [0b10100000]
#guard unpackRow 4 1 [0x1F] == [1]
#guard unpackRow 8 0 [7, 9] == []

end Png.Test.SpecScanline
