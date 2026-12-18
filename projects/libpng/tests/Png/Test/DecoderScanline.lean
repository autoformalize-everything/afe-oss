import Png.Decoder.Scanline

/-! Unit tests of `Png.Decoder.Scanline`: the pass sizes and data size of non-interlaced and
interlaced images at each bit depth and colour type, and `unpackRow` at every bit depth
(`png-3.md §7.2`, `png-3.md §8.1`). -/

open Png.Decoder.Header Png.Decoder.Scanline

/-- A 3 by 3 greyscale image of 8 bits per sample, not interlaced. -/
def grey3 : Header :=
  { width := 3, height := 3, bitDepth := 8, colorType := 0, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }

#guard passSizes { grey3 with width := 2, height := 2 } == [(2, 2)]
#guard dataSize { grey3 with width := 2, height := 2 } == 6
#guard passSizes { grey3 with interlaceMethod := 1 } == [(1, 1), (1, 1), (2, 1), (1, 2), (3, 1)]
#guard dataSize { grey3 with interlaceMethod := 1 } == 15
#guard passSizes { grey3 with width := 1, height := 1, interlaceMethod := 1 } == [(1, 1)]
#guard dataSize { grey3 with width := 1, height := 1, interlaceMethod := 1 } == 2
#guard dataSize { grey3 with width := 5, height := 1, bitDepth := 1, interlaceMethod := 0 } == 2
#guard dataSize { grey3 with colorType := 6, bitDepth := 16, width := 2, height := 1 } == 17
-- 8 by 8, interlaced: the seven passes, each padded to a byte boundary by itself (`png-3.md §8.1`).
#guard passSizes { grey3 with width := 8, height := 8, interlaceMethod := 1 } ==
  [(1, 1), (1, 1), (2, 1), (2, 2), (4, 2), (4, 4), (8, 4)]
#guard dataSize { grey3 with width := 8, height := 8, bitDepth := 1, interlaceMethod := 1 } ==
  1 * 2 + 1 * 2 + 1 * 2 + 2 * 2 + 2 * 2 + 4 * 2 + 4 * 2
-- At 1 bit, a 9 pixel wide row is two bytes, 1 + 2 with its filter byte.
#guard dataSize { grey3 with width := 9, height := 1, bitDepth := 1 } == 3
-- A 9 by 1 image at 1 bit, interlaced: passes 0, 1, 3 and 5 have a pixel row; each row is padded
-- to a byte by itself, so each is a filter byte and one byte (`png-3.md §8.1`).
#guard passSizes { grey3 with width := 9, height := 1, bitDepth := 1, interlaceMethod := 1 } ==
  [(2, 1), (1, 1), (2, 1), (4, 1)]
#guard dataSize { grey3 with width := 9, height := 1, bitDepth := 1, interlaceMethod := 1 } == 8
-- A 7 by 1 image of colour type 3 at 4 bits: three of the passes have a pixel row of one or two
-- bytes, and the last a pixel row of 3 pixels, 12 bits, 2 bytes.
/-- A 7 by 1 indexed image of 4 bits per index, interlaced. -/
def indexed7 : Header :=
  { grey3 with width := 7, height := 1, colorType := 3, bitDepth := 4, interlaceMethod := 1 }

#guard passSizes indexed7 == [(1, 1), (1, 1), (2, 1), (3, 1)]
#guard dataSize indexed7 == 2 + 2 + 2 + 3
-- A large image: the sizes are numbers, not data.
/-- A 1000000 by 1000000 image of colour type 6 and 16 bits per sample. -/
def huge : Header :=
  { grey3 with width := 1000000, height := 1000000, colorType := 6, bitDepth := 16 }

#guard dataSize huge == 1000000 * (1 + 8000000)

#guard unpackRow 1 3 [0b10100000] == [1, 0, 1]
#guard unpackRow 2 4 [0b11100100] == [3, 2, 1, 0]
#guard unpackRow 4 2 [0x1F] == [1, 15]
#guard unpackRow 8 2 [7, 9] == [7, 9]
#guard unpackRow 16 1 [0x01, 0x02] == [258]
#guard unpackRow 1 9 [0xFF, 0x80] == [1, 1, 1, 1, 1, 1, 1, 1, 1]
-- The padding bits are never read.
#guard unpackRow 1 3 [0b10111111] == [1, 0, 1]
#guard unpackRow 2 3 [0b11100111] == [3, 2, 1]
#guard unpackRow 4 1 [0x5F] == [5]
#guard unpackRow 8 1 [7, 9] == [7]
#guard unpackRow 16 2 [0xFF, 0xFE, 0x00, 0x01, 0x55] == [0xFFFE, 1]
#guard unpackRow 1 0 [0xFF] == []
#guard unpackRow 8 0 [] == []
-- Every pattern of a byte at the depths 1, 2 and 4.
#guard (List.range 256).all fun b =>
  unpackRow 1 8 [b.toUInt8] == (List.range 8).map fun i => b / 2 ^ (7 - i) % 2
#guard (List.range 256).all fun b =>
  unpackRow 2 4 [b.toUInt8] == (List.range 4).map fun i => b / 4 ^ (3 - i) % 4
#guard (List.range 256).all fun b =>
  unpackRow 4 2 [b.toUInt8] == [b / 16, b % 16]
-- A row that is too short reads as zeros; a depth no header has reads as `Png.Spec.Scanline` does.
#guard unpackRow 8 3 [5] == [5, 0, 0]
#guard unpackRow 1 10 [0xFF] == [1, 1, 1, 1, 1, 1, 1, 1, 0, 0]
#guard unpackRow 16 2 [1, 2, 3] == [258, 768]
#guard unpackRow 16 1 [] == [0]
#guard unpackRow 3 2 [0b10101100] == [0b101, 0b011]
#guard unpackRow 0 2 [0xFF] == [0, 0]
#guard unpackRow 12 2 [1, 2] == [1, 2]
#guard unpackRow 20 1 [1, 2] == [258]
-- An interlace method other than 0 and 1 is one pass, as in `Png.Spec.Scanline`.
#guard passSizes { grey3 with interlaceMethod := 2 } == [(3, 3)]
