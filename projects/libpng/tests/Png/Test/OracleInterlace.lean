import Png.Oracle.Interlace

/-! Unit tests of `Png.Oracle.Interlace`: the tables (`pngpread.c:38-44`), `png_do_read_interlace`
(`pngrutil.c:3719-3959`) at each pixel depth, with and without `PNG_PACKSWAP`, and
`png_set_interlace_handling` (`pngtrans.c:126-138`). -/

namespace Png.Test.OracleInterlace

open Png.Oracle.Zlib (stored)
open Png.Oracle.State
open Png.Oracle.Interlace

/-- A row of grey pixels of the given depth and width. -/
def gray (depth : UInt8) (w : UInt32) (rowbytes : UInt64) : RowInfo :=
  { width := w, rowbytes := rowbytes, colorType := 0, bitDepth := depth, channels := 1,
    pixelDepth := depth }

/- Two-bit pixels 1, 2, 3 of pass 4 (twice each) are 0b01 01 10 10 | 0b11 11, and the last two
pixels' place in the second byte keeps the low bits (0xA) it had. -/
#guard (doReadInterlace (gray 2 3 1) ⟨#[0b01101100, 0xAA]⟩ 4 0).2.toList == [0x5A, 0xFA]
#guard (doReadInterlace (gray 2 3 1) ⟨#[0b01101100, 0xAA]⟩ 4 0).1.width == 6
#guard (doReadInterlace (gray 2 3 1) ⟨#[0b01101100, 0xAA]⟩ 4 0).1.rowbytes == 2

/- Four-bit pixels 0xA, 0x5 of pass 5 (twice each). -/
#guard (doReadInterlace (gray 4 2 1) ⟨#[0xA5, 0x00, 0x77]⟩ 5 0).2.toList == [0xAA, 0x55, 0x77]
#guard (doReadInterlace (gray 4 2 1) ⟨#[0xA5, 0x00, 0x77]⟩ 5 0).1.rowbytes == 2

/- One-bit pixels 1, 0, 1 of pass 6 (once each): nothing changes. -/
#guard (doReadInterlace (gray 1 3 1) ⟨#[0xA0, 0x33]⟩ 6 0).2.toList == [0xA0, 0x33]
#guard (doReadInterlace (gray 1 3 1) ⟨#[0xA0, 0x33]⟩ 6 0).1.width == 3

/- `PNG_PACKSWAP`: the first pixel of a byte is its low bit. Pixels 1, 0 of pass 2 (four times
each): bits 0-3 set, bits 4-7 clear. -/
#guard (doReadInterlace (gray 1 2 1) ⟨#[0x01, 0]⟩ 2 Transformation.packswap).2.toList ==
  [0x0F, 0]
#guard (doReadInterlace (gray 4 2 1) ⟨#[0x5A, 0, 0]⟩ 5 Transformation.packswap).2.toList ==
  [0xAA, 0x55, 0]
#guard (doReadInterlace (gray 2 1 1) ⟨#[0x03, 0x10]⟩ 4 Transformation.packswap).2.toList ==
  [0x0F, 0x10]

/-- A row of two 16-bit RGBA pixels, eight bytes each. -/
def rgba16 : RowInfo :=
  { width := 2, rowbytes := 16, colorType := 6, bitDepth := 16, channels := 4, pixelDepth := 64 }
/- Eight-byte pixels (64 bits) and 16-bit grey. -/
#guard (doReadInterlace rgba16 ⟨(#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ++
    Array.replicate 16 0 : Array UInt8)⟩ 4 0).2.toList ==
  [1, 2, 3, 4, 5, 6, 7, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    9, 10, 11, 12, 13, 14, 15, 16]
#guard (doReadInterlace (gray 16 2 4) ⟨#[1, 2, 3, 4, 0, 0, 0, 0]⟩ 5 0).2.toList ==
  [1, 2, 1, 2, 3, 4, 3, 4]
#guard (doReadInterlace (gray 16 2 4) ⟨#[1, 2, 3, 4, 0, 0, 0, 0]⟩ 5 0).1.rowbytes == 8

/- An empty row has nothing to expand and is left as it was. -/
#guard (doReadInterlace (gray 8 0 0) ⟨#[7, 7]⟩ 0 0).2.toList == [7, 7]
#guard (doReadInterlace (gray 8 0 0) ⟨#[7, 7]⟩ 0 0).1.width == 0
#guard (doReadInterlace (gray 1 0 0) ⟨#[7, 7]⟩ 0 0).2.toList == [7, 7]

/- Pass 0 of 1-bit pixels over nine pixels crosses a byte of the source and the destination. -/
#guard (doReadInterlace (gray 1 9 2) ⟨#[0x80, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 0).2.toList ==
  [0xFF, 0, 0, 0, 0, 0, 0, 0, 0xFF, 0, 0]
#guard (doReadInterlace (gray 1 9 2) ⟨#[0x80, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 0).1.rowbytes ==
  9

/-- An interlaced image whose reader has `PNG_PACKSWAP` set. -/
def other : PngStruct stored :=
  { PngStruct.init stored {} with interlaced := 1, transformations := Transformation.packswap }
/- `png_set_interlace_handling` leaves the other transformations alone. -/
#guard (run setInterlaceHandling other).2.transformations ==
  (Transformation.packswap ||| Transformation.interlace)
#guard (run setInterlaceHandling other).2.events.size == 0

end Png.Test.OracleInterlace
