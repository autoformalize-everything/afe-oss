import Png.Oracle.Interlace

/-!
What task `libpng/oracle/interlace` provides: the part of the progressive reader that spreads an Adam7 pass
row over the full width when the application asked for interlace handling (`png_set_interlace_handling`):
`png_do_read_interlace`, and the tables it uses. Each pixel of the pass row is repeated `png_pass_inc[pass]`
times, in place, from the right; `png_progressive_combine_row` (the application's call) later puts the
pixels where they belong.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State
open Png.Oracle.Interlace

#check (passStart : Array UInt8)
#check (passInc : Array UInt8)
#check (passYStart : Array UInt8)
#check (passYInc : Array UInt8)
#check (doReadInterlace : RowInfo → ByteArray → UInt8 → UInt32 → RowInfo × ByteArray)
#check (setInterlaceHandling : M stored UInt8)

#guard passStart == #[0, 4, 0, 2, 0, 1, 0] && passInc == #[8, 8, 4, 4, 2, 2, 1]
#guard passYStart == #[0, 0, 4, 0, 2, 0, 1] && passYInc == #[8, 8, 8, 4, 4, 2, 2]

def gray8 (w : UInt32) : RowInfo :=
  { width := w, rowbytes := w.toUInt64, colorType := 0, bitDepth := 8, channels := 1, pixelDepth := 8 }

/- One pixel of pass 0 becomes eight; the buffer is the reader's, bigger than the row, and what is
behind the row is left alone (`png_do_read_interlace` changes `row_info` to the new width). -/
#guard (doReadInterlace (gray8 1) ⟨#[5, 9, 9, 9, 9, 9, 9, 9, 9]⟩ 0 0).2.toList ==
  [5, 5, 5, 5, 5, 5, 5, 5, 9]
#guard (doReadInterlace (gray8 1) ⟨#[5, 9, 9, 9, 9, 9, 9, 9, 9]⟩ 0 0).1.width == 8
#guard (doReadInterlace (gray8 1) ⟨#[5, 9, 9, 9, 9, 9, 9, 9, 9]⟩ 0 0).1.rowbytes == 8

/- Pass 4 repeats each pixel twice. -/
#guard (doReadInterlace (gray8 2) ⟨#[7, 8, 0, 0]⟩ 4 0).2.toList == [7, 7, 8, 8]

/- One-bit pixels: two pixels (1, 0) of pass 2 (four copies each) become the byte 0xF0. -/
def bits1 : RowInfo :=
  { width := 2, rowbytes := 1, colorType := 0, bitDepth := 1, channels := 1, pixelDepth := 1 }
#guard (doReadInterlace bits1 ⟨#[0x80, 0]⟩ 2 0).2.toList == [0xF0, 0]
#guard (doReadInterlace bits1 ⟨#[0x80, 0]⟩ 2 0).1.width == 8

/- Three-byte pixels. -/
def rgb8 : RowInfo :=
  { width := 1, rowbytes := 3, colorType := 2, bitDepth := 8, channels := 3, pixelDepth := 24 }
def rgbBuffer : ByteArray := ⟨#[1, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
#guard ((doReadInterlace rgb8 rgbBuffer 0 0).2.toList.take 9) == [1, 2, 3, 1, 2, 3, 1, 2, 3]
#guard (doReadInterlace rgb8 rgbBuffer 0 0).1.width == 8 && (doReadInterlace rgb8 rgbBuffer 0 0).1.rowbytes == 24

/- `png_set_interlace_handling` (`pngtrans.c:126-138`) sets `PNG_INTERLACE` in `transformations` for an
interlaced image and says how many passes there are (7), else 1 and nothing. -/
def withHeader (il : UInt8) : PngStruct stored :=
  { PngStruct.init stored {} with interlaced := il }
#guard (run setInterlaceHandling (withHeader 1)).1.toOption == some 7
#guard (run setInterlaceHandling (withHeader 1)).2.transformations &&& Transformation.interlace != 0
#guard (run setInterlaceHandling (withHeader 0)).1.toOption == some 1
#guard (run setInterlaceHandling (withHeader 0)).2.transformations == 0
