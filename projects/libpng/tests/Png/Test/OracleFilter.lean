import Png.Oracle.Filter

/-! Unit tests of `Png.Oracle.Filter`: each routine by hand on rows of one-, two- and
three-byte pixels, the wrap at 256, the Paeth tie order, the choice of the Paeth routine by
`(pixel_depth + 7) >> 3` and the dispatcher's treatment of filter 0 and of 5 and above
(`pngrutil.c:4162-4177`). The expected rows are computed by hand from the C code. -/

namespace Png.Test.OracleFilter

open Png.Oracle.State (RowInfo)
open Png.Oracle.Filter

/-- Eight-bit grey, `n` pixels. -/
def gray (n : Nat) : RowInfo :=
  { width := n.toUInt32, rowbytes := n.toUInt64, colorType := 0, bitDepth := 8, channels := 1,
    pixelDepth := 8 }

/-- Eight-bit RGB, `n` pixels. -/
def rgb (n : Nat) : RowInfo :=
  { width := n.toUInt32, rowbytes := (3 * n).toUInt64, colorType := 2, bitDepth := 8,
    channels := 3, pixelDepth := 24 }

/-- Sixteen-bit grey, `n` pixels: two-byte pixels. -/
def gray16 (n : Nat) : RowInfo :=
  { width := n.toUInt32, rowbytes := (2 * n).toUInt64, colorType := 0, bitDepth := 16,
    channels := 1, pixelDepth := 16 }

/-- One-bit grey, `n` pixels: `pixel_depth` 1, so `bpp` is 1 and the row is `⌈n / 8⌉` bytes. -/
def gray1 (n : Nat) : RowInfo :=
  { width := n.toUInt32, rowbytes := ((n + 7) / 8).toUInt64, colorType := 0, bitDepth := 1,
    channels := 1, pixelDepth := 1 }

/-- Sixteen-bit RGBA: `pixel_depth` 64, `bpp` 8. -/
def rgba16 (n : Nat) : RowInfo :=
  { width := n.toUInt32, rowbytes := (8 * n).toUInt64, colorType := 6, bitDepth := 16,
    channels := 4, pixelDepth := 64 }

/-- A row from a list of bytes. -/
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/- `bpp` is `(pixel_depth + 7) >> 3` (`pngrutil.c:3968`). -/
#guard bytesPerPixel (gray 1) == 1
#guard bytesPerPixel (gray1 8) == 1
#guard bytesPerPixel (gray16 1) == 2
#guard bytesPerPixel (rgb 1) == 3
#guard bytesPerPixel (rgba16 1) == 8
#guard bytesPerPixel { gray 1 with pixelDepth := 255 } == 32

/- Sub: running sums of each channel; the first pixel is unchanged (`pngrutil.c:3962-3978`). -/
#guard (readFilterRowSub (gray 4) (bytes [1, 2, 3, 4]) (bytes [9, 9, 9, 9])).toList == [1, 3, 6, 10]
#guard (readFilterRowSub (rgb 2) (bytes [5, 6, 7, 1, 1, 1]) (bytes [])).toList ==
  [5, 6, 7, 6, 7, 8]
#guard (readFilterRowSub (gray16 3) (bytes [1, 2, 3, 4, 5, 6]) (bytes [])).toList ==
  [1, 2, 4, 6, 9, 12]
#guard (readFilterRowSub (gray 3) (bytes [200, 100, 200]) (bytes [])).toList == [200, 44, 244]

/- Up: the sum with the row above, modulo 256 (`pngrutil.c:3980-3994`). -/
#guard (readFilterRowUp (gray 3) (bytes [1, 2, 3]) (bytes [10, 20, 250])).toList == [11, 22, 253]
#guard (readFilterRowUp (gray 3) (bytes [10, 20, 30]) (bytes [250, 250, 250])).toList ==
  [4, 14, 24]

/- Average: half the row above in the first pixel, then `(left + above) / 2` rounded down
(`pngrutil.c:3996-4021`). -/
#guard (readFilterRowAvg (gray 3) (bytes [2, 2, 2]) (bytes [10, 20, 30])).toList == [7, 15, 24]
#guard (readFilterRowAvg (gray 2) (bytes [1, 1]) (bytes [11, 20])).toList == [6, 14]
#guard (readFilterRowAvg (rgb 2) (bytes [0, 0, 0, 0, 0, 0]) (bytes [2, 4, 6, 8, 10, 12])).toList ==
  [1, 2, 3, 4, 6, 7]
-- the sum `left + above` is an `int`: 255 + 255 does not wrap before the halving
#guard (readFilterRowAvg (gray 2) (bytes [255, 0]) (bytes [255, 255])).toList == [126, 190]

/- Paeth, one-byte pixels (`pngrutil.c:4023-4072`). The first byte is the sum with the one above;
then, with left `a`, above `b`, upper left `c`. Row 2: a = 11, b = 20, c = 10: p = 10, pa = 10,
pb = 1, pc = 11, so the one above, 20, and 1 + 20 = 21 (checked against a direct transcription
of `png-3.md §9.4`'s Paeth predictor). -/
#guard (readFilterRowPaeth1byte (gray 2) (bytes [1, 1]) (bytes [10, 20])).toList == [11, 21]
-- `pb < pa` picks `b` (above), and a tie keeps `a` (`pngrutil.c:4059-4063`)
#guard (readFilterRowPaeth1byte (gray 2) (bytes [0, 0]) (bytes [0, 5])).toList == [0, 5]
#guard (readFilterRowPaeth1byte (gray 2) (bytes [0, 0]) (bytes [10, 10])).toList == [10, 10]
-- the carried left neighbour wraps at 256
#guard (readFilterRowPaeth1byte (gray 3) (bytes [250, 10, 0]) (bytes [10, 0, 0])).toList ==
  [4, 10, 10]
#guard (readFilterRowPaeth1byte (gray1 16) (bytes [3, 4]) (bytes [1, 1])).toList == [4, 8]

/- Paeth, multi-byte pixels: the first pixel adds the row above, then each byte uses the byte
`bpp` before it (`pngrutil.c:4074-4123`). -/
#guard (readFilterRowPaethMultibyte (rgb 2) (bytes [1, 2, 3, 1, 1, 1])
  (bytes [1, 2, 3, 4, 5, 6])).toList == [2, 4, 6, 5, 6, 7]
#guard (readFilterRowPaethMultibyte (gray16 3) (bytes [1, 1, 1, 1, 1, 1])
  (bytes [0, 0, 0, 0, 0, 0])).toList == [1, 1, 2, 2, 3, 3]
#guard (readFilterRowPaethMultibyte (rgba16 2) (bytes (List.replicate 16 1))
  (bytes (List.replicate 16 0))).toList == [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2]

/- On one-byte pixels the two Paeth routines agree, on a few rows. -/
#guard Id.run do
  let rows : List (List UInt8) := [[1, 2, 3, 4, 5], [255, 255, 0, 7, 128], [0, 0, 0, 0, 0],
    [9, 200, 31, 250, 17]]
  let prior : List (List UInt8) := [[0, 0, 0, 0, 0], [10, 20, 30, 40, 50], [255, 1, 255, 1, 255],
    [128, 64, 32, 16, 8]]
  let mut ok := true
  for r in rows do
    for p in prior do
      ok := ok && (readFilterRowPaeth1byte (gray 5) (bytes r) (bytes p)).toList ==
        (readFilterRowPaethMultibyte (gray 5) (bytes r) (bytes p)).toList
  return ok

/- `png_init_filter_functions` chooses by `(pixel_depth + 7) >> 3 == 1` (`pngrutil.c:4142-4147`):
the table has the four routines. -/
#guard (initFilterFunctions 8).size == 4
#guard (initFilterFunctions 1).size == 4

/- The dispatcher: filter 1 to 4 pick the routines, 0 and 5 and above change nothing
(`pngrutil.c:4170-4176`). -/
#guard (readFilterRow (gray 3) (bytes [1, 1, 1]) (bytes [0, 0, 0]) 1).toList == [1, 2, 3]
#guard (readFilterRow (gray 3) (bytes [10, 20, 30]) (bytes [1, 2, 3]) 2).toList == [11, 22, 33]
#guard (readFilterRow (gray 2) (bytes [2, 2]) (bytes [10, 20]) 3).toList == [7, 15]
#guard (readFilterRow (gray 2) (bytes [1, 1]) (bytes [10, 20]) 4).toList == [11, 21]
#guard (readFilterRow (rgb 2) (bytes [1, 1, 1, 1, 1, 1]) (bytes [1, 2, 3, 4, 5, 6]) 4).toList ==
  [2, 3, 4, 5, 6, 7]
#guard (readFilterRow (gray 2) (bytes [7, 8]) (bytes [1, 2]) 0).toList == [7, 8]
#guard (readFilterRow (gray 2) (bytes [7, 8]) (bytes [1, 2]) 5).toList == [7, 8]
#guard (readFilterRow (gray 2) (bytes [7, 8]) (bytes [1, 2]) 255).toList == [7, 8]

/- The result has the size of the input row, also for a row shorter than `rowbytes`
(where the C code is undefined). -/
#guard (readFilterRow (gray 8) (bytes [1, 2, 3]) (bytes [1]) 3).size == 3
#guard (readFilterRow (gray 8) (bytes [1, 2, 3]) (bytes [1]) 4).size == 3
#guard (readFilterRow (rgb 8) (bytes [1, 2, 3]) (bytes [1]) 4).size == 3

end Png.Test.OracleFilter
