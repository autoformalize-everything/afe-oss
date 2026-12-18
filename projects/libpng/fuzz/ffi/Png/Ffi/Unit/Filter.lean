import Png.Oracle.Filter
import Png.Ffi.Unit.Bytes

/-!
# The unit harness `filter_diff`, Lean side

`fuzz/unit/filter_diff.c` calls libpng's `png_read_filter_row` (`pngrutil.c:4162-4177`) and this
module's `readRow`, which is `Png.Oracle.Filter.readFilterRow`, on the same filter type, the same
`png_row_info` and the same two rows, and compares the rows that come out. No datastream, CRC or
zlib stands between the fuzzer and the function.

## The call

`png_filter_lean_row params row prev` (`Png.Ffi.Unit.Bytes`) takes `params`, four words: the
filter type (`filter`, the argument of `png_read_filter_row`; 0 and 5 and above do nothing,
`pngrutil.c:4170`), `pixel_depth`, `rowbytes` and `width` of the `png_row_info`; then the `row`
and `prev` byte strings (the row to unfilter and the previous row, neither with a filter byte). It
returns the oracle's row, the size of `row`. `colorType`, `bitDepth` and `channels` of the
`RowInfo` are 0: no filter routine reads them (`pngrutil.c:3963-4122` use `rowbytes` and
`pixel_depth` only).
-/

namespace Png.Ffi.Unit.Filter

open Png.Oracle.State (RowInfo)

/-- The oracle's row: `Png.Oracle.Filter.readFilterRow` for the filter type `filter` and a
`RowInfo` of `width`, `rowbytes` and `pixelDepth` (the rest 0), on `row` and `prev`. -/
def readRow (filter pixelDepth rowbytes width : Nat) (row prev : ByteArray) : ByteArray :=
  let info : RowInfo :=
    { width := width.toUInt32, rowbytes := rowbytes.toUInt64, colorType := 0, bitDepth := 0,
      channels := 0, pixelDepth := pixelDepth.toUInt8 }
  Png.Oracle.Filter.readFilterRow info row prev filter.toUInt8

/-- `readRow` for the four words of `params` (`Bytes.words`; a missing word is 0). -/
def run (params row prev : ByteArray) : ByteArray :=
  let w := Bytes.words params
  readRow (w[0]?.getD 0) (w[1]?.getD 0) (w[2]?.getD 0) (w[3]?.getD 0) row prev

/-- The call of the harness: `run`, exported as `png_filter_lean_row`. -/
@[export png_filter_lean_row]
def exportRow (params row prev : ByteArray) : ByteArray :=
  run params row prev

-- Filters 0 and 5 and above leave the row alone (`pngrutil.c:4170`).
#guard readRow 0 8 3 3 ⟨#[1, 2, 3]⟩ ⟨#[4, 5, 6]⟩ == ⟨#[1, 2, 3]⟩
#guard readRow 5 8 3 3 ⟨#[1, 2, 3]⟩ ⟨#[4, 5, 6]⟩ == ⟨#[1, 2, 3]⟩
-- Sub, one byte per pixel: running sum (`pngrutil.c:3973-3977`).
#guard readRow 1 8 3 3 ⟨#[1, 2, 3]⟩ ⟨#[9, 9, 9]⟩ == ⟨#[1, 3, 6]⟩
-- Up: row plus previous row, modulo 256 (`pngrutil.c:3989-3993`).
#guard readRow 2 8 3 3 ⟨#[1, 2, 255]⟩ ⟨#[4, 5, 6]⟩ == ⟨#[5, 7, 5]⟩
-- Average: the first byte takes half of the one above (`pngrutil.c:4006-4012`), the next half
-- the sum of the one above and the one to its left, rounded down (`pngrutil.c:4014-4020`).
#guard readRow 3 8 2 2 ⟨#[1, 1]⟩ ⟨#[4, 4]⟩ == ⟨#[3, 4]⟩
-- Paeth: with an all-zero previous row it is Sub (`pngrutil.c:4024-4073`).
#guard readRow 4 8 3 3 ⟨#[1, 2, 3]⟩ ⟨#[0, 0, 0]⟩ == ⟨#[1, 3, 6]⟩
-- `run` reads its words in the order of the header comment.
#guard run (Bytes.ofNats #[2, 8, 3, 3]) ⟨#[1, 2, 255]⟩ ⟨#[4, 5, 6]⟩ == ⟨#[5, 7, 5]⟩

end Png.Ffi.Unit.Filter
