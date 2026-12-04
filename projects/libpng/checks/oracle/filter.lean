import Png.Oracle.Filter

/-!
What task `libpng/oracle/filter` provides: libpng's row unfilters, the C versions (no SIMD: the fuzzers
build libpng with the portable filters), on a row without its filter byte. The examples are the same rows as
`checks/spec/filter.lean`, so that all three layers meet on them.
-/

open Png.Oracle.State (RowInfo)
open Png.Oracle.Filter

#check (readFilterRowSub : RowInfo → ByteArray → ByteArray → ByteArray)
#check (readFilterRowUp : RowInfo → ByteArray → ByteArray → ByteArray)
#check (readFilterRowAvg : RowInfo → ByteArray → ByteArray → ByteArray)
#check (readFilterRowPaeth1byte : RowInfo → ByteArray → ByteArray → ByteArray)
#check (readFilterRowPaethMultibyte : RowInfo → ByteArray → ByteArray → ByteArray)
#check (readFilterRow : RowInfo → ByteArray → ByteArray → UInt8 → ByteArray)

def gray3 : RowInfo :=
  { width := 3, rowbytes := 3, colorType := 0, bitDepth := 8, channels := 1, pixelDepth := 8 }
def gray2 : RowInfo :=
  { width := 2, rowbytes := 2, colorType := 0, bitDepth := 8, channels := 1, pixelDepth := 8 }
def rgb2 : RowInfo :=
  { width := 2, rowbytes := 6, colorType := 2, bitDepth := 8, channels := 3, pixelDepth := 24 }

/- `readFilterRow info row prior filter`: `row` and `prior` have no filter byte (`pngpread.c:621-628`
passes `row_buf + 1` and `prev_row + 1`). -/
#guard (readFilterRow gray3 ⟨#[1, 1, 1]⟩ ⟨#[0, 0, 0]⟩ 1).toList == [1, 2, 3]
#guard (readFilterRow gray3 ⟨#[10, 20, 30]⟩ ⟨#[1, 2, 3]⟩ 2).toList == [11, 22, 33]
#guard (readFilterRow gray2 ⟨#[2, 2]⟩ ⟨#[10, 20]⟩ 3).toList == [7, 15]
#guard (readFilterRow gray2 ⟨#[1, 1]⟩ ⟨#[10, 20]⟩ 4).toList == [11, 21]
#guard (readFilterRow rgb2 ⟨#[1, 1, 1, 1, 1, 1]⟩ ⟨#[1, 2, 3, 4, 5, 6]⟩ 4).toList == [2, 3, 4, 5, 6, 7]
#guard (readFilterRow gray2 ⟨#[200, 100]⟩ ⟨#[0, 0]⟩ 1).toList == [200, 44]

/- Filter 0 and a value above 4 do nothing in `png_read_filter_row` (`pngrutil.c:4162-4177`); a caller that
wants the error for 5 and above has to test it itself, as `png_push_process_row` does. -/
#guard (readFilterRow gray2 ⟨#[7, 8]⟩ ⟨#[1, 2]⟩ 0).toList == [7, 8]
#guard (readFilterRow gray2 ⟨#[7, 8]⟩ ⟨#[1, 2]⟩ 5).toList == [7, 8]

/- The two Paeth routines are different code (`pngrutil.c:4023-4123`) and agree on one-byte pixels. -/
#guard (readFilterRowPaeth1byte gray2 ⟨#[1, 1]⟩ ⟨#[10, 20]⟩).toList ==
  (readFilterRowPaethMultibyte gray2 ⟨#[1, 1]⟩ ⟨#[10, 20]⟩).toList
