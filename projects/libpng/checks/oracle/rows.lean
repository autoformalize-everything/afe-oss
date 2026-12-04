import Png.Oracle.Rows
import Png.Oracle.Buffer
import Png.Oracle.Chunk
import Png.Oracle.Ihdr

/-!
What task `libpng/oracle/rows` provides: setting up the row machinery when the application starts reading
the image (`png_read_start_row`, `png_inflate_claim`), the row loop's bookkeeping (`png_read_push_finish_row`),
what happens to a decoded row (`png_push_process_row`: unfilter, remember, optionally expand, call back) and the
callbacks of the reference application (`png_push_have_info`, `_have_row`, `_have_end`).

The examples start from the state after an IHDR chunk, which `afterIhdr` reaches with `restoreBuffer`,
`readChunkHeader` and `handleIHDR`, the work of `libpng/oracle/buffer`, `chunk` and `ihdr` (dependencies of this
task). This file imports those modules itself, so `Png.Oracle.Rows` has no need to.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.Interlace
open Png.Oracle.Rows

#check (startReadImage : M stored Unit)
#check (readStartRow : M stored Unit)
#check (inflateClaim : UInt32 → M stored UInt8)
#check (zlibInflate : M stored Png.Oracle.Zlib.Code)
#check (readPushFinishRow : M stored Unit)
#check (pushProcessRow : M stored Unit)
#check (pushHaveInfo : M stored Unit)
#check (pushHaveRow : Option ByteArray → M stored Unit)
#check (pushHaveEnd : M stored Unit)

def ihdr22 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 87, 221, 82, 248]
def ihdr33 : List UInt8 :=
  [0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 3, 0, 0, 0, 3, 8, 0, 0, 0, 1, 4, 68, 218, 245]

/- A read struct after its IHDR chunk, in a state to start reading rows. -/
def afterIhdr (bytes : List UInt8) (ilace : Bool := false) : PngStruct stored :=
  (run (do
      restoreBuffer ⟨bytes.toArray⟩
      let n ← readChunkHeader
      let _ ← handleIHDR n
      if ilace then discard setInterlaceHandling) (PngStruct.init stored {})).2

def started (bytes : List UInt8) (ilace : Bool := false) : Except Failure Unit × PngStruct stored :=
  run startReadImage (afterIhdr bytes ilace)

/- A plain image: one pass of `height` rows of `width` pixels; the zlib stream is claimed for IDAT. -/
#guard (started ihdr22).1.toOption == some ()
#guard (started ihdr22).2.iwidth == 2 && (started ihdr22).2.numRows == 2
#guard (started ihdr22).2.flags &&& Flag.rowInit != 0
#guard (started ihdr22).2.zowner == Name.IDAT

/- An interlaced image read pass by pass starts with pass 0, `ceil(3/8)` columns and rows; with interlace handling
the reader hands out every row of the image, so `num_rows` is the height (`pngrutil.c:4423-4441`). -/
#guard (started ihdr33).2.iwidth == 1 && (started ihdr33).2.numRows == 1
#guard (started ihdr33 true).2.iwidth == 1 && (started ihdr33 true).2.numRows == 3

/- The application may start the image once (`pngread.c:202-217`). -/
#guard (run (do startReadImage; startReadImage : M stored Unit) (afterIhdr ihdr22)).2.events ==
  #[Event.error "png_start_read_image/png_read_update_info: duplicate call"]

/- `png_read_push_finish_row` after pass 0 of a 3x3 interlaced image: passes 1 and 2 are empty at this size,
so the next row is pass 3 (`pngpread.c:838-881`; the C trace is `R 0 0, R 0 3`). -/
def afterFirst : PngStruct stored :=
  (run (do startReadImage; readPushFinishRow : M stored Unit) (afterIhdr ihdr33)).2

#guard afterFirst.pass == 3 && afterFirst.rowNumber == 0
#guard afterFirst.iwidth == 1 && afterFirst.numRows == 1

/- The callbacks of the reference application: they are events. -/
#guard (run (pushHaveRow (some ⟨#[16, 32, 7, 7]⟩) : M stored Unit) (started ihdr22).2).2.events ==
  #[Event.row 0 0 (some #[16, 32])]
#guard (run (pushHaveRow none : M stored Unit) (started ihdr22).2).2.events == #[Event.row 0 0 none]
#guard (run (pushHaveInfo : M stored Unit) (afterIhdr ihdr22)).2.events == #[Event.info 2 2 8 0 0]
#guard (run (pushHaveInfo : M stored Unit) (afterIhdr ihdr22)).2.flags &&& Flag.rowInit != 0
