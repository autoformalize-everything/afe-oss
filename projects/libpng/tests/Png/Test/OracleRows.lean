import Png.Oracle.Rows

/-! Unit tests of `Png.Oracle.Rows`: `png_start_read_image` and `png_read_start_row`
(`pngread.c:202-217`, `pngrutil.c:4412-4688`), `png_inflate_claim` and `png_zlib_inflate`
(`pngrutil.c:425-545`), `png_read_push_finish_row` and `png_push_process_row`
(`pngpread.c:608-881`) and the callbacks of the reference application. The read structs are built
by hand from the fields `png_handle_IHDR` stores (`pngrutil.c:933-967`), so that no chunk needs a
CRC; the expected values are computed by hand from the C code. -/

namespace Png.Test.OracleRows

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Rows

/-- A read struct as `png_handle_IHDR` leaves it, for an image of `w` by `h` pixels of the given
depth and colour type with `channels` channels: `pixel_depth` and `rowbytes` as `pngrutil.c:966-967`
computes them. -/
def header (w h : UInt32) (bitDepth colorType channels interlaced : UInt8)
    (cfg : Config := {}) : PngStruct stored :=
  let pixelDepth := bitDepth * channels
  { PngStruct.init stored cfg with
    width := w, height := h, bitDepth := bitDepth, colorType := colorType, channels := channels,
    interlaced := interlaced, pixelDepth := pixelDepth,
    rowbytes := if pixelDepth ≥ 8 then w.toUInt64 * (pixelDepth >>> 3).toUInt64
      else (w.toUInt64 * pixelDepth.toUInt64 + 7) >>> 3
    infoWidth := w, infoHeight := h, infoBitDepth := bitDepth, infoColorType := colorType,
    infoInterlaceType := interlaced }

/-- The read struct of a grey 8-bit image, with `PNG_INTERLACE` set if `ilace`. -/
def gray8 (w h : UInt32) (interlaced : UInt8) (ilace : Bool := false) : PngStruct stored :=
  let s := header w h 8 0 1 interlaced
  if ilace then { s with transformations := Transformation.interlace } else s

/-- `png_start_read_image` run on `s`. -/
def started (s : PngStruct stored) : Except Failure Unit × PngStruct stored :=
  run startReadImage s

/- `png_read_start_row`: the first pass, the sizes (`row_bytes + 48`, where `row_bytes` is the width
aligned to 8, plus one byte and one pixel: `8 + 1 + 1`), the maximum pixel depth, `prev_row` and the
flags (`pngrutil.c:4423-4441`, `pngrutil.c:4596-4601`, `pngrutil.c:4608-4687`). -/
#guard (started (gray8 2 2 0)).1.toOption == some ()
#guard (started (gray8 2 2 0)).2.iwidth == 2 && (started (gray8 2 2 0)).2.numRows == 2
#guard (started (gray8 2 2 0)).2.rowBuf.size == 58 && (started (gray8 2 2 0)).2.prevRow.size == 58
#guard (started (gray8 2 2 0)).2.maximumPixelDepth == 8
#guard (started (gray8 2 2 0)).2.transformedPixelDepth == 0
#guard (started (gray8 2 2 0)).2.rowBuf.toList.all (· == 0)
#guard (started (gray8 2 2 0)).2.flags &&& Flag.rowInit != 0
#guard (started (gray8 2 2 0)).2.zowner == Name.IDAT
#guard (started (gray8 2 2 0)).2.flags &&& Flag.zstreamInitialized != 0
#guard (started (gray8 2 2 0)).2.zstreamStart == 1
#guard (started (gray8 2 2 0)).2.events.size == 0

/- Sixteen-bit RGBA, 9 pixels wide: the width aligned to 8 is 16: `16 * 8 + 1 + 8` bytes and 48. -/
#guard (started (header 9 1 16 6 4 0)).2.rowBuf.size == 16 * 8 + 1 + 8 + 48
#guard (started (header 9 1 16 6 4 0)).2.maximumPixelDepth == 64
/- One-bit grey, 9 pixels wide: `16 / 8 + 1 + 1` bytes, plus 48. -/
#guard (started (header 9 1 1 0 1 0)).2.rowBuf.size == 2 + 1 + 1 + 48

/- Interlaced: the first pass has `ceil(h / 8)` rows (`pngrutil.c:4426-4429`) of `ceil(w / 8)`
pixels,
or every row of the image with `PNG_INTERLACE` (`pngrutil.c:4430`). -/
#guard (started (gray8 20 17 1)).2.numRows == 3 && (started (gray8 20 17 1)).2.iwidth == 3
#guard (started (gray8 20 17 1 true)).2.numRows == 17
#guard (started (gray8 20 17 1 true)).2.iwidth == 3

/- The second call is `png_app_error` (`pngread.c:213-215`): an error, or a warning when the
application errors are warnings (`png_set_benign_errors`, `pngset.c:1925-1943`). -/
#guard (run (do startReadImage; startReadImage : M stored Unit) (gray8 2 2 0)).2.events ==
  #[Event.error "png_start_read_image/png_read_update_info: duplicate call"]
#guard (run (do startReadImage; startReadImage : M stored Unit) (gray8 2 2 0)).1.toOption == none
#guard (run (do startReadImage; startReadImage : M stored Unit)
    { gray8 2 2 0 with flags := Flag.appErrorsWarn }).2.events ==
  #[Event.warning "png_start_read_image/png_read_update_info: duplicate call"]

/- `png_inflate_claim` (`pngrutil.c:425-521`): the owner is set and the stream created; a stream
that has an owner gives the release build's warning, with the chunk's name in front, and the
new owner takes it. -/
#guard (run (inflateClaim Name.IDAT : M stored UInt8) (gray8 2 2 0)).1.toOption == some 0
#guard (run (inflateClaim Name.IDAT : M stored UInt8) (gray8 2 2 0)).2.events.size == 0
#guard (run (inflateClaim Name.IDAT : M stored UInt8)
    { gray8 2 2 0 with zowner := Name.PLTE, chunkName := Name.IDAT }).2.events ==
  #[Event.warning "IDAT: PLTE using zstream"]
#guard (run (inflateClaim Name.IDAT : M stored UInt8)
    { gray8 2 2 0 with zowner := Name.PLTE, chunkName := Name.IDAT }).2.zowner == Name.IDAT
#guard (run (inflateClaim Name.IDAT : M stored UInt8)
    { gray8 2 2 0 with availIn := 5, availOut := 6, zstreamStart := 0 }).2.availIn == 0
#guard (run (inflateClaim Name.IDAT : M stored UInt8)
    { gray8 2 2 0 with availIn := 5, availOut := 6, zstreamStart := 0 }).2.zstreamStart == 1

/-- The zlib stream of the 2x2 image `16 32 / 48 64`, filter bytes 0, in one stored block. -/
def z : ByteArray :=
  ⟨#[120, 1, 1, 6, 0, 249, 255, 0, 16, 32, 0, 48, 64, 1, 118, 0, 161]⟩

/-- A started 2x2 image with `n` bytes of input window and `m` bytes of output room, the input in
the current buffer. -/
def windowed (input : ByteArray) (n m : UInt32) : PngStruct stored :=
  { (started (gray8 2 2 0)).2 with
    currentBuffer := input, currentBufferPtr := 0, availIn := n, availOut := m }

/- `png_zlib_inflate` (`pngrutil.c:530-545`): the output goes to the row buffer from its start,
the windows shrink by what was used, and the first byte of the stream is tested once. -/
#guard (run zlibInflate (windowed z 17 3)).1.toOption == some .ok
#guard (run zlibInflate (windowed z 17 3)).2.rowBuf.toList.take 4 == [0, 16, 32, 0]
#guard (run zlibInflate (windowed z 17 3)).2.availOut == 0
#guard (run zlibInflate (windowed z 17 3)).2.availIn == 7
#guard (run zlibInflate (windowed z 17 3)).2.zstreamStart == 0
#guard (run zlibInflate (windowed z 17 17)).1.toOption == some .streamEnd
#guard (run zlibInflate (windowed z 17 17)).2.availIn == 0
#guard (run zlibInflate (windowed z 17 17)).2.availOut == 11
#guard (run zlibInflate (windowed z 17 17)).2.rowBuf.toList.take 6 == [0, 16, 32, 0, 48, 64]

/- A first byte with a window size above 7: `invalid window size (libpng)`, as `Z_DATA_ERROR`,
before zlib sees the input; the window is untouched and the test is made again on the next call
(`pngrutil.c:533-539`). -/
#guard (run zlibInflate (windowed ⟨#[0x88, 1]⟩ 2 3)).1.toOption == some .dataError
#guard (run zlibInflate (windowed ⟨#[0x88, 1]⟩ 2 3)).2.availIn == 2
#guard (run zlibInflate (windowed ⟨#[0x88, 1]⟩ 2 3)).2.zstreamStart == 1

/- The position of `next_out` follows from `avail_out` (module doc): with room for two of the row's
three bytes, one is already there and the output starts at the second. -/
#guard (run zlibInflate (windowed z 17 2)).2.rowBuf.toList.take 3 == [0, 0, 16]
#guard (run zlibInflate (windowed z 17 2)).2.availOut == 0

/- `png_push_process_row` (`pngpread.c:608-836`) on a 2x2 grey image: filter Sub (1) on `5 3` gives
`5 8`; the row, with its filter byte, is remembered; then Up (2) on `1 1` over it gives `6 9`. -/

/-- Two rows of the 2x2 image through `pushProcessRow`: Sub on `5 3`, then Up on `1 1`. -/
def twoRows : M stored Unit := do
  modify fun s => { s with rowBuf := ⟨#[1, 5, 3, 0, 0]⟩ }
  pushProcessRow
  modify fun s => { s with rowBuf := ⟨#[2, 1, 1, 0, 0]⟩ }
  pushProcessRow

#guard (run twoRows (started (gray8 2 2 0)).2).2.events ==
  #[Event.row 0 0 (some #[5, 8]), Event.row 1 0 (some #[6, 9])]
#guard (run twoRows (started (gray8 2 2 0)).2).2.prevRow.toList.take 3 == [2, 6, 9]
#guard (run twoRows (started (gray8 2 2 0)).2).2.rowNumber == 2
#guard (run twoRows (started (gray8 2 2 0)).2).2.transformedPixelDepth == 8
/- A filter byte of 5 and above is an error before anything is remembered (`pngpread.c:621-627`). -/
#guard (run (do
    modify fun s => { s with rowBuf := ⟨#[5, 1, 1, 0, 0]⟩ }
    pushProcessRow : M stored Unit) (started (gray8 2 2 0)).2).2.events ==
  #[Event.error "bad adaptive filter value"]
#guard (run (do
    modify fun s => { s with rowBuf := ⟨#[5, 1, 1, 0, 0]⟩ }
    pushProcessRow : M stored Unit) (started (gray8 2 2 0)).2).2.prevRow.toList.take 3 == [0, 0, 0]
/- The transformed pixel depth is checked against the maximum (`pngpread.c:643-651`). -/
#guard (run pushProcessRow { (started (gray8 2 2 0)).2 with maximumPixelDepth := 4 }).2.events ==
  #[Event.error "progressive row overflow"]
#guard (run pushProcessRow
    { (started (gray8 2 2 0)).2 with transformedPixelDepth := 16 }).2.events ==
  #[Event.error "internal progressive row size calculation error"]

/- A 3x3 interlaced image read with `PNG_INTERLACE`: the one pixel of pass 0 is spread over the 8
pixels of its row (`png_do_read_interlace`) and handed out for every row of the image, then the
three rows of pass 2 are `NULL` rows, and the next pass is 3 (`pngpread.c:663-695`). The row
callback gets `iwidth * png_pass_inc[pass]` = 8 pixels. -/

/-- The first row of a 3x3 interlaced image: pass 0's one pixel, 9, after the filter byte 0. -/
def interlaced33 : M stored Unit := do
  modify fun s => { s with rowBuf := ⟨#[0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩ }
  pushProcessRow

/-- The row of pass 0 above once spread over its 8 pixels. -/
def nine : Array UInt8 := #[9, 9, 9, 9, 9, 9, 9, 9]

#guard (run interlaced33 (started (gray8 3 3 1 true)).2).2.events ==
  #[Event.row 0 0 (some nine), Event.row 1 0 (some nine), Event.row 2 0 (some nine),
    Event.row 0 2 none, Event.row 1 2 none, Event.row 2 2 none]
#guard (run interlaced33 (started (gray8 3 3 1 true)).2).2.pass == 3
#guard (run interlaced33 (started (gray8 3 3 1 true)).2).2.rowNumber == 0
#guard (run interlaced33 (started (gray8 3 3 1 true)).2).2.iwidth == 1
/- Without it the row is handed out as it is, and the pass ends (`pngpread.c:830-834`). -/
#guard (run interlaced33 (started (gray8 3 3 1)).2).2.events == #[Event.row 0 0 (some #[9])]
#guard (run interlaced33 (started (gray8 3 3 1)).2).2.pass == 3

/- `png_read_push_finish_row` (`pngpread.c:838-881`): the next row of a pass; at the end of a pass
the row number restarts and `prev_row` is cleared; the passes 1, 3 and 5 of narrow images are
skipped (width under 5, 3 and 2); the passes with no rows are skipped. -/
/-- `s` started, after one `readPushFinishRow`. -/
def finished (s : PngStruct stored) : PngStruct stored :=
  (run (do startReadImage; readPushFinishRow : M stored Unit) s).2

#guard (finished (gray8 2 2 0)).rowNumber == 1 && (finished (gray8 2 2 0)).pass == 0
#guard (run (do startReadImage; readPushFinishRow; readPushFinishRow : M stored Unit)
  (gray8 2 2 0)).2.rowNumber == 2
/- 5x5: pass 0 has one row, and pass 1 (4 columns from column 4) one row. -/
#guard (finished (gray8 5 5 1)).pass == 1 && (finished (gray8 5 5 1)).iwidth == 1
#guard (finished (gray8 5 5 1)).numRows == 1
/- 4x4: pass 1 is skipped and pass 2 has no row, `(4 + 8 - 1 - 4) / 8 = 0`, so the next is pass 3,
whose rows are 0 and 4 of the image: `(4 + 4 - 1 - 0) / 4 = 1` of them. -/
#guard (finished (gray8 4 4 1)).pass == 3 && (finished (gray8 4 4 1)).iwidth == 1
#guard (finished (gray8 4 4 1)).numRows == 1
/- 1x1: no other pass has columns, so `pass` stops at 7 (`pngpread.c:859-863`). -/
#guard (finished (gray8 1 1 1)).pass == 7
/- With `PNG_INTERLACE` `num_rows` stays the height. -/
#guard (finished (gray8 20 17 1 true)).numRows == 17 && (finished (gray8 20 17 1 true)).pass == 0
#guard (run (do startReadImage; for _ in [0:17] do readPushFinishRow : M stored Unit)
  (gray8 20 17 1 true)).2.pass == 1
/- The passes clear `prev_row`. -/
#guard (run readPushFinishRow
    { (started (gray8 5 5 1)).2 with prevRow := ⟨#[7, 7, 7, 7, 7, 7, 7, 7]⟩ }).2.prevRow.toList ==
  [0, 0, 0, 0, 0, 0, 7, 7]

/- The callbacks. `pushHaveRow`: the first `ROWBYTES(pixel_depth, w)` bytes, `w` being `iwidth`,
or `iwidth * png_pass_inc[pass]` with `PNG_INTERLACE` (pass 0: 8 pixels per source pixel). -/
#guard (run (pushHaveRow (some ⟨#[1, 2, 3, 4]⟩) : M stored Unit)
    (started (gray8 3 3 0)).2).2.events ==
  #[Event.row 0 0 (some #[1, 2, 3])]
#guard (run (pushHaveRow (some ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩) : M stored Unit)
    (started (gray8 3 3 1 true)).2).2.events == #[Event.row 0 0 (some #[1, 2, 3, 4, 5, 6, 7, 8])]
#guard (run (pushHaveRow (some ⟨#[0xA5, 0xFF, 0x11]⟩) : M stored Unit)
    (started (header 9 9 1 0 1 1)).2).2.events == #[Event.row 0 0 (some #[0xA5])]
#guard (run (pushHaveRow (some ⟨#[0xA5, 0xFF, 0x11]⟩) : M stored Unit)
    (started { header 9 9 1 0 1 1 with transformations := Transformation.interlace }).2).2.events
  == #[Event.row 0 0 (some #[0xA5, 0xFF])]

/- `pushHaveInfo` appends the event with what `png_get_IHDR` gives and starts the image on its first
call only; a second call (a late IDAT provokes one) adds the event and nothing else. -/
#guard (run pushHaveInfo (gray8 3 2 1)).2.events == #[Event.info 3 2 8 0 1]
#guard (run pushHaveInfo (gray8 3 2 1)).2.flags &&& Flag.rowInit != 0
#guard (run (do pushHaveInfo; pushHaveInfo : M stored Unit) (gray8 3 2 1)).2.events ==
  #[Event.info 3 2 8 0 1, Event.info 3 2 8 0 1]
#guard (run (do pushHaveInfo; pushHaveInfo : M stored Unit) (gray8 3 2 1)).1.toOption == some ()

/- `pushHaveEnd`: the palette and the tRNS of the info struct (`png_get_PLTE`, `png_get_tRNS`,
`pngget.c:1131-1146`, `pngget.c:1212-1250`). Nothing valid: an empty palette and no tRNS. -/
/-- A three-entry palette for the info struct. -/
def palette : Array Color := #[⟨1, 2, 3⟩, ⟨4, 5, 6⟩, ⟨7, 8, 9⟩]

#guard (run pushHaveEnd (gray8 2 2 0)).2.events == #[Event.finish #[] none]
#guard (run pushHaveEnd { header 2 2 8 3 1 0 with
    valid := Info.plte ||| Info.trns, infoPalette := palette, infoNumPalette := 2,
    infoTransAlpha := #[255, 128, 0], infoNumTrans := 2 }).2.events ==
  #[Event.finish #[⟨1, 2, 3⟩, ⟨4, 5, 6⟩] (some #[255, 128])]
#guard (run pushHaveEnd { header 2 2 8 2 3 0 with
    valid := Info.trns, infoTransColor := { red := 0x0102, green := 0x0304, blue := 0x0506 },
    infoNumTrans := 1 }).2.events ==
  #[Event.finish #[] (some #[1, 2, 3, 4, 5, 6])]
#guard (run pushHaveEnd { gray8 2 2 0 with
    valid := Info.trns, infoTransColor := { gray := 0x0102 }, infoNumTrans := 1 }).2.events ==
  #[Event.finish #[] (some #[1, 2])]

end Png.Test.OracleRows
