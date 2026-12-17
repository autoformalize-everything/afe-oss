import Png.Oracle.State
import Png.Oracle.Filter
import Png.Oracle.Interlace

/-!
# The oracle's row machinery and the application's callbacks

What the progressive reader (`png_process_data`, `pngpread.c`) does once the application starts
reading the image, in the default `pnglibconf.h` configuration, and what the reference application
(`docs/PLAN.md`, "The reference application") does when libpng calls it back. Mirrored, one Lean
function per C function, named after it without the `png_` prefix:

* `png_start_read_image` (`pngread.c:202-217`) is `startReadImage`, and `png_read_start_row`
  (`pngrutil.c:4412-4688`) is `readStartRow`: `num_rows`, `iwidth`, the maximum pixel depth, the
  row buffers, the claim of the zstream, `PNG_FLAG_ROW_INIT`;
* `png_inflate_claim` (`pngrutil.c:425-521`) is `inflateClaim` and `png_zlib_inflate`
  (`pngrutil.c:530-545`) is `zlibInflate` (with `zlibInflateOn`, which takes the input window as an
  argument);
* `png_read_push_finish_row` (`pngpread.c:838-881`) is `readPushFinishRow` and
  `png_push_process_row` (`pngpread.c:608-836`) is `pushProcessRow`;
* the callbacks `png_push_have_info`, `png_push_have_row` and `png_push_have_end`
  (`pngpread.c:883-903`) are `pushHaveInfo`, `pushHaveRow` and `pushHaveEnd`, each running the
  application's function (an `Event`) as well as libpng's.

## What is not mirrored

* `png_init_read_transformations` and `png_do_read_transformations`: the oracle models a reader
  that sets no transformation but `PNG_INTERLACE` (`State.lean`), so the maximum pixel depth is
  the pixel depth (`pngrutil.c:4444`, the line that no other transformation of the C changes)
  and the transformed pixel depth is the pixel depth of the row.
* Memory: `png_calloc` and `png_malloc` do not fail, so "out of memory" is not an outcome;
  `old_big_row_buf_size` is not kept: `png_read_start_row` runs once per read struct, as
  `png_start_read_image` guards it with `PNG_FLAG_ROW_INIT`, so the buffers are always allocated
  (`pngrutil.c:4608-4645`). The alignment padding of `row_buf` is not kept either: `rowBuf` is
  indexed as
  in C from `row_buf`, its filter byte at 0.
* `read_buffer`, freed by `png_read_start_row` (`pngrutil.c:4670-4677`), which the progressive
  reader never allocates.
* `PNG_MAX_MALLOC_64K` is not defined in the default configuration, so the two 64 KB errors of
  `png_read_start_row` (`pngrutil.c:4603-4606`, `pngrutil.c:4648-4652`) are not compiled.
* `z_stream.msg`: nothing on the progressive path reads it (`png_process_IDAT_data` looks at the
  return code only, `pngpread.c:497-606`), and `Zlib.Impl.State` keeps it opaque; `Zlib.Step.msg`
  is therefore not stored. `png_read_start_row`'s `png_error(png_ptr, png_ptr->zstream.msg)` after a
  failed claim (`pngrutil.c:4684-4685`) cannot happen either: `Zlib.Impl.init` and `reset` do not
  fail, so `inflateClaim` always returns `Z_OK` (0).

## Choices

* `zstream.next_in` is a pointer into a buffer, which `PngStruct` has no field for. `zlibInflateOn`
  takes the buffer from the offset `next_in` points at as an argument, and `zlibInflate` (the name
  of the check) takes the unread bytes of the progressive reader's current buffer
  (`currentBuffer` from `currentBufferPtr`); the caller that passes another buffer (the save
  buffer, `pngpread.c:452`) calls `zlibInflateOn`. The window's length is `availIn`.
* `zstream.next_out` is `row_buf + (PNG_ROWBYTES(pixel_depth, iwidth) + 1 - avail_out)`:
  `png_process_IDAT_data` sets `avail_out` to the row's size and `next_out` to `row_buf`
  (`pngpread.c:528-531`) and zlib advances them together, so the position is not kept apart.
  `zlibInflateOn` writes the bytes the `Step` returns there.
* The application's `png_set_interlace_handling` (`Config.interlaceHandling`) cannot be run by
  `pushHaveInfo`: `Config` is not a field of `PngStruct` (`State.lean`, "What is mirrored"). It is
  observationally the same for a caller to set `PNG_INTERLACE` in `transformations` before the
  first byte (`Transformation.interlace`): everything libpng does with the bit is under
  `interlaced != 0` (`pngrutil.c:4423`, `pngpread.c:656-657`, `pngpread.c:846`), and
  `png_set_interlace_handling` sets it only for an interlaced image (`pngtrans.c:126-138`).
* "On its first call only": the reference application keeps a flag, here the `Event.info` already
  in `events`.
* The message of the release-build warning of `png_inflate_claim` has the chunk name as the bytes
  `PNG_STRING_FROM_CHUNK` copies (`pngpriv.h:930-934`), one `Char` per byte.
-/

namespace Png.Oracle.Rows

open Png.Oracle.State Png.Oracle.Filter Png.Oracle.Interlace

/-- `PNG_FILTER_VALUE_NONE` and `PNG_FILTER_VALUE_LAST` (`png.h`): the filter byte 0 is no filter
and the bytes from 5 on are not filters. -/
def filterValueLast : UInt8 := 5

/-- `png_pass_inc[pass]` as an `unsigned int`; a pass that is not 0 to 6 does not exist, and gets
the neutral 1 (the C code reads outside the table). -/
def passIncAt (pass : UInt8) : UInt32 :=
  (passInc.getD pass.toNat 1).toUInt32

/-- `memset(buf, 0, n)` on a row buffer: its first `n` bytes cleared (all of it if it is shorter,
where C would write outside the buffer). -/
def memsetZero (buf : ByteArray) (n : Nat) : ByteArray :=
  let n := min n buf.size
  (ByteArray.mk (Array.replicate n 0)).copySlice 0 buf 0 n

/-- `memcpy(dst, src, n)` on row buffers: the first `n` bytes of `src` over those of `dst` (all
of `src` if it is shorter, where C would read outside the buffer). -/
def memcpyPrefix (dst src : ByteArray) (n : Nat) : ByteArray :=
  let n := min (min n src.size) dst.size
  src.copySlice 0 dst 0 n

/-- `png_inflate_claim` (`pngrutil.c:425-521`): the zstream, for `owner`. A stream that has an
owner already is the "`<chunk> using zstream`" warning of a release build and loses its owner
(`pngrutil.c:428-441`, the stable build has `PNG_RELEASE_BUILD`, `png.h:310`, `pngpriv.h:447`);
then the window is detached (`pngrutil.c:480`) and the stream is created with `inflateInit2` the
first time and reset with `inflateReset2` after (`pngrutil.c:482-501`): `window_bits` is 0 as no
option turns the maximum window on (`pngrutil.c:462-475`), so `zstream_start` is 1. The owner is
set (`pngrutil.c:509-511`). Returns the zlib code: 0, `Z_OK`, always, as `Zlib.Impl.init` and
`reset` do not fail. -/
def inflateClaim {I : Zlib.Impl} (owner : UInt32) : M I UInt8 := do
  let s ← get
  if s.zowner != 0 then
    let mut name := ""
    for ishift in [24, 16, 8, 0] do
      name := name.push (Char.ofNat ((s.zowner >>> ishift.toUInt32) &&& 0xff).toNat)
    chunkWarning (name ++ " using zstream")
    modify fun s => { s with zowner := 0 }
  modify fun s => { s with zstreamStart := 1, availIn := 0, availOut := 0 }
  if (← get).flags &&& Flag.zstreamInitialized != 0 then
    modify fun s => { s with zstream := I.reset s.zstream }
  else
    modify fun s => { s with zstream := I.init, flags := s.flags ||| Flag.zstreamInitialized }
  modify fun s => { s with zowner := owner }
  return 0

/-- `png_zlib_inflate` (`pngrutil.c:530-545`) on the input window `input`, the bytes `next_in`
points at (its length is `availIn`): at the start of a stream the first byte's window size is
tested ("invalid window size (libpng)", `Z_DATA_ERROR`, `pngrutil.c:533-541`); then one `inflate`
call with `Z_SYNC_FLUSH` (`pngrutil.c:544`) on the window `availIn` and `availOut`, which updates
`next_in` (`availIn`), `next_out` (the row buffer, see the module doc) and `availOut`. -/
def zlibInflateOn {I : Zlib.Impl} (input : ByteArray) : M I Zlib.Code := do
  let s ← get
  if s.zstreamStart != 0 && s.availIn > 0 then
    if (getAt input 0 >>> 4) > 7 then
      return Zlib.Code.dataError
    modify fun s => { s with zstreamStart := 0 }
  let s ← get
  let (step, z) := I.inflate s.zstream (input.extract 0 s.availIn.toNat) s.availOut.toNat
  let total := pngRowbytes s.pixelDepth s.iwidth + 1
  let pos := if s.availOut.toUInt64 ≤ total then total - s.availOut.toUInt64 else 0
  modify fun s => { s with
    zstream := z
    rowBuf := step.out.copySlice 0 s.rowBuf pos.toNat step.out.size
    availIn := s.availIn - step.used.toUInt32
    availOut := s.availOut - step.out.size.toUInt32 }
  return step.code

/-- `png_zlib_inflate` (`pngrutil.c:530-545`) on the unread bytes of the progressive reader's
current buffer; `zlibInflateOn` takes any other input window. -/
def zlibInflate {I : Zlib.Impl} : M I Zlib.Code := do
  let s ← get
  zlibInflateOn (s.currentBuffer.extract s.currentBufferPtr.toNat s.currentBuffer.size)

/-- `png_read_start_row` (`pngrutil.c:4412-4688`): the first pass's `num_rows` and `iwidth`
(`PNG_INTERLACE` makes `num_rows` the height, `pngrutil.c:4423-4441`), `maximum_pixel_depth`
(`pngrutil.c:4444`, `pngrutil.c:4590`; no transformation changes it), the row buffers of
`row_bytes + 48` bytes
(`pngrutil.c:4608-4645`) with `prev_row` cleared (`pngrutil.c:4656`), the claim of the zstream for
IDAT (`pngrutil.c:4684-4685`) and `PNG_FLAG_ROW_INIT` (`pngrutil.c:4687`). Both buffers are zeros:
the C code `png_calloc`s `row_buf` for an interlaced image and `png_malloc`s it otherwise, and the
bytes it does not write are never read. -/
def readStartRow {I : Zlib.Impl} : M I Unit := do
  let s ← get
  if s.interlaced != 0 then
    let numRows : UInt32 :=
      if s.transformations &&& Transformation.interlace == 0 then
        (s.height + (passYInc.getD 0 1).toUInt32 - 1 - (passYStart.getD 0 0).toUInt32) /
          (passYInc.getD 0 1).toUInt32
      else s.height
    let inc := passIncAt s.pass
    let iwidth := (s.width + inc - 1 - (passStart.getD s.pass.toNat 0).toUInt32) / inc
    modify fun s => { s with numRows := numRows, iwidth := iwidth }
  else
    modify fun s => { s with numRows := s.height, iwidth := s.width }
  let maxPixelDepth := s.pixelDepth
  modify fun s => { s with maximumPixelDepth := maxPixelDepth, transformedPixelDepth := 0 }
  -- Align the width on the next larger 8 pixels, add a byte and a pixel (`pngrutil.c:4596-4601`).
  let alignedWidth : UInt32 := (s.width + 7) &&& ~~~7
  let pixel : UInt64 := (maxPixelDepth.toUInt64 + 7) >>> 3
  let rowBytes : UInt64 := pngRowbytes maxPixelDepth alignedWidth + 1 + pixel
  let size := (rowBytes + 48).toNat
  modify fun s => { s with
    rowBuf := ByteArray.mk (Array.replicate size 0)
    prevRow := ByteArray.mk (Array.replicate size 0) }
  if s.rowbytes > 0xFFFFFFFFFFFFFFFE then
    error "Row has too many bytes to allocate in memory"
  modify fun s => { s with prevRow := memsetZero s.prevRow (s.rowbytes + 1).toNat }
  let _ ← inflateClaim Name.IDAT
  modify fun s => { s with flags := s.flags ||| Flag.rowInit }

/-- `png_start_read_image` (`pngread.c:202-217`): `readStartRow` the first time; the second call is
`png_app_error` (`pngread.c:213-215`): an error unless `png_set_benign_errors` turned application
errors into warnings. -/
def startReadImage {I : Zlib.Impl} : M I Unit := do
  if (← get).flags &&& Flag.rowInit == 0 then
    readStartRow
  else
    appError "png_start_read_image/png_read_update_info: duplicate call"

/-- `png_read_push_finish_row` (`pngpread.c:838-881`): the next row of the pass; at the end of the
pass (an interlaced image) the row number restarts, `prev_row` is cleared and the next pass that has
pixels starts, with its `iwidth` and (without `PNG_INTERLACE`) its `num_rows`. The passes 1, 3 and 5
of an image narrower than 5, 3 and 2 columns are skipped, and `pass` stops at 7
(`pngpread.c:851-878`). -/
def readPushFinishRow {I : Zlib.Impl} : M I Unit := do
  modify fun s => { s with rowNumber := s.rowNumber + 1 }
  let s ← get
  if s.rowNumber < s.numRows then
    return
  if s.interlaced != 0 then
    modify fun s => { s with
      rowNumber := 0
      prevRow := memsetZero s.prevRow (s.rowbytes + 1).toNat }
    -- The `do ... while` of `pngpread.c:851-878`: at most seven rounds, as `pass` reaches 7.
    for _ in [0:8] do
      modify fun s => { s with pass := s.pass + 1 }
      let s ← get
      if (s.pass == 1 && s.width < 5) || (s.pass == 3 && s.width < 3) ||
          (s.pass == 5 && s.width < 2) then
        modify fun s => { s with pass := s.pass + 1 }
      if (← get).pass > 7 then
        modify fun s => { s with pass := s.pass - 1 }
      let s ← get
      if s.pass ≥ 7 then break
      let inc := passIncAt s.pass
      let iwidth := (s.width + inc - 1 - (passStart.getD s.pass.toNat 0).toUInt32) / inc
      modify fun s => { s with iwidth := iwidth }
      if s.transformations &&& Transformation.interlace != 0 then break
      let yinc := (passYInc.getD s.pass.toNat 1).toUInt32
      let numRows := (s.height + yinc - 1 - (passYStart.getD s.pass.toNat 0).toUInt32) / yinc
      modify fun s => { s with numRows := numRows }
      if !(iwidth == 0 || numRows == 0) then break

/-- `png_push_have_row` (`pngpread.c:897-903`) and the reference application's row callback: an
`Event.row` with the row number, the pass and, for a row that is not `NULL`, the first
`PNG_ROWBYTES(pixel_depth, w)` bytes of `row` (the bytes from `row_buf + 1`), `w` being `iwidth`, or
`iwidth * png_pass_inc[pass]` once `png_do_read_interlace` has spread the row
(`pngpread.c:656-661`). -/
def pushHaveRow {I : Zlib.Impl} (row : Option ByteArray) : M I Unit := do
  let s ← get
  let w : UInt32 :=
    if s.interlaced != 0 && s.transformations &&& Transformation.interlace != 0 then
      s.iwidth * passIncAt s.pass
    else s.iwidth
  emit (Event.row s.rowNumber s.pass
    (row.map fun r => (r.extract 0 (pngRowbytes s.pixelDepth w).toNat).data))

/-- `png_push_have_info` (`pngpread.c:883-889`) and the reference application's info callback
(`docs/PLAN.md`, "The reference application"): an `Event.info` with what `png_get_IHDR` gives
(`pngget.c:948-968`) and, on its first call only, `startReadImage`; a later info callback, which a
late IDAT provokes, is ignored, as the second `png_start_read_image` would be an error. The
application's `png_set_interlace_handling` is a setting of the run (module doc, "Choices"). -/
def pushHaveInfo {I : Zlib.Impl} : M I Unit := do
  let s ← get
  let first := !(s.events.any fun | Event.info .. => true | _ => false)
  emit (Event.info s.infoWidth s.infoHeight s.infoBitDepth s.infoColorType s.infoInterlaceType)
  if first then startReadImage

/-- `png_push_have_end` (`pngpread.c:890-895`) and the reference application's end callback: an
`Event.finish` with `png_get_PLTE`'s palette, the first `num_palette` entries of the info struct's
if it holds a PLTE (`pngget.c:1131-1146`), and `png_get_tRNS`'s data, if it holds a tRNS
(`pngget.c:1212-1250`): the first `num_trans` alpha bytes for a palette image, else the
`trans_color` words, as two bytes big-endian each: the grey sample, or red, green and blue. -/
def pushHaveEnd {I : Zlib.Impl} : M I Unit := do
  let s ← get
  let palette :=
    if s.valid &&& Info.plte != 0 then s.infoPalette.extract 0 s.infoNumPalette.toNat else #[]
  let word (v : UInt16) : Array UInt8 := #[(v >>> 8).toUInt8, v.toUInt8]
  let trns : Option (Array UInt8) :=
    if s.valid &&& Info.trns == 0 then none
    else if s.infoColorType == 3 then some (s.infoTransAlpha.extract 0 s.infoNumTrans.toNat)
    else if s.infoColorType == 2 then
      some (word s.infoTransColor.red ++ word s.infoTransColor.green ++ word s.infoTransColor.blue)
    else some (word s.infoTransColor.gray)
  emit (Event.finish palette trns)

/-- A run of the loops of `png_push_process_row`'s case analysis (`pngpread.c:663-829`): up to `n`
times, while the pass is `pass`, the row callback (the row for `real`, else `NULL`) and
`readPushFinishRow`. -/
def pushRows {I : Zlib.Impl} (n : Nat) (pass : UInt8) (real : Bool) : M I Unit := do
  for _ in [0:n] do
    let s ← get
    if s.pass != pass then break
    pushHaveRow (if real then some (s.rowBuf.extract 1 s.rowBuf.size) else none)
    readPushFinishRow

/-- The `switch (png_ptr->pass)` of `png_push_process_row` (`pngpread.c:663-829`): the rows
a pass of the interlaced image stands for, the real one and the `NULL` rows of the lines the
passes after it skip, as many as the sizes of the image leave. -/
def pushInterlacedRows {I : Zlib.Impl} : M I Unit := do
  let s ← get
  match s.pass with
  | 0 =>
    pushRows 8 0 true
    if (← get).pass == 2 then pushRows 4 2 false
    if (← get).pass == 4 && s.height ≤ 4 then pushRows 2 4 false
    if (← get).pass == 6 && s.height ≤ 4 then pushRows 1 6 false
  | 1 =>
    pushRows 8 1 true
    if (← get).pass == 2 then pushRows 4 2 false
  | 2 =>
    pushRows 4 2 true
    pushRows 4 2 false
    if (← get).pass == 4 then pushRows 2 4 false
  | 3 =>
    pushRows 4 3 true
    if (← get).pass == 4 then pushRows 2 4 false
  | 4 =>
    pushRows 2 4 true
    pushRows 2 4 false
    if (← get).pass == 6 then pushRows 1 6 false
  | 5 =>
    pushRows 2 5 true
    if (← get).pass == 6 then pushRows 1 6 false
  | _ =>
    let p := s.pass
    pushRows 1 p true
    if (← get).pass == 6 then pushRows 1 6 false

/-- `png_push_process_row` (`pngpread.c:608-836`): the row in `row_buf` is complete. A filter byte
of 5 or above is the error "bad adaptive filter value", one of 1 to 4 is undone by `readFilterRow`
over the row and `prev_row` (`pngpread.c:621-627`); the row (with its filter byte) becomes
`prev_row` (`pngpread.c:635`); the transformed pixel depth is set from the row on the first row
and checked against `maximum_pixel_depth` ("progressive row overflow") and, later, against itself
("internal progressive row size calculation error", `pngpread.c:643-651`). Then either, for an
interlaced image with `PNG_INTERLACE`, the row is spread by `doReadInterlace` (`pngpread.c:656-661`)
and given out with the lines it stands for by the case analysis of `pngpread.c:663-829`, or the row
is given out as it is (`pngpread.c:830-834`). -/
def pushProcessRow {I : Zlib.Impl} : M I Unit := do
  let s ← get
  let rowInfo : RowInfo :=
    { width := s.iwidth, rowbytes := pngRowbytes s.pixelDepth s.iwidth, colorType := s.colorType,
      bitDepth := s.bitDepth, channels := s.channels, pixelDepth := s.pixelDepth }
  let filter := getAt s.rowBuf 0
  if filter > 0 then
    if filter < filterValueLast then
      let row := readFilterRow rowInfo (s.rowBuf.extract 1 s.rowBuf.size)
        (s.prevRow.extract 1 s.prevRow.size) filter
      modify fun s => { s with rowBuf := (s.rowBuf.extract 0 1) ++ row }
    else
      error "bad adaptive filter value"
  modify fun s => { s with prevRow := memcpyPrefix s.prevRow s.rowBuf (rowInfo.rowbytes.toNat + 1) }
  let s ← get
  if s.transformedPixelDepth == 0 then
    modify fun s => { s with transformedPixelDepth := rowInfo.pixelDepth }
    if rowInfo.pixelDepth > s.maximumPixelDepth then
      error "progressive row overflow"
  else if s.transformedPixelDepth != rowInfo.pixelDepth then
    error "internal progressive row size calculation error"
  if s.interlaced != 0 && s.transformations &&& Transformation.interlace != 0 then
    if s.pass < 6 then
      let (_, row) := doReadInterlace rowInfo (s.rowBuf.extract 1 s.rowBuf.size) s.pass
        s.transformations
      modify fun s => { s with rowBuf := (s.rowBuf.extract 0 1) ++ row }
    pushInterlacedRows
  else
    pushHaveRow (some (s.rowBuf.extract 1 s.rowBuf.size))
    readPushFinishRow

end Png.Oracle.Rows
