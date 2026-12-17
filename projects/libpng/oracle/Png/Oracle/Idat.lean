import Png.Oracle.State
import Png.Oracle.Buffer
import Png.Oracle.Chunk
import Png.Oracle.Interlace
import Png.Oracle.Rows

/-!
# The oracle's reading of IDAT data

The progressive reader's (`png_process_data`, `pngpread.c`) handling of the image data, in the
default `pnglibconf.h` configuration of libpng 1.6.59. Mirrored, one Lean function per C function,
named after it without the `png_` prefix:

* `png_process_IDAT_data` (`pngpread.c:496-606`) is `processIDATData`: the input window, the loop
  while there is input and the stream has not ended, the refill of the output window to
  `PNG_ROWBYTES(pixel_depth, iwidth) + 1` bytes, one `png_zlib_inflate` (`zlibInflate`,
  `Png.Oracle.Rows`), and what follows it;
* `png_push_read_IDAT` (`pngpread.c:403-494`) is `pushReadIDAT`: the chunk header of the next chunk,
  then the data of the chunk from the saved bytes and from the current buffer, then the end of the
  chunk.

## The messages

All the messages of `pngpread.c:403-606`, with the C's conditions:

* `"Not enough compressed data"` (`pngpread.c:425`): a chunk header of another chunk than IDAT
  while the zlib stream has not ended (`pngpread.c:420-428`), `png_error`;
* `"No IDAT data (internal error)"` (`pngpread.c:501-502`): an empty input window, `png_error`;
* `"Truncated compressed data in IDAT"` (`pngpread.c:553-555`): a failed `inflate` call once all
  the rows are done (`row_number >= num_rows` or `pass > 6`), `png_warning`;
* `"IDAT: ADLER32 checksum mismatch"` (`pngpread.c:559-560`) for `Z_DATA_ERROR`, `png_benign_error`
  (so, with the chunk name in front, a warning or an error as the flags say), and `"Decompression
  error in IDAT"` (`pngpread.c:562`) for any other failure, `png_error`;
* `"Extra compressed data in IDAT"` (`pngpread.c:576-587`): output after the last row,
  `png_warning`, which ends the zlib stream;
* `"Extra compression data in IDAT"` (`pngpread.c:604-605`): input left after the loop,
  `png_warning`.

## What is not mirrored

* The `buffer == NULL` half of the test of `pngpread.c:501-502`: an empty `ByteArray` is C's `NULL`
  (`Png.Oracle.Buffer`), and the test is on the length.
* `png_push_process_row`'s own checks and `png_calculate_crc`'s and `png_crc_finish`'s are in
  `Png.Oracle.Rows` and `Png.Oracle.Chunk`.

## Choices

* `zstream.next_in` is a pointer into the buffer `processIDATData` was given and `PngStruct` has no
  field for it (`Png.Oracle.Rows`, "Choices"): the window is `buffer` from the offset the bytes
  already used make, `buffer_length` (as a `uInt`, `pngpread.c:510`) less `avail_in`, and
  `zlibInflateOn` takes it. The input is cut to `uInt` as the C does, so that more than `2^32 - 1`
  bytes in one call lose the others.
* `zstream.next_out` is `row_buf` plus the bytes of the row `avail_out` says are written
  (`Png.Oracle.Rows`, "Choices"), so that `next_out != row_buf` (`pngpread.c:570`) is that the
  row has bytes in it: it is true as well when an earlier call wrote part of the row and this one
  nothing.
* `png_push_read_IDAT` reads the chunk header without `readChunkHeader` (`pngpread.c:412-418`): no
  check of the name, `png_get_uint_31` for the length, the CRC reset after the length is read.
* The C loop of `processIDATData` is a `while`; here it is a tail-recursive function that is
  `partial`: a call of `inflate` that returns `Z_OK` and has used no input may leave output for the
  next, so that the number of rounds is not bounded by the input.
-/

namespace Png.Oracle.Idat

open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Interlace Png.Oracle.Rows

/-- `zstream.next_out - row_buf`: how many bytes of the row `avail_out` says are written
(`pngpread.c:525-531`, `Png.Oracle.Rows`, "Choices"). -/
def nextOutOffset {I : Zlib.Impl} (s : PngStruct I) : UInt64 :=
  let total := pngRowbytes s.pixelDepth s.iwidth + 1
  if s.availOut.toUInt64 ≤ total then total - s.availOut.toUInt64 else 0

/-- Whether all the rows are done: `row_number >= num_rows || pass > 6` (`pngpread.c:553-554`,
`pngpread.c:576-577`). -/
def rowsDone {I : Zlib.Impl} (s : PngStruct I) : Bool :=
  s.rowNumber >= s.numRows || s.pass > 6

/-- The loop of `png_process_IDAT_data` (`pngpread.c:515-598`) over `buffer`, of which the first
`len` bytes (`buffer_length` as a `uInt`) are the input: it runs while there is input in the
window (`avail_in`) and the stream has not ended. -/
partial def processIDATLoop {I : Zlib.Impl} (buffer : ByteArray) (len : UInt32) : M I Unit := do
  let s ← get
  if s.availIn > 0 && s.flags &&& Flag.zstreamEnded == 0 then
    -- `pngpread.c:525-532`: somewhere for the results to go.
    if !(s.availOut > 0) then
      set { s with
        availOut := (pngRowbytes s.pixelDepth s.iwidth + 1).toUInt32 }
    -- `pngpread.c:541`: `next_in` is the input from the bytes used.
    let ret ← zlibInflateOn (buffer.extract (len - s.availIn).toNat buffer.size)
    -- `pngpread.c:544-567`: any failure ends the decompression.
    if ret != Zlib.Code.ok && ret != Zlib.Code.streamEnd then
      modify fun s => { s with flags := s.flags ||| Flag.zstreamEnded, zowner := 0 }
      if rowsDone (← get) then
        warning "Truncated compressed data in IDAT"
      else
        if ret == Zlib.Code.dataError then
          benignError "IDAT: ADLER32 checksum mismatch"
        else
          error "Decompression error in IDAT"
      -- `pngpread.c:566`: skip the check on unprocessed input.
      return
    -- `pngpread.c:570-593`: did inflate output any data?
    let s ← get
    if nextOutOffset s != 0 then
      if rowsDone s then
        warning "Extra compressed data in IDAT"
        modify fun s => { s with flags := s.flags ||| Flag.zstreamEnded, zowner := 0 }
        return
      if s.availOut == 0 then
        pushProcessRow
    -- `pngpread.c:596-597`: the end of the stream.
    if ret == Zlib.Code.streamEnd then
      modify fun s => { s with flags := s.flags ||| Flag.zstreamEnded }
    processIDATLoop buffer len
  else
    -- `pngpread.c:604-605`: input left after the end of the stream.
    if s.availIn > 0 then
      warning "Extra compression data in IDAT"

/-- `png_process_IDAT_data` (`pngpread.c:496-606`): the `buffer`'s bytes of IDAT data are given to
zlib, and each row it completes to `pushProcessRow`. An empty buffer is the error "No IDAT data
(internal error)" (`pngpread.c:501-502`). -/
def processIDATData {I : Zlib.Impl} (buffer : ByteArray) : M I Unit := do
  if buffer.size == 0 then
    error "No IDAT data (internal error)"
  -- `pngpread.c:506-510`: the window is the whole buffer, its length truncated to `uInt`.
  let len := buffer.size.toUInt32
  modify fun s => { s with availIn := len }
  processIDATLoop buffer len

/-- `png_push_read_IDAT` (`pngpread.c:403-494`): the chunk header of the next chunk if it has not
been read (`pngpread.c:406-431`), then the chunk's data from the saved bytes and from the current
buffer, each as far as `idat_size` and what is there allow (`pngpread.c:433-484`), and at the end of
the chunk its CRC (`pngpread.c:486-493`). A chunk that is not IDAT goes back to chunk mode, and is
an error if the zlib stream has not ended. -/
def pushReadIDAT {I : Zlib.Impl} : M I Unit := do
  if (← get).mode &&& Mode.haveChunkHeader == 0 then
    if (← saveBufferIfLt 8) then
      return
    -- `pngpread.c:412-418`: the header, as `readChunkHeader` does not read it.
    let chunkLength ← fillBuffer 4
    let pushLength ← getUint31 chunkLength 0
    modify fun s => { s with pushLength := pushLength }
    resetCrc
    let chunkTag ← crcRead 4
    modify fun s => { s with
      chunkName := getUint32 chunkTag 0
      mode := s.mode ||| Mode.haveChunkHeader }
    if (← get).chunkName != Name.IDAT then
      modify fun s => { s with processMode := ProcessMode.chunk }
      if (← get).flags &&& Flag.zstreamEnded == 0 then
        error "Not enough compressed data"
      return
    modify fun s => { s with idatSize := s.pushLength }
  -- `pngpread.c:433-458`: the data from the saved bytes.
  let s ← get
  if s.idatSize != 0 && s.saveBufferSize != 0 then
    let mut saveSize := s.saveBufferSize
    let mut idatSize := s.idatSize
    if idatSize.toUInt64 < saveSize then
      saveSize := idatSize.toUInt64
    else
      idatSize := saveSize.toUInt32
    let data := s.saveBuffer.extract s.saveBufferPtr.toNat (s.saveBufferPtr + saveSize).toNat
    calculateCrc data
    processIDATData data
    modify fun s => { s with
      idatSize := s.idatSize - idatSize
      bufferSize := s.bufferSize - saveSize
      saveBufferSize := s.saveBufferSize - saveSize
      saveBufferPtr := s.saveBufferPtr + saveSize }
  -- `pngpread.c:460-484`: the data from the current buffer.
  let s ← get
  if s.idatSize != 0 && s.currentBufferSize != 0 then
    let mut saveSize := s.currentBufferSize
    let mut idatSize := s.idatSize
    if idatSize.toUInt64 < saveSize then
      saveSize := idatSize.toUInt64
    else
      idatSize := saveSize.toUInt32
    let data := s.currentBuffer.extract s.currentBufferPtr.toNat
      (s.currentBufferPtr + saveSize).toNat
    calculateCrc data
    processIDATData data
    modify fun s => { s with
      idatSize := s.idatSize - idatSize
      bufferSize := s.bufferSize - saveSize
      currentBufferSize := s.currentBufferSize - saveSize
      currentBufferPtr := s.currentBufferPtr + saveSize }
  -- `pngpread.c:486-493`: the end of the chunk.
  if (← get).idatSize == 0 then
    if (← saveBufferIfLt 4) then
      return
    let _ ← crcFinish 0
    modify fun s => { s with
      mode := (s.mode &&& ~~~Mode.haveChunkHeader) ||| Mode.afterIdat
      zowner := 0 }

end Png.Oracle.Idat
