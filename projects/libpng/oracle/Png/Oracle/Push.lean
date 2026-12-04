import Png.Oracle.State
import Png.Oracle.Buffer
import Png.Oracle.Chunk
import Png.Oracle.Dispatch
import Png.Oracle.Interlace
import Png.Oracle.Rows
import Png.Oracle.Idat

/-!
# The progressive reader's top level: `png_process_data`

What makes the progressive reader (`png_process_data`, `pngpread.c`) incremental, in the default
`pnglibconf.h` configuration of libpng 1.6.59: the application hands over its input in pieces, and
this is the loop that feeds the pieces to the mode the reader is in. Mirrored, one Lean function per
C function, named after it without the `png_` prefix:

* `png_process_data` (`pngpread.c:49-62`) is `processData`: the buffer is restored, then
  `processSomeData` runs while `buffer_size` is not zero;
* `png_process_some_data` (`pngpread.c:107-139`) is `processSomeData`: the switch on
  `process_mode`, to `pushReadSig`, `pushReadChunk` or `pushReadIDAT` (`Png.Oracle.Idat`); in any
  other mode (`PNG_READ_DONE_MODE` after IEND) the rest of the buffer is thrown away
  (`pngpread.c:133-137`);
* `png_push_read_sig` (`pngpread.c:147-178`) is `pushReadSig`: the signature, as far as it has
  arrived, and the two messages;
* `png_push_read_chunk` (`pngpread.c:180-288`) is `pushReadChunk`: the chunk header, IDAT, IHDR,
  IEND and the general case.

The functions it calls are mirrored elsewhere: the buffers in `Png.Oracle.Buffer`,
`png_handle_chunk` in `Png.Oracle.Dispatch`, the IDAT mode in `Png.Oracle.Idat`, the callbacks in
`Png.Oracle.Rows`.

## What is not mirrored

* `png_process_data_pause` and `png_process_data_skip` (`pngpread.c:64-102`): the reference
  application calls neither.
* The text-chunk modes `PNG_READ_tEXt_MODE`, `PNG_READ_zTXt_MODE` and `PNG_READ_iTXt_MODE`
  (`pngpread.c:20-25`): nothing sets them in 1.6.59, so `process_mode` is never one of them, and
  `PNG_ERROR_MODE` neither; they fall into the `default:` of `pngpread.c:133`.
* The `png_ptr == NULL || info_ptr == NULL` tests (`pngpread.c:53-54`, `pngpread.c:110-111`): the
  state and the info struct are always there.
* The branch `PNG_HANDLE_AS_UNKNOWN_SUPPORTED` (`pngpread.c:258-267`) is in the code but is taken
  only if `png_chunk_unknown_handling` gives a non-zero method, that is only if the application
  called `png_set_keep_unknown_chunks` (`pngset.c:1600`), which the reference application never
  does: with no chunk list `png_handle_as_unknown` gives `PNG_HANDLE_CHUNK_AS_DEFAULT`, 0
  (`png.c:936-937`). The condition is `false` here, see `handleAsUnknown`.

## Choices

* `info_ptr->signature` is not a field of `PngStruct`: `pushReadSig` keeps the eight bytes in a
  local array, with the bytes that arrived put at `sig_bytes` as the C does
  (`pngpread.c:158-159`). `png_sig_cmp` reads only from `start` = `num_checked` on
  (`png.c:79-97`), so the bytes of earlier calls are never read. In the wrapped comparison
  (`num_to_check - 4` for fewer than four bytes is clamped to 8, then to `8 - start`,
  `png.c:84-94`) it also reads the bytes not yet arrived, which are 0 both here and in the C
  (`png_create_info_struct` clears the info struct, `png.c:385`), and that range already starts
  with the mismatching new bytes, so the result does not depend on them. The local array loses
  nothing.
* The C loop of `processData` is a `while`; here it is a tail-recursive function that is
  `partial`: how many rounds it takes is not bounded by the size of the input.
* `png_push_read_chunk` returns early at three places (`pngpread.c:196`, `pngpread.c:224`,
  `pngpread.c:278`) and in the `PNG_PUSH_SAVE_BUFFER_IF_*` macros; here that is `return` in the `do`
  block.
-/

namespace Png.Oracle.Push

open Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk Png.Oracle.Interlace
open Png.Oracle.Dispatch Png.Oracle.Rows
open Png.Oracle.Idat

/-- `png_push_read_sig` (`pngpread.c:147-178`): the signature bytes that have arrived, from the
saved bytes and the buffer, are compared with the PNG signature. A mismatch is "Not a PNG file" if
it is in the first four bytes (`num_to_check - 4` is a `size_t`: for fewer than four bytes it wraps
and the test covers the rest of the signature, `pngpread.c:164-166`), else "PNG file corrupted by
ASCII conversion". With all eight bytes the reader goes to chunk mode. -/
def pushReadSig {I : Zlib.Impl} : M I Unit := do
  let s ← get
  let numChecked : UInt64 := s.sigBytes.toUInt64
  let mut numToCheck : UInt64 := 8 - numChecked
  if s.bufferSize < numToCheck then
    numToCheck := s.bufferSize
  -- `pngpread.c:158-159`: into `info_ptr->signature`, at `num_checked`.
  let data ← fillBuffer numToCheck.toNat
  let signature := data.copySlice 0 (ByteArray.mk (Array.replicate 8 0)) numChecked.toNat
    data.size
  modify fun s => { s with sigBytes := (s.sigBytes.toUInt64 + numToCheck).toUInt8 }
  if sigCmp signature numChecked numToCheck != 0 then
    if numChecked < 4 && sigCmp signature numChecked (numToCheck - 4) != 0 then
      error "Not a PNG file"
    else
      error "PNG file corrupted by ASCII conversion"
  else
    if (← get).sigBytes >= 8 then
      modify fun s => { s with processMode := ProcessMode.chunk }

/-- Whether `png_chunk_unknown_handling` (`png.c:966-973`) gives a non-zero method for the chunk
(`pngpread.c:259`). It does only if the application called `png_set_keep_unknown_chunks`, which
the reference application never does (`png.c:936-937`), so it is `false`. -/
def handleAsUnknown : Bool := false

/-- `png_push_read_chunk` (`pngpread.c:180-288`): the header of the next chunk once eight bytes are
there (`PNG_HAVE_CHUNK_HEADER` keeps it read across calls), then by the chunk's name: IDAT checks
its place and goes to IDAT mode (`pngpread.c:203-230`), IHDR must have 13 bytes of data
(`pngpread.c:241-243`), IEND ends the reading, and what is left goes to `handleChunk` once the
chunk's data and CRC are all there. The first IDAT of the image starts the image
(`pngpread.c:269-279`). -/
def pushReadChunk {I : Zlib.Impl} : M I Unit := do
  if (← get).mode &&& Mode.haveChunkHeader == 0 then
    if (← saveBufferIfLt 8) then
      return
    let length ← readChunkHeader
    modify fun s => { s with
      pushLength := length
      mode := s.mode ||| Mode.haveChunkHeader }
  let chunkName := (← get).chunkName
  if chunkName == Name.IDAT then
    if (← get).mode &&& Mode.afterIdat != 0 then
      modify fun s => { s with mode := s.mode ||| Mode.haveChunkAfterIdat }
    -- `pngpread.c:212-217`: the image data needs its header and, for a palette image, its palette.
    let s ← get
    if s.mode &&& Mode.haveIhdr == 0 then
      error "Missing IHDR before IDAT"
    else if s.colorType == 3 && s.mode &&& Mode.havePlte == 0 then
      error "Missing PLTE before IDAT"
    modify fun s => { s with processMode := ProcessMode.idat }
    -- `pngpread.c:221-224`: an empty IDAT in the middle of a run of IDATs is skipped.
    let s ← get
    if s.mode &&& Mode.haveIdat != 0 then
      if s.mode &&& Mode.haveChunkAfterIdat == 0 then
        if s.pushLength == 0 then
          return
    modify fun s => { s with mode := s.mode ||| Mode.haveIdat }
    if (← get).mode &&& Mode.afterIdat != 0 then
      benignError "Too many IDATs found"
  else if (← get).mode &&& Mode.haveIdat != 0 then
    -- `pngpread.c:232-237`: set for every chunk after IDAT, the unknown ones too.
    modify fun s => { s with mode := s.mode ||| Mode.haveChunkAfterIdat ||| Mode.afterIdat }
  if chunkName == Name.IHDR then
    if (← get).pushLength != 13 then
      error "Invalid IHDR length"
    if (← saveBufferIfFull) then
      return
    let _ ← handleChunk (← get).pushLength
  else if chunkName == Name.IEND then
    if (← saveBufferIfFull) then
      return
    let _ ← handleChunk (← get).pushLength
    modify fun s => { s with processMode := ProcessMode.done }
    pushHaveEnd
  else if handleAsUnknown then
    -- `pngpread.c:258-267`: `png_handle_unknown` with the method `keep`.
    if (← saveBufferIfFull) then
      return
    let _ ← handleUnknown (← get).pushLength
    if chunkName == Name.PLTE then
      modify fun s => { s with mode := s.mode ||| Mode.havePlte }
  else if chunkName == Name.IDAT then
    -- `pngpread.c:269-279`: the first IDAT starts the image.
    modify fun s => { s with
      idatSize := s.pushLength
      processMode := ProcessMode.idat }
    pushHaveInfo
    modify fun s => { s with
      availOut := (pngRowbytes s.pixelDepth s.iwidth + 1).toUInt32 }
    return
  else
    if (← saveBufferIfFull) then
      return
    let _ ← handleChunk (← get).pushLength
  modify fun s => { s with mode := s.mode &&& ~~~Mode.haveChunkHeader }

/-- `png_process_some_data` (`pngpread.c:107-139`): what is done with the input depends on what the
reader was doing when it last ran out of data (`process_mode`). In a mode that reads nothing more
(after IEND) the input is thrown away (`pngpread.c:133-137`). -/
def processSomeData {I : Zlib.Impl} : M I Unit := do
  let mode := (← get).processMode
  if mode == ProcessMode.sig then
    pushReadSig
  else if mode == ProcessMode.chunk then
    pushReadChunk
  else if mode == ProcessMode.idat then
    pushReadIDAT
  else
    modify fun s => { s with bufferSize := 0 }

/-- The loop of `png_process_data` (`pngpread.c:58-61`): `png_process_some_data` while
`buffer_size` is not zero. -/
partial def processDataLoop {I : Zlib.Impl} : M I Unit := do
  if (← get).bufferSize != 0 then
    processSomeData
    processDataLoop

/-- `png_process_data` (`pngpread.c:49-62`): the application's piece of the input, `data`, becomes
the current buffer (`png_push_restore_buffer`, `pngpread.c:56`) and is processed until nothing is
left of it and of the saved bytes. -/
def processData {I : Zlib.Impl} (data : ByteArray) : M I Unit := do
  restoreBuffer data
  processDataLoop

end Png.Oracle.Push
