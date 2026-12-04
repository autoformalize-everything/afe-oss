import Png.Oracle.State

/-!
# The progressive reader's input buffering

The input side of the progressive reader (`png_process_data`, `pngpread.c`) of libpng 1.6.59 in
its default `pnglibconf.h` configuration: the bytes the application has handed to the current
`png_process_data` call (`current_buffer`) and the bytes libpng saved from earlier calls
(`save_buffer`). These are the only functions that touch the buffer fields of `PngStruct`.

It mirrors:

* `png_push_restore_buffer` (`pngpread.c:393-401`) as `restoreBuffer`;
* `png_push_fill_buffer` (`pngpread.c:290-331`) as `fillBuffer`;
* `png_push_save_buffer` (`pngpread.c:333-391`) as `saveBuffer`;
* `png_read_data` (`pngrio.c:30-40`) as `readData`: `png_set_progressive_read_fn`
  (`pngpread.c:922-935`) makes `png_push_fill_buffer` the read function of a progressive read
  struct, so `readData` is `fillBuffer`;
* the macros `PNG_PUSH_SAVE_BUFFER_IF_FULL` and `PNG_PUSH_SAVE_BUFFER_IF_LT`
  (`pngpread.c:27-32`) as `saveBufferIfFull` and `saveBufferIfLt`.

## Choices

* The pointers `save_buffer_ptr` and `current_buffer_ptr` are offsets (`UInt64`) into the
  `ByteArray`s `saveBuffer` and `currentBuffer`, and the sizes are `size_t` (`UInt64`) as in C,
  with C's wrapping arithmetic.
* `saveBuffer` holds `save_buffer_max` bytes, as the C allocation does: the saved bytes are at
  its start, after them zeros from the allocation or bytes already read (C's are indeterminate
  there; nothing reads them). An empty `saveBuffer` is C's `NULL`: it is empty until the first
  allocation, which is at least 256 bytes long.
* Allocation does not fail: `png_malloc_warn` always gives the buffer, so `"Insufficient memory
  for save_buffer"` (`pngpread.c:369-373`) is never raised. The overflow check before it,
  `"Potential overflow of save_buffer"` (`pngpread.c:358-362`), is kept with its arithmetic.
* `fillBuffer n` gives the bytes it copied instead of writing into a caller's buffer of `n`
  bytes. Like the C function it does not check that `n` bytes are there (its callers check
  `buffer_size` first): with fewer it gives what there is, a shorter array, where C would leave
  the rest of the caller's buffer as it was.
* A `Nat` length is taken as `size_t` (`Nat.toUInt64`); the lengths libpng asks for are small.

## Edge cases

* `png_push_fill_buffer` takes from the saved bytes first (`pngpread.c:299-315`), then from the
  current buffer (`pngpread.c:316-330`), so bytes saved by one `png_process_data` call come before
  the next call's data.
* `png_push_save_buffer` first moves the unread saved bytes to the start of the save buffer
  (`pngpread.c:336-351`), then grows it to `save_buffer_size + current_buffer_size + 256` if they
  and the current buffer do not fit (`pngpread.c:352-381`), then appends what is left of the
  current buffer (`pngpread.c:382-388`); afterwards `buffer_size` is 0 (`pngpread.c:390`), even
  though `save_buffer_size` bytes are saved: `png_push_restore_buffer` counts them again
  (`pngpread.c:399`).
* `"save_buffer error"` (`pngpread.c:377-378`), saved bytes without a save buffer, cannot
  happen (bytes are saved only into an allocated buffer), but it is kept as the C has it.
* `PNG_PUSH_SAVE_BUFFER_IF_FULL` compares `push_length + 4`, computed in `png_uint_32` (so it
  wraps for a length above `2^32 - 5`), with `buffer_size` (`pngpread.c:27-29`).
-/

namespace Png.Oracle.Buffer

open Png.Oracle Png.Oracle.State

/-- `PNG_SIZE_MAX` (`png.h:649`): the largest `size_t` of the 64-bit build the oracle mirrors. -/
def sizeMax : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `png_push_restore_buffer` (`pngpread.c:393-401`): `data`, handed over by `png_process_data`,
becomes the current buffer, and `buffer_size` counts it and the saved bytes. -/
def restoreBuffer {I : Zlib.Impl} (data : ByteArray) : M I Unit :=
  modify fun s =>
    { s with
      currentBuffer := data
      currentBufferSize := data.size.toUInt64
      bufferSize := data.size.toUInt64 + s.saveBufferSize
      currentBufferPtr := 0 }

/-- `png_push_fill_buffer` (`pngpread.c:290-331`): the next `length` bytes of input, the saved
bytes first, then the current buffer's, taken out of both. It gives fewer if there are fewer. -/
def fillBuffer {I : Zlib.Impl} (length : Nat) : M I ByteArray := do
  let mut length := length.toUInt64
  let mut buffer := ByteArray.empty
  let s ← get
  if s.saveBufferSize != 0 then
    let saveSize := if length < s.saveBufferSize then length else s.saveBufferSize
    buffer := s.saveBuffer.copySlice s.saveBufferPtr.toNat buffer buffer.size saveSize.toNat
    length := length - saveSize
    set { s with
      bufferSize := s.bufferSize - saveSize
      saveBufferSize := s.saveBufferSize - saveSize
      saveBufferPtr := s.saveBufferPtr + saveSize }
  let s ← get
  if length != 0 && s.currentBufferSize != 0 then
    let saveSize := if length < s.currentBufferSize then length else s.currentBufferSize
    buffer := s.currentBuffer.copySlice s.currentBufferPtr.toNat buffer buffer.size saveSize.toNat
    set { s with
      bufferSize := s.bufferSize - saveSize
      currentBufferSize := s.currentBufferSize - saveSize
      currentBufferPtr := s.currentBufferPtr + saveSize }
  return buffer

/-- `png_push_save_buffer` (`pngpread.c:333-391`): what is left of the current buffer is kept in
the save buffer, after the saved bytes not read yet, for the next `png_process_data` call. -/
def saveBuffer {I : Zlib.Impl} : M I Unit := do
  let s ← get
  -- `pngpread.c:336-351`: the unread saved bytes move to the start.
  if s.saveBufferSize != 0 then
    if s.saveBufferPtr != 0 then
      set { s with
        saveBuffer := s.saveBuffer.copySlice s.saveBufferPtr.toNat s.saveBuffer 0
          s.saveBufferSize.toNat }
  let s ← get
  -- `pngpread.c:352-381`: a larger buffer if they and the current buffer do not fit.
  if s.saveBufferSize + s.currentBufferSize > s.saveBufferMax then
    if s.saveBufferSize > sizeMax - (s.currentBufferSize + 256) then
      error "Potential overflow of save_buffer"
    let newMax := s.saveBufferSize + s.currentBufferSize + 256
    let oldBuffer := s.saveBuffer
    -- `png_malloc_warn` does not fail here.
    let mut saveBuffer := ByteArray.mk (Array.replicate newMax.toNat 0)
    if oldBuffer.size != 0 then
      saveBuffer := oldBuffer.copySlice 0 saveBuffer 0 s.saveBufferSize.toNat
    else if s.saveBufferSize != 0 then
      error "save_buffer error"
    set { s with saveBuffer := saveBuffer, saveBufferMax := newMax }
  let s ← get
  -- `pngpread.c:382-388`: what is left of the current buffer goes after them.
  if s.currentBufferSize != 0 then
    set { s with
      saveBuffer := s.currentBuffer.copySlice s.currentBufferPtr.toNat s.saveBuffer
        s.saveBufferSize.toNat s.currentBufferSize.toNat
      saveBufferSize := s.saveBufferSize + s.currentBufferSize
      currentBufferSize := 0 }
  modify fun s => { s with saveBufferPtr := 0, bufferSize := 0 }

/-- `png_read_data` (`pngrio.c:30-40`) of a progressive read struct: its read function is
`png_push_fill_buffer` (`pngpread.c:934`), so this is `fillBuffer`. -/
def readData {I : Zlib.Impl} (length : Nat) : M I ByteArray :=
  fillBuffer length

/-- `PNG_PUSH_SAVE_BUFFER_IF_LT(N)` (`pngpread.c:30-32`): `true` if fewer than `n` bytes are
there, after saving them; the caller then returns. -/
def saveBufferIfLt {I : Zlib.Impl} (n : Nat) : M I Bool := do
  if (← get).bufferSize < n.toUInt64 then
    saveBuffer
    return true
  return false

/-- `PNG_PUSH_SAVE_BUFFER_IF_FULL` (`pngpread.c:27-29`): `true` if the current chunk's data and
its CRC (`push_length + 4` bytes) are not all there, after saving what is; the caller then
returns. -/
def saveBufferIfFull {I : Zlib.Impl} : M I Bool := do
  let s ← get
  if (s.pushLength + 4).toUInt64 > s.bufferSize then
    saveBuffer
    return true
  return false

end Png.Oracle.Buffer
