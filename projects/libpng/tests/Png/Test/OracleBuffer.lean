import Png.Oracle.Buffer

/-! Unit tests of `Png.Oracle.Buffer`: `png_push_restore_buffer`, `png_push_fill_buffer` and
`png_push_save_buffer` (`pngpread.c:290-401`) on small inputs, the growth of the save buffer
(`pngpread.c:352-381`), its overflow check, and the macros `PNG_PUSH_SAVE_BUFFER_IF_LT` and
`PNG_PUSH_SAVE_BUFFER_IF_FULL` (`pngpread.c:27-32`). -/

namespace Png.Test.OracleBuffer

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer

/-- A new read struct with the default configuration. -/
def fresh : PngStruct stored := PngStruct.init stored {}

/-- The state after `m` on a new read struct. -/
def after (m : M stored Unit) : PngStruct stored := (run m fresh).2

/-- What `m` gives on a new read struct, as a list of bytes, or `none` on an error. -/
def gives (m : M stored ByteArray) : Option (List UInt8) :=
  (run m fresh).1.toOption.map (·.toList)

/-- `n` bytes counting up from `start`. -/
def bytes (start n : Nat) : ByteArray := ⟨(Array.range n).map fun i => (start + i).toUInt8⟩

/- `restoreBuffer` makes the data the current buffer and counts it in `buffer_size`. -/
#guard (after (restoreBuffer (bytes 0 5))).bufferSize == 5
#guard (after (restoreBuffer (bytes 0 5))).currentBufferSize == 5
#guard (after (restoreBuffer (bytes 0 5))).currentBufferPtr == 0
#guard (after (restoreBuffer (bytes 0 5))).saveBufferSize == 0

/- `fillBuffer` reads in order and moves the pointer; `fillBuffer 0` takes nothing. -/
#guard gives (do restoreBuffer (bytes 0 5); let _ ← fillBuffer 2; fillBuffer 2) == some [2, 3]
#guard gives (do restoreBuffer (bytes 0 5); fillBuffer 0) == some []
#guard (after (do restoreBuffer (bytes 0 5); let _ ← fillBuffer 2)).currentBufferPtr == 2
#guard (after (do restoreBuffer (bytes 0 5); let _ ← fillBuffer 2)).bufferSize == 3
#guard gives (fillBuffer 4) == some []

/- `readData` is `fillBuffer`. -/
#guard gives (do restoreBuffer (bytes 0 5); let _ ← readData 1; readData 3) == some [1, 2, 3]

/-- Hand over `0..9`, read 4 bytes, save the other 6. -/
def saved : M stored Unit := do
  restoreBuffer (bytes 0 10)
  let _ ← fillBuffer 4
  saveBuffer

/- After the save: the 6 bytes are at the start of a buffer of `6 + 0 + 256` bytes, and
`buffer_size` is 0 until the next `restoreBuffer` counts them again (`pngpread.c:390`,
`pngpread.c:399`). -/
#guard (after saved).saveBufferSize == 6
#guard (after saved).saveBufferMax == 262
#guard (after saved).saveBuffer.size == 262
#guard (after saved).saveBuffer.toList.take 6 == [4, 5, 6, 7, 8, 9]
#guard (after saved).saveBufferPtr == 0
#guard (after saved).bufferSize == 0
#guard (after saved).currentBufferSize == 0
#guard (after (do saved; restoreBuffer (bytes 20 3))).bufferSize == 9

/- The saved bytes come first, across the two buffers. -/
#guard gives (do saved; restoreBuffer (bytes 20 3); fillBuffer 8) == some [4, 5, 6, 7, 8, 9, 20, 21]
#guard gives (do saved; restoreBuffer (bytes 20 3); fillBuffer 2) == some [4, 5]

/-- A second save while saved bytes are unread: they move to the start, the rest of the current
buffer goes after them, and the buffer does not grow if they fit. -/
def twice : M stored Unit := do
  saved
  restoreBuffer (bytes 20 3)
  let _ ← fillBuffer 2
  saveBuffer

#guard (after twice).saveBuffer.toList.take 7 == [6, 7, 8, 9, 20, 21, 22]
#guard (after twice).saveBufferSize == 7
#guard (after twice).saveBufferMax == 262
#guard gives (do twice; restoreBuffer (bytes 30 1); fillBuffer 9)
  == some [6, 7, 8, 9, 20, 21, 22, 30]

/-- A save that does not fit: the buffer grows to `save_buffer_size + current_buffer_size + 256`,
keeping the saved bytes. -/
def grown : M stored Unit := do
  saved
  restoreBuffer (bytes 100 300)
  saveBuffer

#guard (after grown).saveBufferMax == 6 + 300 + 256
#guard (after grown).saveBufferSize == 306
#guard (after grown).saveBuffer.toList.take 8 == [4, 5, 6, 7, 8, 9, 100, 101]
#guard (after grown).saveBuffer[305]! == (100 + 299 : Nat).toUInt8

/- Saving with nothing at all allocates nothing: `0 + 0 > 0` is false (`pngpread.c:352-353`). -/
#guard (after saveBuffer).saveBufferMax == 0
#guard (after saveBuffer).saveBuffer.size == 0

/- The overflow check of `pngpread.c:358-362`, with a forged `save_buffer_size`. -/
#guard (run (do
    restoreBuffer (bytes 0 1)
    modify fun s => { s with saveBufferSize := sizeMax - 200 }
    saveBuffer) fresh).1 matches .error ⟨"Potential overflow of save_buffer"⟩

/- `PNG_PUSH_SAVE_BUFFER_IF_LT`: saves and says "return" below `n`, else changes nothing. -/
#guard (run (do restoreBuffer (bytes 0 3); saveBufferIfLt 4) fresh).1 matches .ok true
#guard (run (do restoreBuffer (bytes 0 4); saveBufferIfLt 4) fresh).1 matches .ok false
#guard (after (do restoreBuffer (bytes 0 4); let _ ← saveBufferIfLt 4)).bufferSize == 4
#guard (after (do restoreBuffer (bytes 0 3); let _ ← saveBufferIfLt 4)).saveBufferSize == 3

/-- The chunk's length is `len`. -/
def withLength (len : UInt32) : M stored Unit := modify fun s => { s with pushLength := len }

/- `PNG_PUSH_SAVE_BUFFER_IF_FULL`: the chunk's data and CRC, `push_length + 4` bytes, must be
there. -/
#guard (run (do withLength 5; restoreBuffer (bytes 0 9); saveBufferIfFull) fresh).1
  matches .ok false
#guard (run (do withLength 5; restoreBuffer (bytes 0 8); saveBufferIfFull) fresh).1
  matches .ok true
/-- The state after `PNG_PUSH_SAVE_BUFFER_IF_FULL` with a chunk of 5 bytes and 8 bytes of
input. -/
def short : PngStruct stored :=
  after (do withLength 5; restoreBuffer (bytes 0 8); let _ ← saveBufferIfFull)

#guard short.saveBufferSize == 8 && short.bufferSize == 0

/- `push_length + 4` is computed in `png_uint_32` and wraps (`pngpread.c:27-29`). -/
#guard (run (do withLength 0xFFFFFFFF; restoreBuffer (bytes 0 3); saveBufferIfFull) fresh).1
  matches .ok false

end Png.Test.OracleBuffer
