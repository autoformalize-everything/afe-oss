import Png.Oracle.Buffer

/-!
What task `libpng/oracle/buffer` provides: the progressive reader's input buffering, `png_process_data`'s
side of `png_push_fill_buffer` (`pngpread.c:290-401`): the data the application has handed over and the
bytes libpng saved from the previous call.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Buffer

#check (restoreBuffer : ByteArray → M stored Unit)
#check (saveBuffer : M stored Unit)
#check (fillBuffer : Nat → M stored ByteArray)
#check (readData : Nat → M stored ByteArray)
#check (saveBufferIfLt : Nat → M stored Bool)
#check (saveBufferIfFull : M stored Bool)

def init : PngStruct stored := PngStruct.init stored {}

/- `png_push_restore_buffer` then `png_push_fill_buffer`: the bytes come out in order and `buffer_size` counts
what is left. -/
def got (n : Nat) : Option (List UInt8) × Nat :=
  let r := run (do restoreBuffer ⟨#[1, 2, 3, 4, 5, 6, 7]⟩; fillBuffer n) init
  (r.1.toOption.map (·.toList), r.2.bufferSize.toNat)

#guard got 3 == (some [1, 2, 3], 4)
#guard got 7 == (some [1, 2, 3, 4, 5, 6, 7], 0)

/- `fillBuffer` does not check that there is enough data (the callers do): it gives what there is. -/
#guard got 9 == (some [1, 2, 3, 4, 5, 6, 7], 0)

/- Save what is left, hand over more: the saved bytes come first (`pngpread.c:299-315`). -/
def later : Option (List UInt8) × Nat × Nat :=
  let r := run (do
      restoreBuffer ⟨#[1, 2, 3, 4, 5, 6, 7]⟩
      let _ ← fillBuffer 3
      saveBuffer
      restoreBuffer ⟨#[8, 9]⟩
      fillBuffer 5) init
  (r.1.toOption.map (·.toList), r.2.bufferSize.toNat, r.2.saveBufferSize.toNat)

#guard later == (some [4, 5, 6, 7, 8], 1, 0)

/- `PNG_PUSH_SAVE_BUFFER_IF_LT(8)` (`pngpread.c:30-32`): with fewer than 8 bytes it saves them all and says
"return". -/
def ifLt (n : Nat) (data : List UInt8) : Bool × Nat × Nat :=
  let r := run (do restoreBuffer ⟨data.toArray⟩; saveBufferIfLt n) init
  (r.1.toOption.getD false, r.2.bufferSize.toNat, r.2.saveBufferSize.toNat)

#guard ifLt 8 [1, 2, 3] == (true, 0, 3)
#guard ifLt 8 [1, 2, 3, 4, 5, 6, 7, 8] == (false, 8, 0)
