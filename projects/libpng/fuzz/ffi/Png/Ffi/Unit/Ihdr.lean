import Png.Oracle.Ihdr
import Png.Ffi.Unit.Bytes

/-!
# The unit harness `ihdr`, Lean side: `png_check_IHDR` against `Png.Oracle.Ihdr.checkIHDR`

`fuzz/unit/ihdr_diff.c` runs libpng's `png_check_IHDR` (`png.c:1960-2122`) and, through
`png_unit_lean_ihdr` below, the oracle's `checkIHDR` on the same header and the same limits, each
on a fresh read struct, and compares whether the check raised `png_error` and the warnings it gave.

## The call

The argument is nine 32-bit little-endian words (`Png.Ffi.Unit.Bytes`): the width, the height, the
bit depth, the colour type, the interlace method, the compression method, the filter method, the
user width limit and the user height limit (what `png_set_user_limits` was given). A word is read
as the `UInt32`, or as the `UInt8` its low byte makes for the fields that are a byte in the C's
`png_set_IHDR` and in the chunk; the harness passes bytes. A shorter argument reads as 0 past its
end.

## The result

A `ByteArray`: one byte that is 1 if the check raised `png_error` and 0 if it returned, then the
warnings in the order they were given, each as a word (its length in bytes) and its UTF-8 text.
The harness writes the same bytes for libpng's recording of its warning function.

## Choices

* The read struct is `PngStruct.init` with a `Config` whose only change is the two limits, as
  `png_create_read_struct` and `png_set_user_limits` give them (`pngset.c:1869-1885`). The zlib
  interface is never called by `checkIHDR`; `Png.Oracle.Zlib.stored` stands in for it.
* The result keeps only the `Event.warning`s of the run: `checkIHDR` emits nothing else but its
  `Event.error`, which the `Except` result reports.
-/

namespace Png.Ffi.Unit.Ihdr

open Png.Oracle Png.Ffi.Unit

/-- The word `i` of `ws`, 0 past its end. -/
def arg (ws : Array Nat) (i : Nat) : Nat :=
  ws[i]?.getD 0

/-- What the oracle's `checkIHDR` does on the header and limits `b` holds (see the module doc):
the error byte, then the warnings, each as its length and its text. -/
def check (b : ByteArray) : ByteArray :=
  let ws := Bytes.words b
  let cfg : State.Config :=
    { maxWidth := (arg ws 7).toUInt32, maxHeight := (arg ws 8).toUInt32 }
  let (r, s) := State.run
    (Ihdr.checkIHDR (I := Zlib.stored) (arg ws 0).toUInt32 (arg ws 1).toUInt32 (arg ws 2).toUInt8
      (arg ws 3).toUInt8 (arg ws 4).toUInt8 (arg ws 5).toUInt8 (arg ws 6).toUInt8)
    (State.PngStruct.init Zlib.stored cfg)
  let failed : UInt8 := match r with
    | .ok _ => 0
    | .error _ => 1
  s.events.foldl
    (fun out e => match e with
      | .warning m => Bytes.pushWord out m.utf8ByteSize ++ m.toUTF8
      | _ => out)
    (ByteArray.empty.push failed)

/-- `check`, for `fuzz/unit/ihdr_diff.c`. -/
@[export png_unit_lean_ihdr]
def exportCheck (b : ByteArray) : ByteArray :=
  check b

end Png.Ffi.Unit.Ihdr
