import Png.Oracle.Zlib
import Png.Decoder.Zlib

/-!
# Real zlib behind the oracle's and the decoder's abstract inflate

This module implements `Png.Oracle.Zlib.Impl` and `Png.Decoder.Zlib.Inflate` with the system zlib
through `fuzz/ffi/zlib_shim.c`. The spec defines a separate type, `Png.Spec.Zlib.Inflate`, with
the same call semantics as the decoder's interface (`docs/PLAN.md`, "zlib"). Only the FFI build
(`lake build PngFfi:static` in `fuzz/build.sh`) needs the shim.

## What the shim does

`Stream` is an external object holding a `z_stream`. With the default configuration and system
zlib, libpng's progressive reader uses zero window bits (`pngrutil.c:461-475`), starting with
`inflateInit2` and resetting with `inflateReset2` (`pngrutil.c:482-501`). The shim does the same.

Each `inflate` or `step` calls `inflate(strm, Z_SYNC_FLUSH)` directly once. The progressive IDAT
loop requests this flush mode through `PNG_INFLATE` (`pngpread.c:541`, `pngpriv.h:1725-1729`).
Its wrapper checks the first byte and can return `Z_DATA_ERROR` before calling zlib if the high
nibble exceeds seven (`pngrutil.c:530-545`). That libpng check is outside the shim.

The reader tests `avail_in` to continue the loop and to detect leftover input
(`pngpread.c:515-516`, `pngpread.c:604-605`). It checks the return code for failure
(`pngpread.c:544-567`), then uses `next_out` and `avail_out` to detect output and a complete row
(`pngpread.c:569-592`). The shim subtracts the remaining `avail_in` and `avail_out` from the
original window sizes to get the input consumed and output written. It returns the output as a
`ByteArray` and exposes the return code, input count and `z_stream.msg` through `Stream.ret`,
`Stream.used` and `Stream.msg`. For example, libpng reports `msg` on a failed IDAT stream claim
(`pngrutil.c:4684-4685`) and on zTXt decompression failure (`pngrutil.c:2559-2563`).

To keep both interfaces pure, the shim updates an exclusive stream in place
(`lean_is_exclusive`) and uses `inflateCopy` for a shared state. The initial state is a shared
constant, so a linear run copies the empty stream once and reuses its own stream thereafter.

## The two interfaces

* `real : Png.Oracle.Zlib.Impl` reports the call as zlib does: `Code` is the return code
  (`codeOfInt`), `used`, `out`, and `msg` as the `z_stream` says them.
* `inflate : Png.Decoder.Zlib.Inflate` maps `Z_STREAM_END` to `streamEnd` and both `Z_OK` and
  `Z_BUF_ERROR` (no progress) to `needMore`. Every other return code, including `Z_NEED_DICT`,
  becomes `dataError`. The input and output are lists.

## Choices

* The shim clips each window to `UINT_MAX` to fit zlib's `avail_in` and `avail_out` and allocates
  the requested output room up to that limit. The progressive reader casts the input size and
  row buffer size to `uInt` (`pngpread.c:510`, `pngpread.c:528-529`). Its current input window
  fits because the reader limits it to the remaining IDAT bytes (`pngpread.c:460-478`) and a
  chunk holds at most `2^31 - 1` bytes (`png-3.md §5.3`).
* `codeOfInt` covers all zlib return codes and treats an unknown value as `Code.streamError`.
* The interfaces have no way to report failure to allocate, initialize, copy or reset a stream.
  The shim ends the process in those cases. A failure returned by `inflate` itself is a result.
-/

namespace Png.Ffi.Zlib

open Png.Oracle.Zlib (Code Step Impl)
open Png.Decoder.Zlib (Inflate Inflated Status)

/-- The type behind `Stream`: the external object of the C shim. -/
private opaque StreamPointed : NonemptyType

/-- A zlib inflate stream: an external object holding a `z_stream` and what its last `inflate`
call returned. It is created by `init`, and freed (`inflateEnd`) when the last reference to it is
dropped. -/
def Stream : Type := StreamPointed.type

instance : Nonempty Stream := StreamPointed.property

/-- A stream as `inflateInit2(strm, 0)` creates it (`pngrutil.c:482-501`). The argument is ignored:
it makes the export a function of the shim, which is called once for `init`. -/
@[extern "png_zlib_init"]
opaque Stream.new (_ : Unit) : Stream

/-- `inflateReset2(strm, 0)` on the stream (`pngrutil.c:482-489`): in place if the object is not
shared, on a copy otherwise. -/
@[extern "png_zlib_reset"]
opaque Stream.reset (s : Stream) : Stream

/-- One direct `inflate(strm, Z_SYNC_FLUSH)` call on the stream, with the input `input`
and room for `room` bytes of output: the stream after the call, and the bytes the call wrote. In
place if the object is not shared, on an `inflateCopy` otherwise. What else the call did is read
from the stream it returns with `Stream.ret`, `Stream.used` and `Stream.msg`. -/
@[extern "png_zlib_call"]
opaque Stream.call (s : Stream) (input : @& ByteArray) (room : @& Nat) : Stream × ByteArray

/-- The return code of the last `inflate` call on the stream (`Z_OK` before the first). -/
@[extern "png_zlib_ret"]
opaque Stream.ret (s : @& Stream) : Int32

/-- The bytes of input the last `inflate` call on the stream consumed: the window it was given
less `avail_in` after the call. -/
@[extern "png_zlib_used"]
opaque Stream.used (s : @& Stream) : UInt32

/-- `z_stream.msg` of the stream: zlib's text for the last error, if there is one. -/
@[extern "png_zlib_msg"]
opaque Stream.msg (s : @& Stream) : Option String

/-- The `Code` of the C value `n` of a zlib return code (`zlib.h`: `Z_OK` is 0, `Z_STREAM_END` 1,
`Z_NEED_DICT` 2, and the errors are `-1` to `-6`). `Z_STREAM_ERROR` (`-2`) and any value that is
no return code are `Code.streamError`; `inflate` gives no value outside `-6` to `2`. -/
def codeOfInt (n : Int) : Code :=
  if n = 0 then .ok
  else if n = 1 then .streamEnd
  else if n = 2 then .needDict
  else if n = -1 then .errno
  else if n = -3 then .dataError
  else if n = -4 then .memError
  else if n = -5 then .bufError
  else if n = -6 then .versionError
  else .streamError

/-- What one call did, in the oracle's terms: the return code, the input used, the bytes written
and `z_stream.msg`. -/
def step (s : Stream) (input : ByteArray) (room : Nat) : Step × Stream :=
  let (s, out) := Stream.call s input room
  ({ code := codeOfInt s.ret.toInt, used := s.used.toNat, out := out, msg := s.msg }, s)

/-- zlib as the oracle's `Png.Oracle.Zlib.Impl`: `inflateInit2(strm, 0)`, `inflateReset2(strm, 0)`
and `inflate(strm, Z_SYNC_FLUSH)` on a `z_stream`. -/
def real : Impl where
  State := Stream
  init := Stream.new ()
  reset := Stream.reset
  inflate := step

/-- The decoder's `Status` for a zlib return code. `Z_STREAM_END` ended the stream, `Z_OK` and
`Z_BUF_ERROR` (no progress) stopped it unfinished, and any other return code is corrupt data. -/
def statusOfCode (c : Code) : Status :=
  match c with
  | .streamEnd => .streamEnd
  | .ok | .bufError => .needMore
  | _ => .dataError

/-- The decoder's `Inflate` implementation uses the same stream and the same
`inflate(strm, Z_SYNC_FLUSH)` call as `real`, with the result expressed as `Inflated`. -/
def inflate : Inflate where
  State := Stream
  init := Stream.new ()
  step := fun s input room =>
    let (s, out) := Stream.call s (List.toByteArray input) room
    ({ out := out.toList, used := s.used.toNat,
       status := statusOfCode (codeOfInt s.ret.toInt) }, s)

end Png.Ffi.Zlib
