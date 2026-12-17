import Png.Oracle.Zlib
import Png.Decoder.Zlib

/-!
# Real zlib behind the oracle's and the decoder's abstract inflate

The oracle (`Png.Oracle.Zlib.Impl`) and the spec and the decoder (`Png.Decoder.Zlib.Inflate`) take
an abstract incremental `inflate` (`docs/PLAN.md`, "zlib"); this module is the one place where the
system zlib comes in, through the C shim `fuzz/ffi/zlib_shim.c`. Nothing here is proved, and no
executable that `lake test` runs imports it: it is built with `lake build PngFfi:static` for the
fuzzers (`fuzz/build.sh`).

## What the shim does

`Stream` is an external object holding a zlib `z_stream` (its `inflate_state` with it). The four
calls the abstract interfaces need are:

* `init`: `inflateInit2(strm, 0)`, which is how libpng starts the stream (`pngrutil.c:482-501`,
  with `window_bits` 0: `pngrutil.c:462-475`);
* `reset`: `inflateReset2(strm, 0)`, how libpng starts it again (`pngrutil.c:482-489`);
* `inflate`/`step`: one `inflate(strm, Z_SYNC_FLUSH)` call, as `png_process_IDAT_data` makes it
  (`pngpread.c:541`, through `PNG_INFLATE`, `pngpriv.h:1729`), with the input and the room for
  output it is given.

The interfaces are pure: a state may be used again after a call has been made from it, and then
gives the same results. The shim makes the call in place on the stream when the state object is not
shared (`lean_is_exclusive`: a run that uses each state once, as the oracle's does, copies nothing)
and on an `inflateCopy` of it when it is, so no call changes the state another reference sees.
`init` is one object that every use shares (a constant of this module), so the first call from it
copies a stream that has read nothing yet.

What a call did is what libpng reads of the `z_stream` afterwards: the return code, `avail_in`
(the input used: the input window minus what is left) and `avail_out` (the bytes written: the room
minus what is left), as the IDAT loop reads them (`pngpread.c:541-598`), and `msg`, which the
iCCP handler (`pngrutil.c:1507-1534`), the zTXt handler (`pngrutil.c:2559`) and the iTXt handler
(`pngrutil.c:2675`) report, as does a failed `png_inflate_claim` (`pngrutil.c:4684-4685`). The shim
keeps the return code and the input used in the stream object, and gives the output as a
`ByteArray`; `Stream.ret`, `Stream.used` and `Stream.msg` read them back.

## The two interfaces

* `real : Png.Oracle.Zlib.Impl` reports the call as zlib does: `Code` is the return code
  (`codeOfInt`), `used`, `out`, and `msg` as the `z_stream` says them.
* `inflate : Png.Decoder.Zlib.Inflate` reads the same call as the spec's `Status`: `Z_STREAM_END`
  is `streamEnd`, `Z_OK` and `Z_BUF_ERROR` (a call that made no progress) are `needMore`, and every
  other return code, `Z_NEED_DICT` included, is `dataError`. The input and the output are lists.

## Choices

* The input window and the room are cut to `unsigned int` (`avail_in`, `avail_out`). libpng casts
  what it gives zlib to `uInt` as well (`pngpread.c:510` for the input, `pngpread.c:528-529` for
  the room), which wraps at `2^32`, where the shim clips; the two differ only for a window above
  `2^32 - 1` bytes, and libpng gives none: a call gets at most what is left of the chunk, a
  `png_uint_32` (`pngpread.c:460-478`), and a chunk holds at most `2^31 - 1` bytes
  (`png-3.md §5.3`). A caller of the shim that gives more than `2^32 - 1` bytes gets the call on
  the first `2^32 - 1`, and one that asks for room for more has it clipped to that. The shim
  allocates the room it is given, so the callers ask for no more than the image needs.
* A return value that is no zlib return code is `Code.streamError` in `codeOfInt`, as
  `Z_STREAM_ERROR` is; `inflate` gives neither `Z_ERRNO` nor `Z_VERSION_ERROR`, which are in the
  table all the same, and no value outside it.
* An allocation failure (of the stream object, or `Z_MEM_ERROR` from `inflateInit2` or
  `inflateCopy`) ends the process (`lean_internal_panic_out_of_memory`, and `lean_internal_panic`
  for `inflateInit2`), and so does a failure of `inflateReset2`, which cannot happen on a stream
  that was initialized: the interfaces have no way to report either.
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

/-- One `inflate(strm, Z_SYNC_FLUSH)` call (`pngpread.c:541`) on the stream, with the input `input`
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

/-- The spec's `Status` of a zlib return code: `Z_STREAM_END` ended the stream, `Z_OK` and
`Z_BUF_ERROR` (no progress) stopped it unfinished, and any other return code is corrupt data. -/
def statusOfCode (c : Code) : Status :=
  match c with
  | .streamEnd => .streamEnd
  | .ok | .bufError => .needMore
  | _ => .dataError

/-- zlib as the spec's and the decoder's `Png.Decoder.Zlib.Inflate`: the same stream and the same
`inflate(strm, Z_SYNC_FLUSH)` call as `real`, its result read as `Inflated`. -/
def inflate : Inflate where
  State := Stream
  init := Stream.new ()
  step := fun s input room =>
    let (s, out) := Stream.call s (List.toByteArray input) room
    ({ out := out.toList, used := s.used.toNat,
       status := statusOfCode (codeOfInt s.ret.toInt) }, s)

end Png.Ffi.Zlib
