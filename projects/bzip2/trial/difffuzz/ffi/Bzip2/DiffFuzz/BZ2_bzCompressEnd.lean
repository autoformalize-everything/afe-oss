import Bzip2.Oracle.Stream.Compress
import Bzip2.Ffi.Unit.Bytes

/-!
The allocator result of `BZ2_bzCompressEnd` (`bzlib.c:476-479`), for the differential
fuzzer in `trial/difffuzz/BZ2_bzCompressEnd.c`. The wrapper supplies a fixed compressor
state because `Compress.close` ignores that argument.
-/

namespace Bzip2.DiffFuzz.BZ2_bzCompressEnd

open Bzip2.Oracle.Stream
open Bzip2.Ffi.Unit

/-- The allocator after `Compress.close`. Each natural uses two 32-bit words, low first.
The result contains the live count, the failure option tag, and the failure countdown
(zero for `none`). -/
@[export bzip2_difffuzz_lean_compress_close]
def close (liveLo liveHi hasFail failLo failHi : UInt32) : ByteArray :=
  let live := liveLo.toNat + (liveHi.toNat <<< 32)
  let failIn := if hasFail == 0 then none else some (failLo.toNat + (failHi.toNat <<< 32))
  let a := Compress.close { level := 1, workFactor := 30 } { live, failIn }
  let countdown := a.failIn.getD 0
  Bytes.ofNats #[a.live % 2 ^ 32, a.live / 2 ^ 32, if a.failIn.isSome then 1 else 0,
    countdown % 2 ^ 32, countdown / 2 ^ 32]

end Bzip2.DiffFuzz.BZ2_bzCompressEnd
