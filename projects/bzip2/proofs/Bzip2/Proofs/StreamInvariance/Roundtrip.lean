import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.StreamInvariance.Closing

/-!
# Stream invariance: whatever the calls, a compressed stream decompresses to what it consumed (STUB)

STUB: statement only, owned by the fork that proves it.

The resumable compressor (`Bzip2.Oracle.Stream.Compress`) closes a block as soon as it is full,
and on `BZ_FLUSH` and `BZ_FINISH` when all the input promised has been taken; it keeps the bits of
the last write of each closing until the next. Whatever the calls, the bytes it has reported when a
call returns `BZ_STREAM_END` are the bits of the header, the blocks it closed and the trailer, and
those blocks decode (run-length stage, `Bzip2.Proofs.Rle.Split`) to the input it has consumed:
`Closing.closeBlock_spec` for each closing, and `BlockBits.decompressStream_stream` for the
whole stream.
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- Whatever the calls, a compressed stream that reaches `BZ_STREAM_END` decompresses to the
bytes it consumed, and is exactly one stream. -/
theorem compress_roundtrip : ∀ (level workFactor : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    ((Compress.run level workFactor input requests).take k).getLast?.map Step.status =
      some .streamEnd →
    decompressStream (output ((Compress.run level workFactor input requests).take k)) =
      .ok (input.extract 0 (used ((Compress.run level workFactor input requests).take k)),
        (output ((Compress.run level workFactor input requests).take k)).size) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Roundtrip
