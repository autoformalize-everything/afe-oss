import Bzip2.Oracle.Stream.Compress
import Bzip2.Proofs.StreamInvariance.Closing
import Bzip2.Oracle.Compress

/-!
# Stream invariance: `BZ_RUN` calls then `BZ_FINISH` write the stream `compress` writes (STUB)

STUB: statement only, owned by the fork that proves it.

With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work factor,
the resumable compressor closes the blocks `Blocks.split` makes of the bytes it has consumed (a
block is closed as soon as it is full, and `split` closes it before the next byte, or at the end
if it is full then; the last block, with the pending run, is closed at `BZ_FINISH`), and writes
them as `Stream.compress` does.
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- With `BZ_RUN` calls, then `BZ_FINISH` with no input left to give, and the default work
factor, the stream is the oracle's `compress` of the bytes consumed, however input and output are
cut. -/
theorem compress_run_chunks : ∀ (level : Nat) (input : ByteArray)
    (requests : List (Action × Nat × Nat)) (k : Nat),
    (∀ r ∈ requests, r.1 = .run ∨ (r.1 = .finish ∧ r.2.1 = 0)) →
    ((Compress.run level 0 input requests).take k).getLast?.map Step.status = some .streamEnd →
    compress level (input.extract 0 (used ((Compress.run level 0 input requests).take k))) =
      .ok (output ((Compress.run level 0 input requests).take k)) := by
  sorry

end Bzip2.Proofs.StreamInvariance.RunChunks
