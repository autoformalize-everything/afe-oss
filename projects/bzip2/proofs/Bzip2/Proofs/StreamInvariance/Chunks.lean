import Bzip2.Proofs.StreamInvariance.Whole
import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output

/-!
# Stream invariance: a chunked decompression is one call with all the input (STUB)

STUB: statement only, owned by the fork that proves it.

Any run of `BZ2_bzDecompress` calls that reaches `BZ_STREAM_END` has reported, in all, what a
single call that is offered all the input and room enough for all the output reports, and has
consumed what it consumes: the loop `Decompress.loop` on the state `Whole.whole`, for some number
of passes and some room, ends in `BZ_STREAM_END` with the same bytes and the same position. The
parser's calls are cut by `Resume.run_extend` and `Resume.run_resume`, the output's by
`Output.run_spec`.
-/

namespace Bzip2.Proofs.StreamInvariance.Chunks

open Bzip2.Oracle Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Proofs.StreamInvariance.Whole

/-- A run of calls that reaches `BZ_STREAM_END` at its `k`-th step is one run of the loop on all
the input: it reports its bytes in all, and takes the bytes it takes, up to the same position. -/
theorem chunks_ref (small : Bool) (input : ByteArray) (requests : List (Nat × Nat)) (k : Nat)
    (h : ((Decompress.run small input requests).take k).getLast?.map Step.status =
      some .streamEnd) :
    ∃ (fuel room : Nat) (s' : State) (produced : ByteArray),
      loop fuel (whole small input) room ByteArray.empty = (.streamEnd, s', produced) ∧
        produced = output ((Decompress.run small input requests).take k) ∧
        s'.parser.pos = used ((Decompress.run small input requests).take k) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Chunks
