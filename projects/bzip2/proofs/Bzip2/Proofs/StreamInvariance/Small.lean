import Bzip2.Oracle.Stream.Decompress
import Bzip2.Proofs.StreamInvariance.Resume
import Bzip2.Proofs.StreamInvariance.Output

/-!
# Stream invariance: small and fast mode answer alike (STUB)

STUB: statement only, owned by the fork that proves it.

The two modes differ in the arrays the decompressor keeps and in how the output loop looks ahead
and when it reports a corrupt block. Neither shows unless a call reports `BZ_DATA_ERROR`: the
parser's calls are those of `Resume.run_core`, the output loops those of `Output.run_spec`, and
the two runs stay in step.
-/

namespace Bzip2.Proofs.StreamInvariance.Small

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- Small and fast mode answer every call the same way (status, consumed, output) as long as
neither reports `BZ_DATA_ERROR`. -/
theorem small_agrees : ∀ (input : ByteArray) (requests : List (Nat × Nat)),
    (∀ s ∈ Decompress.run true input requests, s.status ≠ .dataError) →
    (∀ s ∈ Decompress.run false input requests, s.status ≠ .dataError) →
    (Decompress.run true input requests).map (fun s => (s.status, s.consumed, s.produced.toList)) =
      (Decompress.run false input requests).map
        (fun s => (s.status, s.consumed, s.produced.toList)) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Small
