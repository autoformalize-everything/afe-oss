import Bzip2.Proofs.StreamInvariance.Whole
import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Header
import Bzip2.Proofs.StreamInvariance.Symbols
import Bzip2.Proofs.StreamInvariance.Output
import Bzip2.Oracle.Decompress

/-!
# Stream invariance: one call with all the input decodes as the one-shot decoder does (STUB)

STUB: statement only, owned by the fork that proves it.

The loop `Decompress.loop` on the decompressor that has all its input (`Whole.whole`), when it
ends in `BZ_STREAM_END`, has reported the bytes of `decompressStream input` and taken the bytes
that it takes. The parser's arms are read as the oracle's `readHeader`, `Header.parse`,
`Symbols.decode` and `blocks` read (`Header`, `Symbols`), the output stage's passes as `unRLE`
writes (`Output`).
-/

namespace Bzip2.Proofs.StreamInvariance.Single

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Proofs.StreamInvariance.Whole

/-- If the loop on all the input ends in `BZ_STREAM_END`, its bytes and position are what the
one-shot decoder of the first stream returns. -/
theorem single_ref (small : Bool) (input : ByteArray) (fuel room : Nat) (s' : State)
    (produced : ByteArray)
    (h : loop fuel (whole small input) room ByteArray.empty = (.streamEnd, s', produced)) :
    decompressStream input = .ok (produced, s'.parser.pos) := by
  sorry

end Bzip2.Proofs.StreamInvariance.Single
