import Bzip2.Oracle.Stream.Decompress

/-!
# Stream invariance: the decompressor that has all its input

`whole small input` is the decompressor after Init, with the whole of `input` as the parser's
window. A single call that is offered all the input is the run of `Decompress.loop` on it, and
the chunked runs of `Decompress.run` are compared with it (`Bzip2.Proofs.StreamInvariance.Chunks`)
and it is compared with the one-shot decoder (`Bzip2.Proofs.StreamInvariance.Single`).
-/

namespace Bzip2.Proofs.StreamInvariance.Whole

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress

/-- The decompressor after Init (`Decompress.init`), with all of `input` as the parser's window
and no allocation to fail. -/
def whole (small : Bool) (input : ByteArray) : State :=
  { stage := .parsing,
    parser := { Machine.State.init small with inp := input, pos := 0, inEnd := input.size },
    out := Output.State.empty, combinedCrc := 0 }

end Bzip2.Proofs.StreamInvariance.Whole
