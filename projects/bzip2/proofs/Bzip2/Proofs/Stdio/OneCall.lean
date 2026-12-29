import Bzip2.Proofs.Stdio.Progress

/-!
# One decompression call with room for the first stream

`BZ2_bzBuffToBuffDecompress` offers all the input in one call after Init
(`bzlib.c:1322-1332`). We use the oracle's `Decompress.run` with no allocation failure
and select step 1 because step 0 records Init.

In either mode, `BZ2_bzDecompress` checks the block CRC and resumes parsing after a valid
block even when its last byte filled the buffer (`bzlib.c:819-849`). By `Progress.stepAt_live`, a
call on a valid stream can stop before stream end only if some input was withheld or
the output needs strictly more room. This covers zero room for an empty stream and
allows arbitrary input after the first stream.
-/

namespace Bzip2.Proofs.Stdio.OneCall

open Bzip2.Oracle Bzip2.Oracle.Stream

/-- With all input offered and enough room, the call after Init ends the first stream
and reports exactly the bytes decoded by `decompressStream`. -/
theorem one_call_decodes (small : Bool) (input out : ByteArray) (used room : Nat)
    (h : decompressStream input = .ok (out, used)) (hroom : out.size ≤ room) :
    ∃ st, (Decompress.run small input [(input.size, room)])[1]? = some st ∧
      st.status = .streamEnd ∧ st.produced = out := by
  rcases hstep : Decompress.stepAt
    ⟨.parsing, Decompress.Machine.State.init small, Decompress.Output.State.empty, 0⟩
    input 0 input.size room { live := 1 } with ⟨st, c, a⟩
  refine ⟨st, ?_, ?_⟩
  · simp only [Decompress.run, Decompress.init, Alloc.take, Decompress.runFrom, Nat.sub_zero,
      Nat.min_self, hstep]
    rfl
  · have hl := Progress.live_start small input out used h
    rcases Progress.stepAt_live hl (by simp) rfl hstep with hend | ⟨-, -, hstop, -⟩
    · exact hend
    · rcases hstop with ⟨-, hlt⟩ | ⟨-, hlt⟩ <;> omega

end Bzip2.Proofs.Stdio.OneCall
