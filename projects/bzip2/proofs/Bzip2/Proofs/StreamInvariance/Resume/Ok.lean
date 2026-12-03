import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Resume.Arms

/-!
# Stream invariance: what every state the parser reaches satisfies (STUB)

STUB: statements only, owned by the fork that proves them (`ParserOk` is a placeholder for it to
define). `ParserOk m pc` is what every state the parser reaches satisfies at the label `pc` it is
to go on at, so that the fuel of `Parser.run` (`bsLive + 8 * (inEnd - pos) + 2` arms) is enough:
each arm that goes on from such a state reads at least one bit (`ok_nb`), and goes on at a state
that is `ParserOk` again (`ok_arm`); an arm that ends the call leaves a `ParserOk` state too
(`ok_halts`). The windows and the allocator are not part of it (`parserOk_win`).
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Ok

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume.Arms

/-- What every state the parser reaches satisfies, at the label it is to go on at. -/
opaque ParserOk : State → Pc → Prop

/-- The state the parser starts with is `ParserOk`. -/
theorem parserOk_init (small : Bool) : ParserOk (State.init small) .magic1 := by
  sorry

/-- The windows and the allocator are not part of `ParserOk`. -/
theorem parserOk_win {m : State} {pc : Pc} (h : ParserOk m pc) (input : ByteArray) (p e : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) : ParserOk { win m input p e with alloc := a } pc := by
  sorry

/-- After a block, `Decompress.loop` goes on parsing at the first label of the next block's
magic; `ParserOk` does not depend on the label there. -/
theorem parserOk_blkhdr1 {m : State} (h : ParserOk m m.pc) :
    ParserOk { m with pc := .blkhdr1 } .blkhdr1 := by
  sorry

/-- The arm of a `ParserOk` state reads at least one bit first. -/
theorem ok_nb {m : State} {pc : Pc} (h : ParserOk m pc) : 1 ≤ nb pc m := by
  sorry

/-- An arm that goes on from a `ParserOk` state goes on at a `ParserOk` state. -/
theorem ok_arm {pc pc' : Pc} {m m' : State} (h : ParserOk m pc) (ha : Arm pc m pc' m') :
    ParserOk m' pc' := by
  sorry

/-- An arm that ends the call (`Ret.needInput` when its `GET_BITS` ran out of input, a block, the
end of the stream, an error) leaves a state that is `ParserOk` at the label it resumes at. -/
theorem ok_halts {pc : Pc} {m m' : State} {ret : Ret} (h : ParserOk m pc)
    (ha : Halts pc m ret m') : ParserOk m' m'.pc := by
  sorry

end Bzip2.Proofs.StreamInvariance.Resume.Ok
