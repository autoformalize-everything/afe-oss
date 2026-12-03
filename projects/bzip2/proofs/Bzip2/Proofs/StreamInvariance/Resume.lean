import Bzip2.Proofs.StreamInvariance.Resume.Ok
import Bzip2.Proofs.StreamInvariance.Resume.Read
import Bzip2.Proofs.StreamInvariance.Resume.Sim

/-!
# Stream invariance: the parser does not depend on how its input is cut (STUB)

STUB: statements only, owned by the fork that proves them. `ParserOk`, `Resume.Ok.ok_nb`,
`Resume.Ok.ok_arm` and `Resume.Ok.ok_halts` are in `Bzip2.Proofs.StreamInvariance.Resume.Ok`
(owned by another fork): `ParserOk` is what every state the parser reaches satisfies at the label
it resumes at, so that the fuel of `Parser.run` (`bsLive + 8 * (inEnd - pos) + 2` arms) is enough
to reach the arm that needs more input or ends the call.
-/

namespace Bzip2.Proofs.StreamInvariance.Resume

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine

/-- What every state the parser reaches satisfies, at the label it is to go on at
(`Resume.Ok.ParserOk`). -/
abbrev ParserOk : State → Pc → Prop := Ok.ParserOk

/-- The state the parser starts with is `ParserOk`. -/
theorem parserOk_init (small : Bool) : ParserOk (State.init small) .magic1 :=
  Ok.parserOk_init small

/-- The windows and the allocator are not part of `ParserOk`. -/
theorem parserOk_win {m : State} {pc : Pc} (h : ParserOk m pc) (input : ByteArray) (p e : Nat)
    (a : Bzip2.Oracle.Stream.Alloc) : ParserOk { win m input p e with alloc := a } pc :=
  Ok.parserOk_win h input p e a

/-- A call of the parser leaves a state that is `ParserOk` at the label it resumes at. -/
theorem parserOk_run {m : State} (h : ParserOk m m.pc) {ret : Ret} {m' : State}
    (hr : Parser.run m = (ret, m')) : ParserOk m' m'.pc := by
  sorry

/-- After a block, `Decompress.loop` goes on parsing at the first label of the next block's
magic; `ParserOk` does not depend on the label there. -/
theorem parserOk_blkhdr1 {m : State} (h : ParserOk m m.pc) :
    ParserOk { m with pc := .blkhdr1 } .blkhdr1 :=
  Ok.parserOk_blkhdr1 h

/-- More input does not change a call that did not run out of input: it ends the same way, with
the window's end moved. -/
theorem run_extend {m : State} (hok : ParserOk m m.pc) {input : ByteArray} {p e e' : Nat}
    (hp : p ≤ e) (hee' : e ≤ e') (he' : e' ≤ input.size) {ret : Ret} {m' : State}
    (h : Parser.run (win m input p e) = (ret, m')) (hne : ¬ ret.IsNeed) :
    Parser.run (win m input p e') = (ret, { m' with inEnd := e' }) := by
  sorry

/-- A call that ran out of input has taken all of it, and went no further than the arm that
needed more: a later call with more input goes on from the state it left, as if the first call
had been given the same input. -/
theorem run_resume {m : State} (hok : ParserOk m m.pc) {input : ByteArray} {p e e' : Nat}
    (hp : p ≤ e) (hee' : e ≤ e') (he' : e' ≤ input.size) {m' : State}
    (h : Parser.run (win m input p e) = (.needInput, m')) :
    m'.pos = e ∧ m'.inEnd = e ∧
      Parser.run (win m input p e') = Parser.run { m' with inEnd := e' } := by
  sorry

/-- The mode and the allocation do not change what a parse does, if no allocation is to fail. -/
theorem run_core {m₁ m₂ : State} (h : core m₁ = core m₂) (a₁ : m₁.alloc.failIn = none)
    (a₂ : m₂.alloc.failIn = none) {ret₁ ret₂ : Ret} {m₁' m₂' : State}
    (h₁ : Parser.run m₁ = (ret₁, m₁')) (h₂ : Parser.run m₂ = (ret₂, m₂')) :
    ret₁ = ret₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc.failIn = none ∧ m₂'.alloc.failIn = none := by
  sorry

end Bzip2.Proofs.StreamInvariance.Resume
