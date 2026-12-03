import Bzip2.Proofs.StreamInvariance.Resume.Ok
import Bzip2.Proofs.StreamInvariance.Resume.Read
import Bzip2.Proofs.StreamInvariance.Resume.Run
import Bzip2.Proofs.StreamInvariance.Resume.Sim

/-!
# Stream invariance: the parser does not depend on how its input is cut

`Parser.run` runs the arms of the parser (`BZ2_decompress`, `decompress.c:106-647`) one after the
other, for at most `bsLive + 8 * (inEnd - pos) + 2` of them. `ParserOk m pc` is what every state
the parser reaches satisfies at the label `pc` it is to go on at (`Resume.Ok`, with `ok_nb`,
`ok_arm` and `ok_halts`): each arm that goes on from such a state reads at least one bit, and goes
on at a state that is `ParserOk` again, so that those arms are enough to reach the arm that needs
more input or ends the call. What is proved here, from that and from the facts about one arm
(`Resume.Call`, `Resume.Cont`) and about the arms of a call (`Resume.Run`):
* `parserOk_run`: a call leaves a state that is `ParserOk` at the label it resumes at;
* `run_extend`: a call that did not run out of input ends the same way with a later end of the
  window, the end moved;
* `run_resume`: a call that ran out of input has taken all of it, and a later call with more input
  goes on from the state it left as the call from the start would have done;
* `run_core`: the mode and the allocation do not change what a parse does, if no allocation is to
  fail.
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
    (hr : Parser.run m = (ret, m')) : ParserOk m' m'.pc :=
  Run.go_ok (Read.bits m + 2) m.pc m h (by omega) (Run.run_iff.1 hr)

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
  have _ := hp
  have _ := he'
  have hne' : ret ≠ .needInput := by
    intro h'
    subst h'
    exact hne trivial
  have hokM : Ok.ParserOk (win m input p e) (win m input p e).pc :=
    Ok.parserOk_win hok input p e m.alloc
  have b1 : Read.bits (win m input p e) = m.bsLive + 8 * (e - p) := rfl
  have b2 : Read.bits (win m input p e') = m.bsLive + 8 * (e' - p) := rfl
  have b3 : Read.bits { win m input p e with inEnd := e' } = m.bsLive + 8 * (e' - p) := rfl
  have f1 : Read.bits (win m input p e) + 1 ≤ Read.bits (win m input p e') + 2 := by omega
  have f2 : Read.bits { win m input p e with inEnd := e' } + 1 ≤
      Read.bits (win m input p e') + 2 := by omega
  have hf := Run.go_fuel (Read.bits (win m input p e) + 2) (win m input p e).pc
    (win m input p e) hokM (by omega) (Read.bits (win m input p e') + 2) f1
  rw [Run.run_iff.1 h] at hf
  have hx := Run.go_extend hne' (Read.bits (win m input p e') + 2) (win m input p e).pc
    (win m input p e) hokM hee' f1 (Read.bits (win m input p e') + 2) f2 hf
  exact Run.run_iff.2 hx

/-- A call that ran out of input has taken all of it, and went no further than the arm that
needed more: a later call with more input goes on from the state it left, as if the first call
had been given the same input. -/
theorem run_resume {m : State} (hok : ParserOk m m.pc) {input : ByteArray} {p e e' : Nat}
    (hp : p ≤ e) (hee' : e ≤ e') (he' : e' ≤ input.size) {m' : State}
    (h : Parser.run (win m input p e) = (.needInput, m')) :
    m'.pos = e ∧ m'.inEnd = e ∧
      Parser.run (win m input p e') = Parser.run { m' with inEnd := e' } := by
  have _ := he'
  have hokM : Ok.ParserOk (win m input p e) (win m input p e).pc :=
    Ok.parserOk_win hok input p e m.alloc
  have b1 : Read.bits (win m input p e) = m.bsLive + 8 * (e - p) := rfl
  have b2 : Read.bits (win m input p e') = m.bsLive + 8 * (e' - p) := rfl
  have b3 : Read.bits { win m input p e with inEnd := e' } = m.bsLive + 8 * (e' - p) := rfl
  have hg := Run.run_iff.1 h
  obtain ⟨h1, h2⟩ := Run.go_need (Read.bits (win m input p e) + 2) (win m input p e).pc
    (win m input p e) hokM (by omega) hp hg
  refine ⟨h1, h2, ?_⟩
  have f1 : Read.bits (win m input p e) + 1 ≤ Read.bits (win m input p e') + 2 := by omega
  have f2 : Read.bits { win m input p e with inEnd := e' } + 1 ≤
      Read.bits (win m input p e') + 2 := by omega
  have f3 : Read.bits { m' with inEnd := e' } + 1 ≤ Read.bits { m' with inEnd := e' } + 2 := by
    omega
  exact Run.run_congr (Run.go_resume (Read.bits (win m input p e) + 2) (win m input p e).pc
    (win m input p e) hokM hee' (by omega) hg (Read.bits (win m input p e') + 2)
    (Read.bits { m' with inEnd := e' } + 2) f2 f3)

/-- The mode and the allocation do not change what a parse does, if no allocation is to fail. -/
theorem run_core {m₁ m₂ : State} (h : core m₁ = core m₂) (a₁ : m₁.alloc.failIn = none)
    (a₂ : m₂.alloc.failIn = none) {ret₁ ret₂ : Ret} {m₁' m₂' : State}
    (h₁ : Parser.run m₁ = (ret₁, m₁')) (h₂ : Parser.run m₂ = (ret₂, m₂')) :
    ret₁ = ret₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc.failIn = none ∧ m₂'.alloc.failIn = none := by
  have e1 : m₁.bsLive = m₂.bsLive := by
    have := congrArg State.bsLive h
    exact this
  have e2 : m₁.pos = m₂.pos := by
    have := congrArg State.pos h
    exact this
  have e3 : m₁.inEnd = m₂.inEnd := by
    have := congrArg State.inEnd h
    exact this
  have e4 : m₁.pc = m₂.pc := by
    have := congrArg State.pc h
    exact this
  have hb : Read.bits m₁ = Read.bits m₂ := by
    unfold Read.bits
    rw [e1, e2, e3]
  have g₁ := Run.run_iff.1 h₁
  rw [hb, e4] at g₁
  obtain ⟨hr, hc, b₁, b₂⟩ := Run.go_core (Read.bits m₂ + 2) m₂.pc m₁ m₂ h a₁ a₂ g₁
    (Run.run_iff.1 h₂)
  exact ⟨Except.error.inj hr, hc, b₁, b₂⟩

end Bzip2.Proofs.StreamInvariance.Resume
