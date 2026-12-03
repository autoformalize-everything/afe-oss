import Bzip2.Proofs.StreamInvariance.Resume.Call
import Bzip2.Proofs.StreamInvariance.Resume.Ok

/-!
# Stream invariance: a call of the parser, arm by arm

`Parser.run` is `BZ2_decompress` (`decompress.c:106-647`) on a state: `Parser.go` with `bits m + 2`
arms to run, where `bits m` is the number of bits the state can still read
(`Bzip2.Proofs.StreamInvariance.Resume.Read.bits`). The arms of a state that is `ParserOk` read at
least one bit each (`Resume.Ok.ok_nb`), so `go` with `bits m + 1` arms never runs out of them, and
any more arms are of no use (`go_fuel`): the call ends when an arm does. `arm_step` is the one arm
that goes on, and every statement here about `go` is by induction on the arms, from the facts
about one arm in `Bzip2.Proofs.StreamInvariance.Resume.Call`:
* a call is `ParserOk` where it ends (`go_ok`);
* a call that did not run out of input ends the same way with a later end of the window
  (`go_extend`);
* a call that ran out of input has taken all of it (`go_need`), and a call from the state it left,
  with more input, is the call from the start with it (`go_resume`);
* the mode and the allocator do not change a call (`go_core`).
`run_iff` and `run_congr` turn these into statements about `Parser.run`.
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Run

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Resume.Sim Bzip2.Proofs.StreamInvariance.Resume.Arms
  Bzip2.Proofs.StreamInvariance.Resume.Read Bzip2.Proofs.StreamInvariance.Resume.Call

/-! ### The arms of a call -/

/-- No arms left: the call ends for lack of input. -/
theorem go_zero (pc : Pc) (m : State) : (go 0 pc).run.run m = (.error .needInput, m) := rfl

/-- One arm, then the arms from the label it leaves. -/
theorem go_succ (f : Nat) (pc : Pc) (m : State) : (go (f + 1) pc).run.run m =
    match (arm pc).run.run m with
    | (.ok next, m₁) => (go f next).run.run m₁
    | (.error e, m₁) => (.error e, m₁) := by
  rw [go, run_bind]
  rcases (arm pc).run.run m with ⟨_ | _, _⟩ <;> rfl

/-- A call of `go` ends with an exception, `Ret`, never with a value. -/
theorem go_ne_ok : ∀ (f : Nat) (pc : Pc) (m : State) (u : Unit) (m' : State),
    (go f pc).run.run m ≠ (.ok u, m')
  | 0, pc, m, u, m' => by
    rw [go_zero]
    intro h
    cases h
  | f + 1, pc, m, u, m' => by
    rw [go_succ]
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · intro h
      cases h
    · exact go_ne_ok f next m₁ u m'

/-- An arm that goes on from a state that is `ParserOk` goes on at a state that is `ParserOk`,
having read at least one bit. -/
theorem arm_step {pc next : Pc} {m m₁ : State} (hok : Ok.ParserOk m pc)
    (h : (arm pc).run.run m = (.ok next, m₁)) : Ok.ParserOk m₁ next ∧ bits m₁ + 1 ≤ bits m := by
  obtain ⟨-, hb⟩ := arm_bits h
  have hn := Ok.ok_nb hok
  exact ⟨Ok.ok_arm hok h, by omega⟩

/-- The end of the window is not part of `ParserOk`. -/
theorem parserOk_inEnd {m : State} {pc : Pc} (h : Ok.ParserOk m pc) (e' : Nat) :
    Ok.ParserOk { m with inEnd := e' } pc :=
  Ok.parserOk_win h m.inp m.pos e' m.alloc

/-! ### How a call ends -/

/-- A call that ends leaves a state that is `ParserOk` at the label it resumes at, if it had
arms to run. -/
theorem go_ok {ret : Ret} {m' : State} : ∀ (f : Nat) (pc : Pc) (m : State),
    Ok.ParserOk m pc → bits m + 1 ≤ f → (go f pc).run.run m = (.error ret, m') →
    Ok.ParserOk m' m'.pc
  | 0, _, _, _, hf, _ => absurd hf (by omega)
  | f + 1, pc, m, hok, hf, h => by
    rw [go_succ] at h
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at h
      cases h
      exact Ok.ok_halts hok ha
    · rw [ha] at h
      obtain ⟨hok₁, hb⟩ := arm_step hok ha
      exact go_ok f next m₁ hok₁ (by omega) h

/-- A call with more arms than it needs ends as it does with the arms it needs. -/
theorem go_fuel : ∀ (f : Nat) (pc : Pc) (m : State), Ok.ParserOk m pc → bits m + 1 ≤ f →
    ∀ f', bits m + 1 ≤ f' → (go f' pc).run.run m = (go f pc).run.run m
  | 0, _, _, _, hf, _, _ => absurd hf (by omega)
  | f + 1, pc, m, hok, hf, 0, hf' => absurd hf' (by omega)
  | f + 1, pc, m, hok, hf, f' + 1, hf' => by
    rw [go_succ, go_succ]
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · rfl
    · obtain ⟨hok₁, hb⟩ := arm_step hok ha
      exact go_fuel f next m₁ hok₁ (by omega) f' (by omega)

/-! ### A call with more input -/

/-- A call that did not run out of input ends the same way with a later end of the window. -/
theorem go_extend {e' : Nat} {ret : Ret} {m' : State} (hne : ret ≠ .needInput) :
    ∀ (f : Nat) (pc : Pc) (m : State), Ok.ParserOk m pc → m.inEnd ≤ e' → bits m + 1 ≤ f →
    ∀ f', bits { m with inEnd := e' } + 1 ≤ f' → (go f pc).run.run m = (.error ret, m') →
    (go f' pc).run.run { m with inEnd := e' } = (.error ret, { m' with inEnd := e' })
  | 0, _, _, _, _, hf, _, _, _ => absurd hf (by omega)
  | f + 1, pc, m, hok, he, hf, 0, hf', _ => absurd hf' (by omega)
  | f + 1, pc, m, hok, he, hf, f' + 1, hf', h => by
    rw [go_succ] at h ⊢
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at h
      cases h
      rw [arm_ext e' he ha (by simpa using hne)]
    · rw [ha] at h
      have hx := arm_ext e' he ha (r := .ok next) (by simp)
      obtain ⟨hok₁, hb⟩ := arm_step hok ha
      obtain ⟨-, hb'⟩ := arm_bits hx
      have hn1 := Ok.ok_nb hok
      have hn2 : nb pc { m with inEnd := e' } = nb pc m := nb_congr pc rfl
      have he₁ : m₁.inEnd ≤ e' := by
        have := arm_inEnd ha
        omega
      rw [hx]
      exact go_extend hne f next m₁ hok₁ he₁ (by omega) f' (by omega) h

/-- A call that ran out of input has taken all of it. -/
theorem go_need {m' : State} : ∀ (f : Nat) (pc : Pc) (m : State), Ok.ParserOk m pc →
    bits m + 1 ≤ f → m.pos ≤ m.inEnd → (go f pc).run.run m = (.error .needInput, m') →
    m'.pos = m.inEnd ∧ m'.inEnd = m.inEnd
  | 0, _, _, _, hf, _, _ => absurd hf (by omega)
  | f + 1, pc, m, hok, hf, hp, h => by
    rw [go_succ] at h
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at h
      cases h
      obtain ⟨-, h1, h2⟩ := arm_need hp ha
      exact ⟨h1, h2⟩
    · rw [ha] at h
      obtain ⟨hok₁, hb⟩ := arm_step hok ha
      have hi := arm_inEnd ha
      have hp₁ := arm_pos hp ha
      obtain ⟨h1, h2⟩ := go_need f next m₁ hok₁ (by omega) hp₁ h
      exact ⟨by omega, by omega⟩

/-- A call that ran out of input, and the call from the state it left with more input, are the
call from the start with that input. -/
theorem go_resume {e' : Nat} {m' : State} :
    ∀ (f : Nat) (pc : Pc) (m : State), Ok.ParserOk m pc → m.inEnd ≤ e' → bits m + 1 ≤ f →
    (go f pc).run.run m = (.error .needInput, m') → ∀ f₁ f₂,
    bits { m with inEnd := e' } + 1 ≤ f₁ → bits { m' with inEnd := e' } + 1 ≤ f₂ →
    (go f₁ pc).run.run { m with inEnd := e' } = (go f₂ m'.pc).run.run { m' with inEnd := e' }
  | 0, _, _, _, _, hf, _, _, _, _, _ => absurd hf (by omega)
  | f + 1, pc, m, hok, he, hf, h, 0, f₂, hf₁, hf₂ => absurd hf₁ (by omega)
  | f + 1, pc, m, hok, he, hf, h, g₁ + 1, f₂, hf₁, hf₂ => by
    rw [go_succ] at h
    rcases ha : (arm pc).run.run m with ⟨e | next, m₁⟩
    · rw [ha] at h
      cases h
      obtain ⟨hm', -⟩ := arm_need_eq ha
      obtain ⟨g₂, rfl⟩ : ∃ g₂, f₂ = g₂ + 1 := ⟨f₂ - 1, by omega⟩
      have hpc : m'.pc = pc := by
        rw [hm']
        exact filled_pc pc m
      have hzn : m'.zn = m.zn := by
        rw [hm']
        exact filled_zn pc m
      have key : (go (g₂ + 1) m'.pc).run.run { m' with inEnd := e' } =
          (go (g₂ + 1) pc).run.run { m' with inEnd := e' } := by
        rw [hpc]
      rw [key, go_succ, go_succ, arm_resume e' he ha]
      rcases hb : (arm pc).run.run { m with inEnd := e' } with ⟨e₂ | next₂, m₂⟩
      · rfl
      · obtain ⟨hok₂, hb₂⟩ := arm_step (parserOk_inEnd hok e') hb
        have hb' : (arm pc).run.run { m' with inEnd := e' } = (.ok next₂, m₂) := by
          rw [arm_resume e' he ha]
          exact hb
        obtain ⟨-, hb'⟩ := arm_bits hb'
        have hn1 := Ok.ok_nb hok
        have hn2 : nb pc { m' with inEnd := e' } = nb pc m := nb_congr pc hzn
        have hn3 : nb pc { m with inEnd := e' } = nb pc m := nb_congr pc rfl
        exact go_fuel g₂ next₂ m₂ hok₂ (by omega) g₁ (by omega)
    · rw [ha] at h
      have hx := arm_ext e' he ha (r := .ok next) (by simp)
      obtain ⟨hok₁, hb⟩ := arm_step hok ha
      obtain ⟨-, hb'⟩ := arm_bits hx
      have hn1 := Ok.ok_nb hok
      have hn2 : nb pc { m with inEnd := e' } = nb pc m := nb_congr pc rfl
      have he₁ : m₁.inEnd ≤ e' := by
        have := arm_inEnd ha
        omega
      rw [go_succ, hx]
      exact go_resume f next m₁ hok₁ he₁ (by omega) h g₁ f₂ (by omega) hf₂

/-! ### The mode and the allocator -/

/-- A call does not depend on the mode and the allocator, if no allocation is to fail. -/
theorem go_core {r₁ r₂ : Except Ret Unit} {m₁' m₂' : State} : ∀ (f : Nat) (pc : Pc) (m₁ m₂ : State),
    core m₁ = core m₂ → m₁.alloc.failIn = none → m₂.alloc.failIn = none →
    (go f pc).run.run m₁ = (r₁, m₁') → (go f pc).run.run m₂ = (r₂, m₂') →
    r₁ = r₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc.failIn = none ∧ m₂'.alloc.failIn = none
  | 0, pc, m₁, m₂, h, a₁, a₂, h₁, h₂ => by
    rw [go_zero] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨rfl, h, a₁, a₂⟩
  | f + 1, pc, m₁, m₂, h, a₁, a₂, h₁, h₂ => by
    rw [go_succ] at h₁ h₂
    rcases ha₁ : (arm pc).run.run m₁ with ⟨s₁, k₁⟩
    rcases ha₂ : (arm pc).run.run m₂ with ⟨s₂, k₂⟩
    obtain ⟨hs, hk, b₁, b₂⟩ := arm_core h a₁ a₂ ha₁ ha₂
    subst hs
    rw [ha₁] at h₁
    rw [ha₂] at h₂
    rcases s₁ with e | next
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      exact ⟨rfl, hk, b₁, b₂⟩
    · exact go_core f next k₁ k₂ hk b₁ b₂ h₁ h₂

/-! ### The call of the parser -/

/-- A call of the parser ends as `go` does, with the arms there are for the bits to read. -/
theorem run_iff {m : State} {ret : Ret} {m' : State} :
    Parser.run m = (ret, m') ↔ (go (bits m + 2) m.pc).run.run m = (.error ret, m') := by
  unfold Parser.run bits
  dsimp only
  rcases hg : (go (m.bsLive + 8 * (m.inEnd - m.pos) + 2) m.pc).run.run m with ⟨e | u, m₂⟩
  · constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · intro h
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      cases h1
      rfl
  · exact absurd hg (go_ne_ok _ _ _ _ _)

/-- Calls that run the same arms end the same way. -/
theorem run_congr {A B : State}
    (h : (go (bits A + 2) A.pc).run.run A = (go (bits B + 2) B.pc).run.run B) :
    Parser.run A = Parser.run B := by
  rcases hb : (go (bits B + 2) B.pc).run.run B with ⟨e | u, m₂⟩
  · rw [hb] at h
    rw [run_iff.2 h, run_iff.2 hb]
  · exact absurd hb (go_ne_ok _ _ _ _ _)

end Bzip2.Proofs.StreamInvariance.Resume.Run
