import Bzip2.Proofs.StreamInvariance.Resume.Cont
import Bzip2.Proofs.StreamInvariance.Resume.Read

/-!
# Stream invariance: an arm, as `GET_BITS` and the rest

An arm of `Parser.arm` runs `getBits` and then `cont` (`Bzip2.Proofs.StreamInvariance.Resume.Arms`).
`arm_run` is its run in these terms: the bytes `fill` takes, then the bits or the end of the call
(`Bzip2.Proofs.StreamInvariance.Resume.Read.run_getBits`), then `cont`, whose facts are in
`Bzip2.Proofs.StreamInvariance.Resume.Cont`. This module is what an arm does
* to the bits there are to read (`arm_bits`);
* when the end of the window moves: an arm that does not end the call for lack of input does not
  see it (`arm_ext`); one that ended it for lack of input stopped at the end of the window
  (`arm_inEnd`, `arm_pos`, `arm_need`), and goes on from there as if it had had the input from
  the start (`arm_resume`);
* when the mode and the allocator are not those of the state it runs on (`arm_core`).
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Call

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Oracle.Stream.Decompress.Parser Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Resume.Sim Bzip2.Proofs.StreamInvariance.Resume.Arms
  Bzip2.Proofs.StreamInvariance.Resume.Read Bzip2.Proofs.StreamInvariance.Resume.Cont

/-- The state `GET_BITS` has after its loop (`fill`) in the arm of `pc`, before it takes its
bits. -/
def filled (pc : Pc) (m : State) : State := fill { m with pc := pc } (nb pc m)

/-- An arm: the loop of `GET_BITS`, then its bits and the rest of the arm, or the end of the call
if the input ran out. -/
theorem arm_run (pc : Pc) (m : State) : (arm pc).run.run m =
    if nb pc m ≤ (filled pc m).bsLive then
      (cont pc (taken (filled pc m) (nb pc m))).run.run
        { filled pc m with bsLive := (filled pc m).bsLive - nb pc m }
    else (.error .needInput, filled pc m) := by
  rw [run_arm, run_bind, run_getBits]
  by_cases h : nb pc m ≤ (filled pc m).bsLive
  · simp only [filled] at h ⊢
    simp only [h, ↓reduceIte]
  · simp only [filled] at h ⊢
    simp only [h, ↓reduceIte]

/-! ### What `GET_BITS` leaves -/

/-- `GET_BITS`'s loop moves only the bit buffer, the position and the label. -/
theorem filled_eq (pc : Pc) (m : State) :
    filled pc m = { m with
      pc := pc, bsBuff := (filled pc m).bsBuff, bsLive := (filled pc m).bsLive,
      pos := (filled pc m).pos } :=
  fill_eq { m with pc := pc } (nb pc m)

/-- `GET_BITS`'s loop sets the label. -/
theorem filled_pc (pc : Pc) (m : State) : (filled pc m).pc = pc := by
  have := congrArg State.pc (filled_eq pc m)
  exact this

/-- `GET_BITS`'s loop does not move the end of the window. -/
theorem filled_inEnd (pc : Pc) (m : State) : (filled pc m).inEnd = m.inEnd := by
  have := congrArg State.inEnd (filled_eq pc m)
  exact this

/-- `GET_BITS`'s loop does not touch the allocator. -/
theorem filled_alloc (pc : Pc) (m : State) : (filled pc m).alloc = m.alloc := by
  have := congrArg State.alloc (filled_eq pc m)
  exact this

/-- `GET_BITS`'s loop does not touch the length of the code being read. -/
theorem filled_zn (pc : Pc) (m : State) : (filled pc m).zn = m.zn := by
  have := congrArg State.zn (filled_eq pc m)
  exact this

/-- `GET_BITS`'s loop sets the label to the one it has. -/
theorem setPc_filled (pc : Pc) (m : State) : { filled pc m with pc := pc } = filled pc m :=
  calc { filled pc m with pc := pc } = { filled pc m with pc := (filled pc m).pc } := by
        rw [filled_pc]
    _ = filled pc m := rfl

/-- `GET_BITS`'s loop keeps the bits there are to read. -/
theorem bits_filled (pc : Pc) (m : State) : bits (filled pc m) = bits m :=
  bits_fill { m with pc := pc } (nb pc m)

/-- The number of bits an arm reads first depends on the length of the code being read only. -/
theorem nb_congr (pc : Pc) {m m' : State} (h : m'.zn = m.zn) : nb pc m' = nb pc m := by
  cases pc <;> first | rfl | exact h

/-! ### An arm that goes on -/

/-- An arm that goes on has found the bits it reads, and has read them. -/
theorem arm_bits {pc : Pc} {m : State} {next : Pc} {m₁ : State}
    (h : (arm pc).run.run m = (.ok next, m₁)) :
    nb pc m ≤ (filled pc m).bsLive ∧ bits m₁ + nb pc m = bits m := by
  rw [arm_run] at h
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, hp, he, -, hl⟩ := cont_frame h
    refine ⟨hn, ?_⟩
    have hb := bits_filled pc m
    simp only [bits] at hb ⊢
    simp only at hp he hl
    omega
  · simp only [hn, ↓reduceIte] at h
    cases h

/-- An arm that does not end the call for lack of input does not see the end of the window
move. -/
theorem arm_ext {pc : Pc} {m : State} {r : Except Ret Pc} {m₁ : State} (e' : Nat)
    (he : m.inEnd ≤ e') (h : (arm pc).run.run m = (r, m₁)) (hr : r ≠ .error .needInput) :
    (arm pc).run.run { m with inEnd := e' } = (r, { m₁ with inEnd := e' }) := by
  rw [arm_run] at h ⊢
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    have hnb : nb pc { m with inEnd := e' } = nb pc m := nb_congr pc rfl
    have hE : filled pc { m with inEnd := e' } = { filled pc m with inEnd := e' } := by
      unfold filled
      rw [hnb]
      exact fill_extend (m := { m with pc := pc }) (n := nb pc m) he hn
    have hn' : nb pc m ≤ ({ filled pc m with inEnd := e' } : State).bsLive := hn
    rw [hnb, hE]
    simp only [hn', ↓reduceIte]
    exact cont_ext e' h
  · simp only [hn, ↓reduceIte] at h
    exact absurd (Prod.mk.inj h).1.symm hr

/-! ### An arm and the end of the window -/

/-- An arm does not move the end of the window. -/
theorem arm_inEnd {pc : Pc} {m : State} {r : Except Ret Pc} {m₁ : State}
    (h : (arm pc).run.run m = (r, m₁)) : m₁.inEnd = m.inEnd := by
  rw [arm_run] at h
  have he := filled_inEnd pc m
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, -, he', -, -⟩ := cont_frame h
    simp only at he'
    omega
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact he

/-- An arm does not go past the end of the window. -/
theorem arm_pos {pc : Pc} {m : State} (hp : m.pos ≤ m.inEnd) {r : Except Ret Pc} {m₁ : State}
    (h : (arm pc).run.run m = (r, m₁)) : m₁.pos ≤ m₁.inEnd := by
  have hi := arm_inEnd h
  rw [arm_run] at h
  have hf : (filled pc m).pos ≤ (filled pc m).inEnd :=
    fill_pos_le (m := { m with pc := pc }) (nb pc m) hp
  have he := filled_inEnd pc m
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, hp', he', -, -⟩ := cont_frame h
    simp only at hp' he'
    omega
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact hf

/-- An arm that ran out of input has left what `GET_BITS`' loop left, without the bits it asked
for. -/
theorem arm_need_eq {pc : Pc} {m m' : State}
    (h : (arm pc).run.run m = (.error .needInput, m')) :
    m' = filled pc m ∧ (filled pc m).bsLive < nb pc m := by
  rw [arm_run] at h
  by_cases hn : nb pc m ≤ (filled pc m).bsLive
  · simp only [hn, ↓reduceIte] at h
    exact absurd (cont_not_need h) (by simp)
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, Nat.lt_of_not_le hn⟩

/-- An arm that ran out of input stopped at the end of the window, with its label set. -/
theorem arm_need {pc : Pc} {m : State} (hp : m.pos ≤ m.inEnd) {m' : State}
    (h : (arm pc).run.run m = (.error .needInput, m')) :
    m'.pc = pc ∧ m'.pos = m.inEnd ∧ m'.inEnd = m.inEnd := by
  obtain ⟨rfl, hl⟩ := arm_need_eq h
  have hpos : (filled pc m).pos = (filled pc m).inEnd :=
    fill_pos_of_lt (m := { m with pc := pc }) (n := nb pc m) hp hl
  have he := filled_inEnd pc m
  exact ⟨filled_pc pc m, by omega, he⟩

/-! ### An arm that ran out of input, and goes on with more -/

/-- An arm of `pc` depends on the state through the number of bits it reads and what `GET_BITS`
leaves. -/
theorem arm_congr {pc : Pc} {m₁ m₂ : State} (hn : nb pc m₁ = nb pc m₂)
    (hf : filled pc m₁ = filled pc m₂) : (arm pc).run.run m₁ = (arm pc).run.run m₂ := by
  rw [arm_run, arm_run, hn, hf]

/-- An arm that ran out of input stopped at `GET_BITS`' loop, and having more input is going on
from there. -/
theorem arm_resume {pc : Pc} {m m' : State} (e' : Nat) (he : m.inEnd ≤ e')
    (h : (arm pc).run.run m = (.error .needInput, m')) :
    (arm pc).run.run { m' with inEnd := e' } = (arm pc).run.run { m with inEnd := e' } := by
  obtain ⟨rfl, -⟩ := arm_need_eq h
  have hzn : nb pc { filled pc m with inEnd := e' } = nb pc { m with inEnd := e' } :=
    nb_congr pc (filled_zn pc m)
  have hn2 : nb pc { m with inEnd := e' } = nb pc m := nb_congr pc rfl
  have h1 : { { filled pc m with inEnd := e' } with pc := pc } =
      { filled pc m with inEnd := e' } := by
    have := congrArg (fun s : State => { s with inEnd := e' }) (setPc_filled pc m)
    exact this
  refine arm_congr hzn ?_
  change fill { { filled pc m with inEnd := e' } with pc := pc }
    (nb pc { filled pc m with inEnd := e' }) =
    fill { { m with inEnd := e' } with pc := pc } (nb pc { m with inEnd := e' })
  rw [hzn, hn2, h1]
  exact fill_resume (m := { m with pc := pc }) (n := nb pc m) he

/-! ### An arm on states that differ in the mode and the allocator -/

/-- `GET_BITS`' loop does not see what `core` forgets. -/
theorem filled_core (pc : Pc) (m : State) : filled pc (core m) = core (filled pc m) := by
  have h1 : nb pc (core m) = nb pc m := nb_congr pc rfl
  have h2 := fill_core { m with pc := pc } (nb pc m)
  change fill { core m with pc := pc } (nb pc (core m)) = core (fill { m with pc := pc } (nb pc m))
  rw [h1]
  exact h2

/-- Arms do not depend on the mode and the allocator, if no allocation is to fail. -/
theorem arm_core {pc : Pc} {m₁ m₂ : State} (h : core m₁ = core m₂)
    (a₁ : m₁.alloc.failIn = none) (a₂ : m₂.alloc.failIn = none) {r₁ r₂ : Except Ret Pc}
    {m₁' m₂' : State} (h₁ : (arm pc).run.run m₁ = (r₁, m₁'))
    (h₂ : (arm pc).run.run m₂ = (r₂, m₂')) :
    r₁ = r₂ ∧ core m₁' = core m₂' ∧ m₁'.alloc.failIn = none ∧ m₂'.alloc.failIn = none := by
  have hzn : m₁.zn = m₂.zn := by
    have := congrArg State.zn h
    exact this
  have hnb : nb pc m₁ = nb pc m₂ := nb_congr pc hzn
  have hF : core (filled pc m₁) = core (filled pc m₂) := by
    rw [← filled_core, ← filled_core, h]
  have hl : (filled pc m₁).bsLive = (filled pc m₂).bsLive := by
    have := congrArg State.bsLive hF
    exact this
  have hb : (filled pc m₁).bsBuff = (filled pc m₂).bsBuff := by
    have := congrArg State.bsBuff hF
    exact this
  rw [arm_run] at h₁ h₂
  by_cases hn : nb pc m₁ ≤ (filled pc m₁).bsLive
  · have hn₂ : nb pc m₂ ≤ (filled pc m₂).bsLive := by rw [← hnb, ← hl]; exact hn
    simp only [hn, hn₂, ↓reduceIte] at h₁ h₂
    have hv : taken (filled pc m₂) (nb pc m₂) = taken (filled pc m₁) (nb pc m₁) := by
      simp only [taken, hnb, hl, hb]
    rw [hv] at h₂
    refine cont_core ?_ ?_ ?_ h₁ h₂
    · have := congrArg (fun s : State => { s with bsLive := s.bsLive - nb pc m₁ }) hF
      rw [← hnb]
      exact this
    · show (filled pc m₁).alloc.failIn = none
      rw [filled_alloc]
      exact a₁
    · show (filled pc m₂).alloc.failIn = none
      rw [filled_alloc]
      exact a₂
  · have hn₂ : ¬ nb pc m₂ ≤ (filled pc m₂).bsLive := by rw [← hnb, ← hl]; exact hn
    simp only [hn, hn₂, ↓reduceIte] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
    exact ⟨rfl, hF, by rw [filled_alloc]; exact a₁, by rw [filled_alloc]; exact a₂⟩

end Bzip2.Proofs.StreamInvariance.Resume.Call
