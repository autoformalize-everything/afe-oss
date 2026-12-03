import Bzip2.Proofs.StreamInvariance.Resume.Cont
import Bzip2.Proofs.StreamInvariance.Resume.Read

/-!
# Stream invariance: an arm, as `GET_BITS` and the rest

An arm of `Parser.arm` runs `getBits` and then `cont` (`Bzip2.Proofs.StreamInvariance.Resume.Arms`).
`arm_run` is its run in these terms: the bytes `fill` takes, then the bits or the end of the call
(`Bzip2.Proofs.StreamInvariance.Resume.Read.run_getBits`), then `cont`, whose facts are in
`Bzip2.Proofs.StreamInvariance.Resume.Cont`. This module is what an arm does when the end of the
window moves (`arm_ext`, `arm_resume`), to the bits there are to read (`arm_bits`), and when the
mode and the allocator are not those of the state it runs on (`arm_core`).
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

end Bzip2.Proofs.StreamInvariance.Resume.Call
