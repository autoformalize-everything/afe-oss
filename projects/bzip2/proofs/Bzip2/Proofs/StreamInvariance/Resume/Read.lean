import Bzip2.Proofs.StreamInvariance.Machine
import Bzip2.Proofs.StreamInvariance.Resume.Sim

/-!
# Stream invariance: `GET_BITS` and the end of its input

`getBits` (`GET_BITS`, `decompress.c:43-65`) is the only code of the parser that reads input:
`fill` takes bytes into the bit buffer while fewer bits are live than it needs and input is left
(`decompress.c:54-62`). This module is what that loop does when the window's end moves:
* `fill` moves only `bsBuff`, `bsLive` and `pos` (`fill_eq`), and keeps the bits there are to
  read, `bits m = bsLive + 8 * (inEnd - pos)` (`bits_fill`);
* when it found enough bits it finds the same ones with a later end (`fill_extend`); when it did
  not, it stopped at the end (`fill_pos_of_lt`), and going on from there with a later end is
  filling from the start with that end (`fill_resume`);
* it does not see the fields `core` forgets (`fill_core`).
`run_getBits` is the run of `getBits` in these terms.
-/

namespace Bzip2.Proofs.StreamInvariance.Resume.Read

open Bzip2.Oracle Bzip2.Oracle.Stream.Decompress Bzip2.Oracle.Stream.Decompress.Machine
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.StreamInvariance.Resume.Sim

/-- The bits a state can still read: the live ones and those of the bytes left. -/
def bits (m : State) : Nat := m.bsLive + 8 * (m.inEnd - m.pos)

/-- `fill` on a state that needs no byte, or has none left. -/
theorem fill_of_done {m : State} {n : Nat} (h : m.bsLive ≥ n ∨ m.inEnd ≤ m.pos) :
    fill m n = m := by
  rw [fill, ite_eq_left_iff.mpr (fun h' => absurd h h')]

/-- `fill` on a state that needs a byte and has one. -/
theorem fill_of_step {m : State} {n : Nat} (h : ¬ (m.bsLive ≥ n ∨ m.inEnd ≤ m.pos)) :
    fill m n = fill { m with
      bsBuff := (m.bsBuff <<< 8) ||| (m.inp.get! m.pos).toUInt32, bsLive := m.bsLive + 8,
      pos := m.pos + 1 } n := by
  rw [fill, ite_eq_right_iff.mpr (fun h' => absurd h' h)]

/-- `fill` moves only the bit buffer and the position. -/
theorem fill_eq (m : State) (n : Nat) :
    fill m n = { m with
      bsBuff := (fill m n).bsBuff, bsLive := (fill m n).bsLive, pos := (fill m n).pos } := by
  induction m using fill.induct n with
  | case1 m h => rw [fill_of_done h]
  | case2 m h _ ih => rw [fill_of_step h]; exact ih

/-- `fill` keeps the bits there are to read. -/
theorem bits_fill (m : State) (n : Nat) : bits (fill m n) = bits m := by
  induction m using fill.induct n with
  | case1 m h => rw [fill_of_done h]
  | case2 m h _ ih =>
    rw [fill_of_step h, ih]
    simp only [bits] at h ⊢
    omega

/-- `fill` stops with enough bits, or at the end. -/
theorem fill_done (m : State) (n : Nat) :
    (fill m n).bsLive ≥ n ∨ (fill m n).inEnd ≤ (fill m n).pos := by
  induction m using fill.induct n with
  | case1 m h => rw [fill_of_done h]; exact h
  | case2 m h _ ih => rw [fill_of_step h]; exact ih

/-- `fill` does not go past the end. -/
theorem fill_pos_le {m : State} (n : Nat) (h : m.pos ≤ m.inEnd) :
    (fill m n).pos ≤ (fill m n).inEnd := by
  induction m using fill.induct n with
  | case1 m h' => rw [fill_of_done h']; exact h
  | case2 m h' _ ih =>
    rw [fill_of_step h']
    exact ih (by simp only at h' ⊢; omega)

/-- `fill` that did not find enough bits stopped at the end. -/
theorem fill_pos_of_lt {m : State} {n : Nat} (h : m.pos ≤ m.inEnd) (hl : (fill m n).bsLive < n) :
    (fill m n).pos = (fill m n).inEnd := by
  have h1 := fill_pos_le n h
  have h2 := fill_done m n
  omega

/-- `fill` that found enough bits finds the same with a later end of the window. -/
theorem fill_extend {m : State} {n e' : Nat} (he : m.inEnd ≤ e') (hn : n ≤ (fill m n).bsLive) :
    fill { m with inEnd := e' } n = { fill m n with inEnd := e' } := by
  induction m using fill.induct n with
  | case1 m h =>
    rw [fill_of_done h] at hn ⊢
    rw [fill_of_done (m := { m with inEnd := e' }) (Or.inl hn)]
  | case2 m h _ ih =>
    rw [fill_of_step h] at hn ⊢
    have h' : ¬ ((({ m with inEnd := e' } : State)).bsLive ≥ n ∨
        ({ m with inEnd := e' } : State).inEnd ≤ ({ m with inEnd := e' } : State).pos) := by
      simp only at h ⊢
      omega
    rw [fill_of_step h']
    exact ih he hn

/-- `fill` that stopped at the end of the window, given more input, goes on as if it had had all
of it from the start. -/
theorem fill_resume {m : State} {n e' : Nat} (he : m.inEnd ≤ e') :
    fill { fill m n with inEnd := e' } n = fill { m with inEnd := e' } n := by
  induction m using fill.induct n with
  | case1 m h =>
    rw [fill_of_done h]
  | case2 m h _ ih =>
    have h' : ¬ ((({ m with inEnd := e' } : State)).bsLive ≥ n ∨
        ({ m with inEnd := e' } : State).inEnd ≤ ({ m with inEnd := e' } : State).pos) := by
      simp only at h ⊢
      omega
    rw [fill_of_step h, fill_of_step h']
    exact ih he

/-- `fill` does not see what `core` forgets. -/
theorem fill_core (m : State) (n : Nat) : fill (core m) n = core (fill m n) := by
  induction m using fill.induct n with
  | case1 m h =>
    rw [fill_of_done h, fill_of_done (m := core m) h]
  | case2 m h _ ih =>
    rw [fill_of_step h, fill_of_step (m := core m) h]
    exact ih

/-- The bits `getBits` returns, from the state `fill` left. -/
def taken (m : State) (n : Nat) : UInt32 :=
  (m.bsBuff >>> (m.bsLive - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)

/-- Running `getBits`: `fill` after setting the label, then the bits or the end of the call. -/
theorem run_getBits (label : Pc) (n : Nat) (m : State) : (getBits label n).run.run m =
    (let m₁ := fill { m with pc := label } n
    if n ≤ m₁.bsLive then (.ok (taken m₁ n), { m₁ with bsLive := m₁.bsLive - n })
    else (.error .needInput, m₁)) := by
  unfold getBits
  rw [run_bind, run_modifyGet]
  by_cases h : n ≤ (fill { m with pc := label } n).bsLive
  · simp only [ge_iff_le, h, ↓reduceIte]
    rfl
  · simp only [ge_iff_le, h, ↓reduceIte]
    rfl

/-- `getBits` does not see what `core` forgets. -/
theorem getBits_core (label : Pc) (n : Nat) :
    Sim (Img core) (fun _ => True) Any (getBits label n) := by
  intro m₁ m₂ r m₁' hR h
  rw [Img] at hR
  subst hR
  refine ⟨fun _ _ => trivial, fun _ _ => trivial, core m₁', ?_, rfl⟩
  rw [run_getBits] at h ⊢
  have hf : fill { core m₁ with pc := label } n = core (fill { m₁ with pc := label } n) :=
    fill_core { m₁ with pc := label } n
  dsimp only at h ⊢
  rw [hf]
  by_cases hn : n ≤ (fill { m₁ with pc := label } n).bsLive
  · have hn' : n ≤ (core (fill { m₁ with pc := label } n)).bsLive := hn
    simp only [hn, hn', ↓reduceIte] at h ⊢
    cases h
    rfl
  · have hn' : ¬ n ≤ (core (fill { m₁ with pc := label } n)).bsLive := hn
    simp only [hn, hn', ↓reduceIte] at h ⊢
    cases h
    rfl

end Bzip2.Proofs.StreamInvariance.Resume.Read
