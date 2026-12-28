import fn.BZ2_bzWriteClose64.Lifted
import fn.BZ2_bzWrite.Blocks

/-!
# Bounded paths and optional word stores

As in BZ2_bzWrite/Blocks.lean, compose paths by adding bounds on the number of
blocks. The four counters and the error pointer all use the same conditional store.
Use the slot and memory definitions of BZ2_bzWriteOpen.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzWriteClose64

open Bzip2.Bridge
open BZ2_bzDecompressInit (Address Region)
open BZ2_bzWrite (setBoth region_err usable_handle store_lastErr)
open BZ2_bzWriteOpen (errPtr setErr IntAt errPtr_usable run_store_err gep_handle store_handle
  handle_ne)

/-- Within `n` blocks, from `l` in `m` to `l'` in `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

theorem refl : Goes E 0 l m l m := ⟨0, le_rfl, fun _ => rfl⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, le_rfl, fun fuel => by rw [run_step_succ, h]⟩

/-- The block that returns ends the run. -/
theorem ret (h : Goes E n l m .bb178 m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok ((), m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb178, run_pure]

end Goes

variable {E : Env} {err : Option Address} {n : Nat} {m m' : Mem} {f : Ptr}

/-! ## `BZ_SETERR` -/

/-- `if (bzerror != NULL) *bzerror = v`: a test and a store. -/
theorem goes_err (h : ∀ e, err = some e → IntAt m e) (v : BitVec 32) {l t l' : Label}
    (s1 : step E l = (do
      let i ← ptrNe E (errPtr err) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l')))
    (s2 : step E t = (do
      store (Bits.ofBitVec v) (errPtr err) 4
      pure (.jump l'))) :
    Goes E 2 l m l' (setErr err v m) := by
  have hc := run_ptrNe (E := E) (errPtr_usable h) (usable_null m)
  cases err with
  | none =>
    have hb : (errPtr none != Ptr.null) = false := rfl
    refine (Goes.one ?_).mono (by omega)
    rw [s1]
    simp only [run_bind, hc, Bits.run_branch, hb, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | some e =>
    have hb : (errPtr (some e) != Ptr.null) = true := rfl
    refine Goes.trans (n := 1) (n' := 1) (m' := m) (l' := t) (Goes.one ?_) (Goes.one ?_)
    · rw [s1]
      simp only [run_bind, hc, Bits.run_branch, hb, ↓reduceIte, run_pure]
    · rw [s2]
      simp only [run_bind, run_store_err (h e rfl), run_pure]

/-- **`BZ_SETERR` with a handle**: two tests and two stores. -/
theorem goes_exit (h : ∀ e, err = some e → IntAt m e) (r : Region m ⟨n, 0⟩ 5104) (v : BitVec 32)
    {l t l1 t1 l2 : Label}
    (s1 : step E l = (do
      let i ← ptrNe E (errPtr err) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l1)))
    (s2 : step E t = (do
      store (Bits.ofBitVec v) (errPtr err) 4
      pure (.jump l1)))
    (s3 : step E l1 = (do
      let i ← ptrNe E (.mem n 0) Ptr.null
      if (← i.branch) then pure (.jump t1) else pure (.jump l2)))
    (s4 : step E t1 = (do
      let i ← gep (.mem n 0) [5096]
      store (Bits.ofBitVec v) i 8
      pure (.jump l2))) :
    Goes E 4 l m l2 (setBoth err n v m) := by
  have r' := region_err (err := err) r v
  refine (goes_err h v s1 s2).trans (n' := 2) (Goes.trans (n := 1) (n' := 1)
    (m' := setErr err v m) (l' := t1) (Goes.one ?_) (Goes.one ?_))
  · rw [s3]
    simp only [run_bind, run_ptrNe (usable_handle r') (usable_null _), handle_ne,
      Bits.run_branch, ↓reduceIte, run_pure]
  · rw [s4]
    have e := store_lastErr r' v
    rw [run_bind] at e ⊢
    rw [gep_handle r' (by decide) (by decide) (by decide)] at e ⊢
    dsimp only at e ⊢
    rw [run_bind, e]
    rfl

end Bzip2.Bridge.Fn.BZ2_bzWriteClose64
