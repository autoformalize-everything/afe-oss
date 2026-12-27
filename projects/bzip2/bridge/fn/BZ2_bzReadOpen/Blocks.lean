import fn.BZ2_bzReadOpen.Lifted
import fn.BZ2_bzReadOpen.Memory
import fn.BZ2_bzBuffToBuffDecompress.ParamError

/-!
# `BZ2_bzReadOpen`: the blocks before the allocation, and the error returns

`Goes E n l m l' m'`: from the block `l` in the memory `m` the function comes to the block `l'` in
`m'` within `n` blocks. The lemmas follow `bzlib.c:1101-1115`: `BZ_SETERR` (a test of `bzerror` and
a store), the parameter checks, `ferror`, and the returns of a null handle.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzReadOpen

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_bzBuffToBuffDecompress (or_ofBool)

/-- Within `n` blocks, from `l` in `m` to `l'` in `m'`. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem refl : Goes E 0 l m l m := ⟨0, Nat.le_refl _, fun _ => rfl⟩

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, Nat.le_refl _, fun fuel => by rw [run_step_succ, h]⟩

/-- One block that returns ends the run. -/
theorem ret {p : Ptr} (h : Goes E n l m (.bb120 p) m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok (p, m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb120, run_pure]

end Goes

theorem run_ne_null (E : Env) {m : Mem} {p : Ptr} (h : Usable m p) :
    (ptrNe E p .null).run m = .ok (Bits.ofBool (p != .null), m) := run_ptrNe h (usable_null m)

theorem run_eq_null (E : Env) {m : Mem} {p : Ptr} (h : Usable m p) :
    (ptrEq E p .null).run m = .ok (Bits.ofBool (p == .null), m) := run_ptrEq h (usable_null m)

theorem null_ne : (Ptr.null != Ptr.null) = false := rfl

theorem mem_ne (b : Nat) (o : Int) : (Ptr.mem b o != Ptr.null) = true := by simp

theorem mem_eq (b : Nat) (o : Int) : (Ptr.mem b o == Ptr.null) = false := by simp

/-- **`BZ_SETERR` for `bzerror`**: a block that tests `bzerror` (`bzlib.c:887`), and one that
stores. -/
theorem goes_setErr {E : Env} {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m)
    (v : BitVec 32) {l t l' : Label}
    (test : step E l = (do
      let i ← ptrNe E (errPtr e) Ptr.null
      if (← i.branch) then pure (.jump t) else pure (.jump l')))
    (save : step E t = (do
      store (Bits.ofBitVec v) (errPtr e) 4
      pure (.jump l'))) :
    Goes E 2 l m l' (setErr m e v) := by
  rcases e with _ | ⟨b, o⟩
  · refine (Goes.one ?_).mono (by omega)
    rw [test]
    simp only [run_bind, errPtr, run_ne_null E (usable_null m), null_ne, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, setErr]
  · refine Goes.trans (n := 1) (n' := 1) (Goes.one (m' := m) (l' := t) ?_) (Goes.one ?_)
    · rw [test]
      have ne : (errPtr (some (b, o)) != Ptr.null) = true := mem_ne b o
      simp only [run_bind, run_ne_null E h.usable, ne, Bits.run_branch, ↓reduceIte, run_pure]
    · rw [save]
      simp only [run_bind, run_setErr h v, run_pure]

/-! ## The error returns -/

/-- `BZ_SETERR(BZ_PARAM_ERROR); return NULL` (`bzlib.c:1108`). -/
theorem goes_param {E : Env} {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m) :
    Goes E 3 (.bb33 (errPtr e)) m (.bb120 .null) (setErr m e (BitVec.ofInt 32 (-2))) := by
  refine (goes_setErr h _ (t := .bb35 (errPtr e)) (l' := .bb36) rfl rfl).trans (n' := 1)
    (Goes.one ?_)
  simp only [step, bb36, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `BZ_SETERR(BZ_IO_ERROR); return NULL` (`bzlib.c:1111`). -/
theorem goes_io {E : Env} {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m) :
    Goes E 3 (.bb44 (errPtr e)) m (.bb120 .null) (setErr m e (BitVec.ofInt 32 (-6))) := by
  refine (goes_setErr h _ (t := .bb46 (errPtr e)) (l' := .bb47) rfl rfl).trans (n' := 1)
    (Goes.one ?_)
  simp only [step, bb47, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `BZ_SETERR(BZ_MEM_ERROR); return NULL` (`bzlib.c:1115`). -/
theorem goes_mem {E : Env} {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m) :
    Goes E 3 (.bb56 (errPtr e) .null) m (.bb120 .null) (setErr m e (BitVec.ofInt 32 (-3))) := by
  refine (goes_setErr h _ (t := .bb58 (errPtr e) .null) (l' := .bb59 .null) rfl rfl).trans
    (n' := 1) (Goes.one ?_)
  simp only [step, bb59, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-! ## The checks -/

/-- The condition of `bzlib.c:1103-1107`, on the bits of the arguments. -/
def bad (file : Ptr) (verbosity small : BitVec 32) (unused : Ptr) (nUnused : BitVec 32) : Bool :=
  file == .null || (small != 0 && small != 1) ||
    (verbosity.slt 0 || (4 : BitVec 32).slt verbosity) ||
    (unused == .null && nUnused != 0) ||
    (unused != .null && (nUnused.slt 0 || (5000 : BitVec 32).slt nUnused))

theorem and_ofBool (a b : Bool) : Bits.ofBool a &&& Bits.ofBool b = Bits.ofBool (a && b) := by
  cases a <;> cases b <;> decide

/-- The first `BZ_SETERR` (`bzlib.c:1101`), with the test of the null `bzf`. -/
theorem goes_start {E : Env} {e : Option (Nat × Nat)} {n : Nat} {m : Mem} (h : ErrOk e n m)
    (file : Ptr) (v s : Bits 32) (u : Ptr) (nu : Bits 32) :
    Goes E 3 (.bb (errPtr e) file v s u nu) m (.bb13 (errPtr e) file v s u nu) (setErr m e 0) := by
  refine (goes_setErr h _ (t := .bb8 (errPtr e) file v s u nu)
    (l' := .bb9 (errPtr e) file v s u nu) rfl rfl).trans (n' := 1) (Goes.one ?_)
  simp only [step, bb9, run_bind, run_ne_null E (usable_null _), null_ne, Bits.run_branch,
    Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **The parameter checks** (`bzlib.c:1103-1108`). -/
theorem goes_checks {E : Env} {m : Mem} (arg file : Ptr) (v s : BitVec 32) (u : Ptr)
    (nu : BitVec 32) (uf : Usable m file) (uu : Usable m u) :
    Goes E 6 (.bb13 arg file v s u nu) m
      (if bad file v s u nu then .bb33 arg else .bb41 arg file v s u nu) m := by
  by_cases h1 : (file == .null) = true
  · rw [show bad file v s u nu = true by simp only [bad, h1, Bool.true_or]]
    refine (Goes.one ?_).mono (by omega)
    simp only [step, bb13, run_bind, run_eq_null E uf, h1, Bits.run_branch, ↓reduceIte, run_pure]
  have h1 : (file == .null) = false := by simpa using h1
  refine Goes.trans (n := 1) (n' := 5) (m' := m) (l' := .bb15 arg file v s u nu) (Goes.one ?_) ?_
  · simp only [step, bb13, run_bind, run_eq_null E uf, h1, Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  by_cases h2 : (s != 0 && s != 1) = true
  · rw [show bad file v s u nu = true by simp only [bad, h2, Bool.or_true, Bool.true_or]]
    refine (Goes.one ?_).mono (by omega)
    have s0 : (s == (0 : BitVec 32)) = false := by simp_all
    have s1 : (s == (1 : BitVec 32)) = false := by simp_all
    simp only [step, bb15, run_bind, Bits.run_switch, s0, s1, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  have h2 : (s != 0 && s != 1) = false := by simpa using h2
  refine Goes.trans (n := 1) (n' := 4) (m' := m) (l' := .bb19 arg file v s u nu) (Goes.one ?_) ?_
  · have : s = 0 ∨ s = 1 := by
      by_cases c : s = 0
      · exact Or.inl c
      · exact Or.inr (by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h2; exact h2.resolve_left c)
    rcases this with rfl | rfl
    · simp only [step, bb15, run_bind, Bits.run_switch, BEq.rfl, ↓reduceIte, run_pure]
    · simp only [step, bb15, run_bind, Bits.run_switch, BEq.rfl, ↓reduceIte, run_pure,
        show ((1 : BitVec 32) == 0) = false from rfl, Bool.false_eq_true]
  by_cases h3 : (v.slt 0 || (4 : BitVec 32).slt v) = true
  · rw [show bad file v s u nu = true by simp only [bad, h3, Bool.or_true, Bool.true_or]]
    refine (Goes.one ?_).mono (by omega)
    simp only [step, bb19, run_bind, bits_simp, or_ofBool, h3, Bits.run_branch, ↓reduceIte,
      run_pure]
  have h3 : (v.slt 0 || (4 : BitVec 32).slt v) = false := by simpa using h3
  refine Goes.trans (n := 1) (n' := 3) (m' := m) (l' := .bb23 arg file v s u nu) (Goes.one ?_) ?_
  · simp only [step, bb19, run_bind, bits_simp, or_ofBool, h3, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  have ne : Bits.ne (Bits.ofBitVec nu) (Bits.ofBitVec (0 : BitVec 32)) = Bits.ofBool (nu != 0) := by
    simp only [bits_simp]
  by_cases h4 : (u == .null) = true
  · have h4' : (u != .null) = false := by simp [bne, h4]
    by_cases h5 : (nu != 0) = true
    · rw [show bad file v s u nu = true by
        simp only [bad, h4, h5, Bool.and_true, Bool.or_true, Bool.true_or]]
      refine (Goes.one ?_).mono (by omega)
      simp only [step, bb23, run_bind, run_eq_null E uu, ne, and_ofBool, h4, h5, Bool.and_true,
        Bits.run_branch, ↓reduceIte, run_pure]
    · have h5 : (nu != 0) = false := by simpa using h5
      rw [show bad file v s u nu = false by
        simp only [bad, h1, h2, h3, h4', h5, Bool.and_false, Bool.or_false, Bool.false_and]]
      refine (Goes.trans (n := 1) (n' := 1) (m' := m) (l' := .bb27 arg file v s u nu)
        (Goes.one ?_) (Goes.one ?_)).mono (by omega)
      · simp only [step, bb23, run_bind, run_eq_null E uu, ne, and_ofBool, h5, Bool.and_false,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      · simp only [step, bb27, run_bind, run_ne_null E uu, h4', Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure]
  · have h4 : (u == .null) = false := by simpa using h4
    have h4' : (u != .null) = true := by simp [bne, h4]
    have e : bad file v s u nu = (nu.slt 0 || (5000 : BitVec 32).slt nu) := by
      simp only [bad, h1, h2, h3, h4, h4', Bool.false_and, Bool.false_or, Bool.true_and]
    refine Goes.trans (n := 1) (n' := 2) (m' := m) (l' := .bb27 arg file v s u nu)
      (Goes.one ?_) (Goes.trans (n := 1) (n' := 1) (m' := m) (l' := .bb29 arg file v s u nu)
        (Goes.one ?_) (Goes.one ?_))
    · simp only [step, bb23, run_bind, run_eq_null E uu, ne, and_ofBool, h4, Bool.false_and,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    · simp only [step, bb27, run_bind, run_ne_null E uu, h4', Bits.run_branch, ↓reduceIte,
        run_pure]
    · rw [e]
      cases h6 : (nu.slt 0 || (5000 : BitVec 32).slt nu) <;>
        simp only [step, bb29, run_bind, bits_simp, or_ofBool, h6, Bits.run_branch,
          Bool.false_eq_true, ↓reduceIte, run_pure]

end Bzip2.Bridge.Fn.BZ2_bzReadOpen
