import Bzip2.Oracle.Decompress.Huffman
import fn.BZ2_hbCreateDecodeTables.Spec
import fn.BZ2_hbCreateDecodeTables.Machine

/-!
# `BZ2_hbCreateDecodeTables` (`huffman.c:170-200`) over its AArch64 machine code

`hbCreateDecodeTables_refines` is the result: an `AbiCallOk` contract (ProofLib's AAPCS64 call
rule, over the trusted `Arm64.Step` semantics) for the 588 bytes clang emits for the function,
with `Spec.hbCreateDecodeTablesSpec` as pre- and postcondition: `limit` and `base` end up as the
Oracle's `createDecodeTables` tables, `perm` as the Oracle's in the entries the C code writes.

How it is proved: `hbCreateDecodeTables_model` (`Machine.lean`) is the same contract with the
tables written as the folds of `Model.lean` (a Lean `module` cannot import the Oracle). Here:

* `limit_eq`, `base_eq`, `perm_eq`: the Oracle's loops are those folds (`createDecodeTables`
  unfolds to them, the `perm` table run from the Oracle's 258 zeros);
* `permOuter_sim`: the `perm` loops write the same entries `0 .. pp-1` whatever the array held
  before, and leave the other entries alone; `permOuter_snd` and `permCount_eq`: they end with
  `pp = permCount`;
* `spec_eq`: so `hbCreateDecodeTablesSpec` is `modelSpec` when there are at most 258 lengths
  and `perm` has at least `alphaSize` entries.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables
open Bzip2.Oracle.Decompress.Huffman

/-! ## The Oracle's loops as folds -/

theorem ite_pure_yield' {β : Type} {c : Prop} [Decidable c] (x y : β) :
    (if c then (pure (ForInStep.yield x) : Id (ForInStep β)) else pure (ForInStep.yield y)) =
      pure (ForInStep.yield (if c then x else y)) := by
  split <;> rfl

/-- `huffman.c:185-197` in the Oracle: `limit` is `limitOf` of the counts. -/
theorem limit_eq (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).limit = limitOf (countsOf L) mn mx := by
  unfold createDecodeTables
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- `huffman.c:185-199` in the Oracle: `base` is `baseOf` of the counts. -/
theorem base_eq (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).base = baseOf (countsOf L) mn mx := by
  unfold createDecodeTables
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    Nat.add_sub_add_right]
  rfl

/-- `huffman.c:180-183` in the Oracle: `perm` is `permOuter` from 258 zeros. -/
theorem perm_eq (L : Array UInt8) (mn mx : Nat) :
    (createDecodeTables L mn mx).perm =
      (permOuter L mn (mx + 1 - mn) (Array.replicate 258 0, 0)).1 := by
  unfold createDecodeTables
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    ite_pure_yield', List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  rfl

/-! ## What the `perm` loops write -/

theorem getElem!_setIfInBounds' (a : Array Nat) (i v k : Nat) :
    (a.setIfInBounds i v)[k]! = if i = k ∧ k < a.size then v else a[k]! := by
  by_cases h : i = k
  · subst h
    by_cases hi : i < a.size
    · simp [hi]
    · simp [hi]
  · simp only [h, false_and, ite_false, getElem!_def, Array.getElem?_setIfInBounds_ne h]

/-- Two runs of the `perm` loops from the same `pp = p0` and arrays `A` and `B`: the same `pp`,
the same entries `p0 .. pp-1` (where both arrays have them), the starting entries elsewhere. -/
def PermSim (p0 : Nat) (A B : Array Nat) (s t : Array Nat × Nat) : Prop :=
  s.2 = t.2 ∧ p0 ≤ s.2 ∧ s.1.size = A.size ∧ t.1.size = B.size ∧
  (∀ k, k < A.size → ¬ (p0 ≤ k ∧ k < s.2) → s.1[k]! = A[k]!) ∧
  (∀ k, k < B.size → ¬ (p0 ≤ k ∧ k < t.2) → t.1[k]! = B[k]!) ∧
  (∀ k, k < A.size → k < B.size → p0 ≤ k → k < s.2 → s.1[k]! = t.1[k]!)

theorem permSim_init (A B : Array Nat) : PermSim 0 A B (A, 0) (B, 0) :=
  ⟨rfl, Nat.le_refl 0, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem permStep_sim (L : Array UInt8) (i j p0 : Nat) (A B : Array Nat)
    (s t : Array Nat × Nat) (h : PermSim p0 A B s t) :
    PermSim p0 A B (permStep L i s j) (permStep L i t j) := by
  obtain ⟨h2, hp0, hsA, htB, hA, hB, hAB⟩ := h
  unfold permStep
  by_cases hc : (L[j]!.toNat == i) = true
  · simp only [hc, ↓reduceIte]
    refine ⟨by simp [h2], by simp; omega, by simp [hsA], by simp [htB], ?_, ?_, ?_⟩
    · intro k hk hn
      rw [getElem!_setIfInBounds']
      have hne : ¬ (s.2 = k ∧ k < s.1.size) := by
        intro ⟨he, _⟩; apply hn; simp only at *; omega
      rw [ite_eq_right hne]
      exact hA k hk (by simp only at hn; omega)
    · intro k hk hn
      rw [getElem!_setIfInBounds']
      have hne : ¬ (t.2 = k ∧ k < t.1.size) := by
        intro ⟨he, _⟩; apply hn; simp only at *; omega
      rw [ite_eq_right hne]
      exact hB k hk (by simp only at hn; omega)
    · intro k hkA hkB hk1 hk2
      simp only at hk2
      rw [getElem!_setIfInBounds', getElem!_setIfInBounds']
      by_cases he : s.2 = k
      · have hs' : s.2 = k ∧ k < s.1.size := ⟨he, by omega⟩
        have ht' : t.2 = k ∧ k < t.1.size := ⟨by omega, by omega⟩
        rw [ite_eq_left hs', ite_eq_left ht']
      · have hs' : ¬ (s.2 = k ∧ k < s.1.size) := fun h => he h.1
        have ht' : ¬ (t.2 = k ∧ k < t.1.size) := fun h => he (by omega)
        rw [ite_eq_right hs', ite_eq_right ht']
        exact hAB k hkA hkB hk1 (by omega)
  · have hc' : (L[j]!.toNat == i) = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]
    exact ⟨h2, hp0, hsA, htB, hA, hB, hAB⟩

theorem foldl_rel {α σ : Type} (R : σ → σ → Prop) (f : σ → α → σ)
    (hf : ∀ s t a, R s t → R (f s a) (f t a)) :
    ∀ (l : List α) (s t : σ), R s t → R (l.foldl f s) (l.foldl f t) := by
  intro l
  induction l with
  | nil => intro s t h; exact h
  | cons a l ih => intro s t h; exact ih _ _ (hf s t a h)

theorem permInner_sim (L : Array UInt8) (i j r p0 : Nat) (A B : Array Nat)
    (s t : Array Nat × Nat) (h : PermSim p0 A B s t) :
    PermSim p0 A B (permInner L i j r s) (permInner L i j r t) :=
  foldl_rel (PermSim p0 A B) (permStep L i) (fun s t a h => permStep_sim L i a p0 A B s t h)
    _ s t h

theorem permOuter_sim (L : Array UInt8) (i r p0 : Nat) (A B : Array Nat)
    (s t : Array Nat × Nat) (h : PermSim p0 A B s t) :
    PermSim p0 A B (permOuter L i r s) (permOuter L i r t) :=
  foldl_rel (PermSim p0 A B) (fun s i => permInner L i 0 L.size s)
    (fun s t a h => permInner_sim L a 0 L.size p0 A B s t h) _ s t h

/-! ## How many entries they write -/

theorem permInner_snd (L : Array UInt8) (i : Nat) :
    ∀ r j (s : Array Nat × Nat), (permInner L i j r s).2 = s.2 + cntEq L i j r := by
  intro r
  induction r with
  | zero => intro j s; simp [permInner, cntEq]
  | succ r ih =>
    intro j s
    rw [permInner_succ, ih, permStep_snd, cntEq_succ]
    omega

theorem cntIn_empty (L : Array UInt8) (lo hi : Nat) (h : hi < lo) : cntIn L lo hi = 0 := by
  unfold cntIn
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a _
  simp only [decide_eq_true_eq]
  omega

theorem permOuter_snd (L : Array UInt8) (mx : Nat) :
    ∀ r i (s : Array Nat × Nat), i + r = mx + 1 → (permOuter L i r s).2 = s.2 + cntIn L i mx := by
  intro r
  induction r with
  | zero =>
    intro i s h
    rw [cntIn_empty L i mx (by omega)]
    rfl
  | succ r ih =>
    intro i s h
    rw [permOuter_succ, ih (i + 1) _ (by omega), permInner_snd, cntIn_split L i mx (by omega)]
    omega

theorem toList_eq_map (L : Array UInt8) : L.toList = (List.range' 0 L.size).map (fun j => L[j]!) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
      Array.getElem_toList]
    simp only [Array.length_toList] at h1
    rw [getElem!_pos L n h1]

theorem permCount_eq (L : Array UInt8) (mn mx : Nat) : permCount L mn mx = cntIn L mn mx := by
  unfold permCount cntIn
  rw [toList_eq_map, List.filter_map, List.length_map]
  rfl

theorem ext_getElem! (a b : Array Nat) (hs : a.size = b.size)
    (h : ∀ k, k < a.size → a[k]! = b[k]!) : a = b := by
  apply Array.ext hs
  intro k h1 h2
  have := h k h1
  rwa [getElem!_pos a k h1, getElem!_pos b k h2] at this

theorem getElem!_extract_append (T P : Array Nat) (c k : Nat) (hcT : c ≤ T.size)
    (hcP : c ≤ P.size) (hk : k < P.size) :
    (T.extract 0 c ++ P.extract c P.size)[k]! = if k < c then T[k]! else P[k]! := by
  have hs : k < (T.extract 0 c ++ P.extract c P.size).size := by
    simp only [Array.size_append, Array.size_extract]; omega
  rw [getElem!_pos _ k hs, Array.getElem_append]
  by_cases hkc : k < c
  · have h1 : k < (T.extract 0 c).size := by simp only [Array.size_extract]; omega
    rw [dite_eq_left h1, ite_eq_left hkc, Array.getElem_extract, getElem!_pos T k (by omega)]
    simp
  · have h1 : ¬ k < (T.extract 0 c).size := by simp only [Array.size_extract]; omega
    rw [dite_eq_right h1, ite_eq_right hkc, Array.getElem_extract, getElem!_pos P k hk]
    congr 1
    simp only [Array.size_extract]
    omega

/-- `perm` after the call, `permAfter`, is what the `perm` loops leave in `P`. -/
theorem permAfter_eq (L : Array UInt8) (mn mx : Nat) (P : Array Nat) (hP : L.size ≤ P.size)
    (h258 : L.size ≤ 258) :
    permAfter L mn mx P = (permOuter L mn (mx + 1 - mn) (P, 0)).1 := by
  obtain ⟨h2, _, hsA, htB, hA, _, hAB⟩ := permOuter_sim L mn (mx + 1 - mn) 0 P
    (Array.replicate 258 0) (P, 0) (Array.replicate 258 0, 0) (permSim_init _ _)
  have hq : (permOuter L mn (mx + 1 - mn) (P, 0)).2 = permCount L mn mx := by
    rw [permCount_eq]
    by_cases hle : mn ≤ mx
    · rw [permOuter_snd L mx (mx + 1 - mn) mn (P, 0) (by omega)]
      exact Nat.zero_add _
    · rw [cntIn_empty L mn mx (by omega), show mx + 1 - mn = 0 by omega]
      rfl
  have hc : permCount L mn mx ≤ L.size := by rw [permCount_eq]; exact cntIn_le L mn mx
  simp only [Array.size_replicate] at htB hAB
  unfold permAfter
  rw [perm_eq]
  symm
  apply ext_getElem!
  · simp only [Array.size_append, Array.size_extract, htB, hsA]
    omega
  · intro k hk
    rw [hsA] at hk
    by_cases hkc : k < permCount L mn mx
    · rw [hAB k hk (by omega) (Nat.zero_le _) (by omega),
        getElem!_extract_append _ _ _ k (by rw [htB]; omega) (by omega) hk, ite_eq_left hkc]
    · rw [hA k hk (by omega),
        getElem!_extract_append _ _ _ k (by rw [htB]; omega) (by omega) hk, ite_eq_right hkc]

/-! ## The result -/

/-- With at most 258 symbols and `perm` at least `alphaSize` long, the contract with the Oracle's
tables is the one with the model's. -/
theorem spec_eq (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac)
    (hP : L.size ≤ P.size) (h258 : L.size ≤ 258) :
    hbCreateDecodeTablesSpec L P mn mx dq = modelSpec L P mn mx dq := by
  unfold hbCreateDecodeTablesSpec modelSpec
  rw [limit_eq, base_eq, permAfter_eq L mn mx P hP h258]

/-- **`BZ2_hbCreateDecodeTables`, as compiled by clang -O2 for AArch64, builds the Oracle's
decoding tables.** For every placement `pl` of the function's code atom (the 588 bytes of
`.text.BZ2_hbCreateDecodeTables` in `huffman.o`) and every input the decompressor can give it
(`minLen < 2 ^ 31`, `maxLen ≤ 21`, at most 258 lengths, each at most 21, `perm` with at least
`alphaSize` entries; `limit`, `base`, `perm` and `length` disjoint because they are separate
resources), a call that follows AAPCS64 returns to `x30` with the callee-saved registers and `sp`
preserved, all other memory unchanged, `length` unchanged, `limit` and `base` holding
`createDecodeTables`'s tables and `perm` holding `permAfter`: the Oracle's entries where the C
code writes, the old ones elsewhere. `AbiCallOk` is total: the call does return. -/
theorem hbCreateDecodeTables_refines (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (L : Array UInt8) (P : Array Nat) (mn mx : Nat) (dq : Dfrac)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21) (h258 : L.size ≤ 258)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (hP : L.size ≤ P.size) :
    AbiCallOk onExit (pl.atomAddr bZ2_hbCreateDecodeTablesAtom.id)
      (CodeAtomLoaded bZ2_hbCreateDecodeTablesAtom pl)
      (hbCreateDecodeTablesSpec L P mn mx dq).toAbiSpec := by
  rw [spec_eq L P mn mx dq hP h258]
  exact hbCreateDecodeTables_model onExit pl L P mn mx dq hmn hmx (by omega) hL hP

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
