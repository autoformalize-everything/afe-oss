import Bzip2.Proofs.Huffman.DecodeTables
import Mathlib.Tactic

/-!
# `BZ2_hbCreateDecodeTables`: the Oracle's loops, pass by pass

`Bzip2.Proofs.Huffman.DecodeTables.createDecodeTables_eq` writes the Oracle function
`Oracle.Decompress.Huffman.createDecodeTables` as five folds over `List.range'`, one per loop of
`huffman.c:180-199` (`permLoop`, `countLoop`, `sumLoop`, `limitLoop`, `fixLoop`). The C runs
those loops pass by pass, so this module names each fold's step (`permStep`, `countStep`, ...)
and the state after the first `k` passes (`countPre`, `sumPre`, `limPre`, `fixPre`), and
proves what the C's overflow checks need of them:

* counts and prefix sums lie in `0..alphaSize` (`countPre_bound`, `sumPre_get`, `base1_get`);
* `vec` and `limit` fit an `Int32` (`vec_fits`): with `R` the number of symbols of the lengths
  still to come, `vec + R` at most doubles per length, so `vec` stays below
  `alphaSize * 2 ^ 22`, as in round 0;
* the `perm` loop sets `nPerm` entries, one per symbol whose length is in `minLen..maxLen`
  (`permLoop_snd`).

The facts about prefix sums need every length to be at most 21: `base[length[i] + 1]` must be
one of the 23 entries (`huffman.c:186`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables
open Bzip2.Proofs.Huffman.Loops (ite_of_true ite_of_false getElem!_set! getElem!_modify
  getElem!_replicate)

/-- One pass of the counting loop (`huffman.c:186`): `base[length[a] + 1]++`. -/
def countStep (L : Array UInt8) (b : Array Int) (a : Nat) : Array Int :=
  b.modify (L[a]!.toNat + 1) fun x => x + 1

/-- One pass of the prefix sums (`huffman.c:188`): `base[a] += base[a - 1]`. -/
def sumStep (b : Array Int) (a : Nat) : Array Int := b.set! a (b[a]! + b[a - 1]!)

/-- One pass of the `limit` loop (`huffman.c:194-196`), on `limit` and `vec`. -/
def limStep (base : Array Int) (b : Array Int × Int) (a : Nat) : Array Int × Int :=
  (b.1.set! a (b.2 + (base[a + 1]! - base[a]!) - 1), (b.2 + (base[a + 1]! - base[a]!)) * 2)

/-- One pass of the fix-up of `base` (`huffman.c:199`). -/
def fixStep (limit : Array Int) (b : Array Int) (a : Nat) : Array Int :=
  b.set! a ((limit[a - 1]! + 1) * 2 - b[a]!)

/-- One pass of the inner `perm` loop (`huffman.c:183`), for length `i`, on `perm` and `pp`. -/
def permStep (L : Array UInt8) (i : Nat) (b : Array Nat × Nat) (j : Nat) : Array Nat × Nat :=
  if (L[j]!.toNat == i) = true then (b.1.set! b.2 j, b.2 + 1) else b

/-- One pass of the outer `perm` loop (`huffman.c:182-183`): the symbols of length `i`. -/
def permRow (L : Array UInt8) (b : Array Nat × Nat) (i : Nat) : Array Nat × Nat :=
  (List.range' 0 L.size).foldl (permStep L i) b

theorem countLoop_eq (L : Array UInt8) :
    countLoop L = (List.range' 0 L.size).foldl (countStep L) (Array.replicate maxCodeLen 0) := rfl

theorem sumLoop_eq (b : Array Int) : sumLoop b = (List.range' 1 22).foldl sumStep b := rfl

theorem limitLoop_eq (base : Array Int) (mn mx : Nat) :
    limitLoop base mn mx =
      (List.range' mn (mx + 1 - mn)).foldl (limStep base) (Array.replicate maxCodeLen 0, 0) := rfl

theorem fixLoop_eq (limit base : Array Int) (mn mx : Nat) :
    fixLoop limit base mn mx =
      (List.range' (mn + 1) (mx + 1 - (mn + 1))).foldl (fixStep limit) base := rfl

theorem permLoop_eq (L : Array UInt8) (mn mx : Nat) :
    permLoop L mn mx =
      (List.range' mn (mx + 1 - mn)).foldl (permRow L) (Array.replicate maxAlphaSize 0, 0) := rfl

/-- A fold over `range' s (k + 1)` is one more step after the fold over `range' s k`. -/
theorem foldl_range'_succ {β : Type} (f : β → Nat → β) (s k : Nat) (b : β) :
    (List.range' s (k + 1)).foldl f b = f ((List.range' s k).foldl f b) (s + k) := by
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]


/-! ### The counting loop (`huffman.c:185-186`) -/

/-- `base` after counting the first `j` symbols. -/
def countPre (L : Array UInt8) (j : Nat) : Array Int :=
  (List.range' 0 j).foldl (countStep L) (Array.replicate maxCodeLen 0)

theorem countPre_succ (L : Array UInt8) (j : Nat) :
    countPre L (j + 1) = countStep L (countPre L j) j := by
  rw [countPre, foldl_range'_succ, Nat.zero_add]; rfl

theorem countPre_size (L : Array UInt8) (j : Nat) : (countPre L j).size = 23 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [countPre_succ, countStep, Array.size_modify, ih]

theorem countPre_bound (L : Array UInt8) (j : Nat) :
    ∀ n : Nat, 0 ≤ (countPre L j)[n]! ∧ (countPre L j)[n]! ≤ j := by
  induction j with
  | zero =>
    intro n
    simp only [countPre, List.range'_zero, List.foldl_nil, getElem!_replicate]
    split <;> simp
  | succ j ih =>
    intro n
    rw [countPre_succ, countStep, getElem!_modify]
    have := ih n
    split <;> omega

/-! ### The prefix sums (`huffman.c:188`) -/

/-- The number of symbols whose length is below `n`. -/
def below (L : Array UInt8) (n : Nat) : Nat := (lensOf L).countP (· < n)

theorem below_le (L : Array UInt8) (n : Nat) : below L n ≤ L.size := by
  rw [below, ← lensOf_length L]; exact List.countP_le_length

theorem below_mono (L : Array UInt8) {n n' : Nat} (h : n ≤ n') : below L n ≤ below L n' := by
  unfold below
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem lens_bound (L : Array UInt8) (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) :
    ∀ x ∈ lensOf L, x + 1 < maxCodeLen := by
  intro x hx
  simp only [lensOf, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have := hlens j (by simpa using hj)
  rw [getElem!_pos L j (by simpa using hj)] at this
  simp only [Array.getElem_toList] at *
  show _ < 23
  omega

theorem countLoop_bound (L : Array UInt8) (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (n : Nat) :
    0 ≤ (countLoop L)[n]! ∧ (countLoop L)[n]! ≤ L.size := by
  rw [countLoop_get L (lens_bound L hlens)]
  split
  · simp
  · have := List.count_le_length (a := n - 1) (l := lensOf L)
    rw [lensOf_length] at this
    omega

/-- `base` after the first `k` passes of the prefix sums. -/
def sumPre (L : Array UInt8) (k : Nat) : Array Int := (List.range' 1 k).foldl sumStep (countLoop L)

theorem sumPre_succ (L : Array UInt8) (k : Nat) :
    sumPre L (k + 1) = sumStep (sumPre L k) (k + 1) := by
  rw [sumPre, foldl_range'_succ, Nat.add_comm 1 k]; rfl

theorem sumPre_get (L : Array UInt8) (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (k : Nat)
    (hk : k ≤ 22) : (sumPre L k).size = 23 ∧
      ∀ n, (sumPre L k)[n]! = if n ≤ k then (below L n : Int) else (countLoop L)[n]! := by
  have hl := lens_bound L hlens
  have h0 : (countLoop L)[0]! = ((below L 0 : Nat) : Int) := by
    rw [countLoop_get L hl]; simp [below]
  have hP : ∀ a, 1 ≤ a → a < maxCodeLen →
      (countLoop L)[a]! + ((below L (a - 1) : Nat) : Int) = ((below L a : Nat) : Int) := by
    intro a ha _
    rw [countLoop_get L hl, ite_of_false (by omega)]
    have := countP_lt_succ (lensOf L) (a - 1)
    rw [Nat.sub_add_cancel ha] at this
    simp only [below]
    omega
  exact sumLoop_inv (countLoop L) (countLoop_size L) (fun n => ((below L n : Nat) : Int)) h0 hP k
    (by show k + 1 ≤ 23; omega)

/-- The prefix sums, as the limit and fix-up loops read them. -/
theorem base1_get (L : Array UInt8) (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (n : Nat)
    (hn : n ≤ 22) : (sumLoop (countLoop L))[n]! = (below L n : Int) := by
  have := (sumPre_get L hlens 22 (Nat.le_refl 22)).2 n
  rw [ite_of_true hn] at this
  exact this


/-! ### The `limit` loop (`huffman.c:190-197`) -/

/-- The number of symbols of length `a`: what `base[a + 1] - base[a]` reads. -/
def dcnt (L : Array UInt8) (a : Nat) : Int := (below L (a + 1) : Int) - below L a

/-- `vec` on entering length `mn + k`. -/
def vecSeq (L : Array UInt8) (mn : Nat) : Nat → Int
  | 0 => 0
  | k + 1 => (vecSeq L mn k + dcnt L (mn + k)) * 2

/-- `limit` and `vec` after the first `k` passes of the `limit` loop. -/
def limPre (L : Array UInt8) (mn k : Nat) : Array Int × Int :=
  (List.range' mn k).foldl (limStep (sumLoop (countLoop L))) (Array.replicate maxCodeLen 0, 0)

theorem limPre_succ (L : Array UInt8) (mn k : Nat) :
    limPre L mn (k + 1) = limStep (sumLoop (countLoop L)) (limPre L mn k) (mn + k) := by
  rw [limPre, foldl_range'_succ]; rfl

theorem limPre_get (L : Array UInt8) (hlens : ∀ j < L.size, L[j]!.toNat ≤ 21) (mn k : Nat)
    (hk : mn + k < 23) :
    (limPre L mn k).1.size = 23 ∧ (limPre L mn k).2 = vecSeq L mn k ∧
      ∀ n, (limPre L mn k).1[n]! =
        if mn ≤ n ∧ n < mn + k then vecSeq L mn (n - mn) + dcnt L n - 1 else 0 := by
  have hD : ∀ a, a + 1 < maxCodeLen →
      (sumLoop (countLoop L))[a + 1]! - (sumLoop (countLoop L))[a]! = dcnt L a := by
    intro a ha
    have h23 : maxCodeLen = 23 := rfl
    rw [base1_get L hlens (a + 1) (by omega), base1_get L hlens a (by omega)]; rfl
  obtain ⟨h1, h2, h3⟩ := limitLoop_inv (sumLoop (countLoop L)) mn (dcnt L) (vecSeq L mn)
    (fun k => vecSeq L mn k + dcnt L (mn + k) - 1) hD rfl (fun _ => rfl) (fun _ => rfl) k hk
  have h3' : ∀ n, (limPre L mn k).1[n]! =
      if mn ≤ n ∧ n < mn + k then vecSeq L mn (n - mn) + dcnt L (mn + (n - mn)) - 1 else 0 := h3
  refine ⟨h1, h2, fun n => ?_⟩
  rw [h3' n]
  split
  · rw [show mn + (n - mn) = n by omega]
  · rfl

theorem dcnt_nonneg (L : Array UInt8) (a : Nat) : 0 ≤ dcnt L a := by
  have := below_mono L (Nat.le_add_right a 1); unfold dcnt; omega

/-- `vec` stays within `alphaSize * 2 ^ k`: with `R` the symbols of the lengths still to come,
`vec + R` at most doubles per length (round 0's bound, `vec` now counting each symbol once). -/
theorem vecSeq_bound (L : Array UInt8) (mn mx : Nat) :
    ∀ k, mn + k ≤ mx + 1 → 0 ≤ vecSeq L mn k ∧
      vecSeq L mn k + ((below L (mx + 1) : Int) - below L (mn + k)) ≤ L.size * 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    have := below_le L (mx + 1)
    simp only [vecSeq, pow_zero, mul_one, Nat.add_zero]
    omega
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hd := dcnt_nonneg L (mn + k)
    have hm := below_mono L (show mn + k + 1 ≤ mx + 1 by omega)
    simp only [vecSeq, dcnt] at hd ⊢
    rw [show mn + (k + 1) = mn + k + 1 by omega, pow_succ]
    constructor
    · omega
    · rw [← mul_assoc]
      generalize (L.size : Int) * 2 ^ k = T at h1 ⊢
      omega

/-- In the `limit` loop's pass for length `mn + k`: `vec + base[i+1] - base[i]` and its double fit
an `Int32` (with `alphaSize ≤ 258`). -/
theorem vec_fits (L : Array UInt8) (hA : L.size ≤ 258) (mn mx : Nat) (k : Nat)
    (hk : mn + k ≤ mx) (hk21 : k ≤ 21) :
    0 ≤ vecSeq L mn k ∧ 0 ≤ dcnt L (mn + k) ∧
      (vecSeq L mn k + dcnt L (mn + k)) * 2 ≤ 258 * 2 ^ 22 := by
  obtain ⟨h0, h1⟩ := vecSeq_bound L mn mx k (by omega)
  have hd := dcnt_nonneg L (mn + k)
  have hm := below_mono L (show mn + k + 1 ≤ mx + 1 by omega)
  refine ⟨h0, hd, ?_⟩
  have hp : (2 : Int) ^ k ≤ 2 ^ 21 := pow_le_pow_right₀ (by norm_num) hk21
  have hA' : (L.size : Int) ≤ 258 := by exact_mod_cast hA
  have : (L.size : Int) * 2 ^ k ≤ 258 * 2 ^ 21 :=
    mul_le_mul hA' hp (by positivity) (by norm_num)
  unfold dcnt at hd ⊢
  omega

/-! ### The fix-up of `base` (`huffman.c:198-199`) -/

/-- `base` after the first `k` passes of the fix-up, with `limit` the `limit` loop's. -/
def fixPre (L : Array UInt8) (mn mx k : Nat) : Array Int :=
  (List.range' (mn + 1) k).foldl (fixStep (limPre L mn (mx + 1 - mn)).1) (sumLoop (countLoop L))

theorem fixPre_succ (L : Array UInt8) (mn mx k : Nat) :
    fixPre L mn mx (k + 1) =
      fixStep (limPre L mn (mx + 1 - mn)).1 (fixPre L mn mx k) (mn + 1 + k) := by
  rw [fixPre, foldl_range'_succ]; rfl

theorem fixPre_get (L : Array UInt8) (mn mx k : Nat) (hk : mn + 1 + k ≤ 23) :
    (fixPre L mn mx k).size = 23 ∧ ∀ n, (fixPre L mn mx k)[n]! =
      if mn + 1 ≤ n ∧ n < mn + 1 + k then
        ((limPre L mn (mx + 1 - mn)).1[n - 1]! + 1) * 2 - (sumLoop (countLoop L))[n]!
      else (sumLoop (countLoop L))[n]! := by
  have hs : (sumLoop (countLoop L)).size = 23 := by
    rw [sumLoop_eq]
    suffices ∀ (l : List Nat) (b : Array Int), (l.foldl sumStep b).size = b.size by
      rw [this, countLoop_size]; rfl
    intro l
    induction l with
    | nil => intro b; rfl
    | cons x t ih => intro b; rw [List.foldl_cons, ih, sumStep, Array.size_set!]
  obtain ⟨h1, h2⟩ := fixLoop_inv (limPre L mn (mx + 1 - mn)).1 (sumLoop (countLoop L)) mn k
    (by rw [hs]; exact hk)
  have h1' : (fixPre L mn mx k).size = (sumLoop (countLoop L)).size := h1
  have h2' : ∀ n, (fixPre L mn mx k)[n]! =
      if mn + 1 ≤ n ∧ n < mn + 1 + k then
        ((limPre L mn (mx + 1 - mn)).1[n - 1]! + 1) * 2 - (sumLoop (countLoop L))[n]!
      else (sumLoop (countLoop L))[n]! := h2
  exact ⟨h1'.trans hs, h2'⟩


/-! ### `perm` (`huffman.c:180-183`) -/

/-- The number of `perm` entries `BZ2_hbCreateDecodeTables` sets: the symbols `j < alphaSize`
whose length is in `minLen..maxLen`. -/
def nPerm (L : Array UInt8) (mn mx : Nat) : Nat :=
  (List.range L.size).countP fun j => decide (mn ≤ L[j]!.toNat ∧ L[j]!.toNat ≤ mx)

theorem permFold_snd (L : Array UInt8) (i : Nat) :
    ∀ (js : List Nat) (b : Array Nat × Nat),
      (js.foldl (permStep L i) b).2 = b.2 + js.countP (fun j => L[j]!.toNat == i) := by
  intro js
  induction js with
  | nil => intro b; simp
  | cons j t ih =>
    intro b
    rw [List.foldl_cons, ih, List.countP_cons]
    unfold permStep
    split <;> simp_all; omega

theorem permFold_size (L : Array UInt8) (i : Nat) :
    ∀ (js : List Nat) (b : Array Nat × Nat), (js.foldl (permStep L i) b).1.size = b.1.size := by
  intro js
  induction js with
  | nil => intro b; rfl
  | cons j t ih =>
    intro b
    rw [List.foldl_cons, ih]
    unfold permStep
    split <;> simp

theorem permRows_snd (L : Array UInt8) :
    ∀ (s m : Nat) (b : Array Nat × Nat), ((List.range' m s).foldl (permRow L) b).2 =
      b.2 + (List.range' 0 L.size).countP
        (fun j => decide (m ≤ L[j]!.toNat ∧ L[j]!.toNat < m + s)) := by
  intro s
  induction s with
  | zero =>
    intro m b
    simp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    rw [List.countP_eq_zero.mpr fun a _ => by simp only [decide_eq_true_eq]; omega, Nat.add_zero]
  | succ s ih =>
    intro m b
    rw [foldl_range'_succ, permRow, permFold_snd, ih, countP_split, Nat.add_assoc]

theorem permRows_size (L : Array UInt8) :
    ∀ (is : List Nat) (b : Array Nat × Nat), (is.foldl (permRow L) b).1.size = b.1.size := by
  intro is
  induction is with
  | nil => intro b; rfl
  | cons i t ih => intro b; rw [List.foldl_cons, ih, permRow, permFold_size]

theorem permLoop_snd (L : Array UInt8) (mn mx : Nat) : (permLoop L mn mx).2 = nPerm L mn mx := by
  rw [permLoop_eq, permRows_snd, nPerm, List.range_eq_range']
  simp only [Nat.zero_add]
  apply List.countP_congr
  intro j _
  simp only [decide_eq_true_eq]
  omega

/-- The `perm` entries set so far, as the `Int32`s the C stores. -/
def permC (P : Array Nat) (pp : Nat) : List (BitVec 32) := (P.toList.take pp).map (BitVec.ofNat 32)

theorem permC_length (P : Array Nat) (pp : Nat) (h : pp ≤ P.size) : (permC P pp).length = pp := by
  simp [permC]; omega

theorem permC_push (P : Array Nat) (pp j : Nat) (h : pp < P.size) :
    permC (P.set! pp j) (pp + 1) = permC P pp ++ [BitVec.ofNat 32 j] := by
  simp only [permC, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.take_set]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]
  simp only [Option.toList_some]
  rw [List.set_append_right _ _ (by simp)]
  have : pp - min pp P.size = 0 := by omega
  simp [this]


/-! ### Arrays as the lists of `Int32`s the C stores -/

theorem map_set! {α β : Type} (g : α → β) (B : Array α) (a : Nat) (v : α) :
    (B.set! a v).toList.map g = (B.toList.map g).set a (g v) := by
  simp [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

theorem map_modify {α β : Type} [Inhabited α] (g : α → β) (B : Array α) (a : Nat) (f : α → α)
    (ha : a < B.size) : (B.modify a f).toList.map g = (B.toList.map g).set a (g (f B[a]!)) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getElem_set, getElem!_pos B a ha]
    split <;> simp_all

theorem map_get! {α β : Type} [Inhabited α] [Inhabited β] (g : α → β) (B : Array α) (k : Nat)
    (hk : k < B.size) : (B.toList.map g)[k]! = g B[k]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hk, getElem!_pos B k hk]
  rfl

end Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables
