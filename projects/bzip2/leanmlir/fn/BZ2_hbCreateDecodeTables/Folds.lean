import Bzip2.Proofs.Huffman.DecodeTables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# `BZ2_hbCreateDecodeTables`: the Oracle's loops after `k` passes

`Bzip2.Proofs.Huffman.DecodeTables` writes the loops of
`Bzip2.Oracle.Decompress.Huffman.createDecodeTables` as folds over `List.range'`
(`countLoop`, `sumLoop`, `limitLoop`, `fixLoop`). The program's loops are proved pass by pass
(`Loops.lean`), so this module names the state of each fold after its first `k` passes
(`cntAt`, `sumAt`, `limAt`, `fixAt`), with one pass as a `set!` of one entry, and bounds the
values the C code computes with `Int32` arithmetic: every count is at most `alphaSize`, and `vec`
(`huffman.c:194-196`) stays below `2^21 alphaSize`, so no `nsw` operation overflows.

Everything here is about the Oracle's pure functions; the lengths are at most 21 (the C indexes
`base[length[i]+1]` in a 23-entry array, `huffman.c:186`), and need not be in `1..20`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables

open Bzip2.Oracle.Decompress.Huffman Bzip2.Proofs.Huffman.DecodeTables Bzip2.Proofs.Huffman.Loops

/-! ### The lengths -/

theorem mem_lensOf {L : Array UInt8} {x : Nat} (h : x ∈ lensOf L) :
    ∃ j < L.size, L[j]!.toNat = x := by
  unfold lensOf at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  simp only [Array.length_toList] at hj
  exact ⟨j, hj, by rw [getElem!_pos L j hj]; simp⟩

theorem lensOf_le {L : Array UInt8} (h : ∀ j < L.size, L[j]!.toNat ≤ 21) :
    ∀ x ∈ lensOf L, x + 1 < maxCodeLen := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_lensOf hx
  have := h j hj
  simp only [maxCodeLen]; omega

/-- The number of lengths below `n`: `base[n]` after the prefix sums (`huffman.c:188`). -/
def below (L : Array UInt8) (n : Nat) : Int := ((lensOf L).countP (· < n) : Nat)

theorem below_nonneg (L : Array UInt8) (n : Nat) : 0 ≤ below L n := by
  unfold below; omega

theorem below_le (L : Array UInt8) (n : Nat) : below L n ≤ L.size := by
  unfold below
  have := List.countP_le_length (p := fun x => decide (x < n)) (l := lensOf L)
  rw [lensOf_length] at this
  omega

theorem below_mono (L : Array UInt8) {n m : Nat} (h : n ≤ m) : below L n ≤ below L m := by
  unfold below
  have : (lensOf L).countP (fun x => decide (x < n)) ≤ (lensOf L).countP (fun x => decide (x < m)) :=
    List.countP_mono_left fun x _ hx => by simp at hx ⊢; omega
  omega

/-! ### The count array (`huffman.c:185-186`) -/

/-- `base` after `i` passes of `for (i = 0; i < alphaSize; i++) base[length[i]+1]++`. -/
def cntAt (L : Array UInt8) (i : Nat) : Array Int :=
  (List.range' 0 i).foldl (fun b a => b.modify (L[a]!.toNat + 1) fun x => x + 1)
    (Array.replicate maxCodeLen 0)

theorem cntAt_size (L : Array UInt8) (i : Nat) : (cntAt L i).size = 23 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold cntAt at ih ⊢
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_modify,
      ih]

theorem cntAt_succ (L : Array UInt8) (i : Nat) (h : L[i]!.toNat + 1 < 23) :
    ∀ n : Nat, (cntAt L (i + 1))[n]! =
      ((cntAt L i).set! (L[i]!.toNat + 1) ((cntAt L i)[L[i]!.toNat + 1]! + 1))[n]! := by
  intro n
  have e : cntAt L (i + 1) = (cntAt L i).modify (L[i]!.toNat + 1) fun x => x + 1 := by
    unfold cntAt
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp
  rw [e, getElem!_modify, getElem!_set!, cntAt_size]
  by_cases hn : L[i]!.toNat + 1 = n
  · subst hn; simp [h]
  · simp [hn]

theorem cntAt_bound (L : Array UInt8) (i : Nat) : ∀ n : Nat, 0 ≤ (cntAt L i)[n]! ∧ (cntAt L i)[n]! ≤ i := by
  induction i with
  | zero =>
    intro n
    simp only [cntAt, List.range'_zero, List.foldl_nil, getElem!_replicate]
    split <;> simp
  | succ i ih =>
    intro n
    have e : cntAt L (i + 1) = (cntAt L i).modify (L[i]!.toNat + 1) fun x => x + 1 := by
      unfold cntAt
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp
    rw [e, getElem!_modify]
    have := ih n
    split <;> omega

theorem cntAt_full (L : Array UInt8) : cntAt L L.size = countLoop L := rfl

/-! ### The prefix sums (`huffman.c:188`) -/

/-- `base` after `k` passes of `for (i = 1; i < BZ_MAX_CODE_LEN; i++) base[i] += base[i-1]`. -/
def sumAt (c : Array Int) (k : Nat) : Array Int :=
  (List.range' 1 k).foldl (fun b a => b.set! a (b[a]! + b[a - 1]!)) c

theorem sumAt_succ (c : Array Int) (k : Nat) :
    sumAt c (k + 1) = (sumAt c k).set! (k + 1) ((sumAt c k)[k + 1]! + (sumAt c k)[k]!) := by
  unfold sumAt
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Nat.add_comm 1 k, Nat.one_mul, Nat.add_sub_cancel]

theorem sumAt_full (c : Array Int) : sumAt c 22 = sumLoop c := rfl

/-- After `k` passes, entries `0..k` hold the number of shorter lengths and the others the counts. -/
theorem sumAt_get (L : Array UInt8) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21) (k : Nat) (hk : k ≤ 22) :
    (sumAt (countLoop L) k).size = 23 ∧ ∀ n, (sumAt (countLoop L) k)[n]! =
      if n ≤ k then below L n else (countLoop L)[n]! := by
  have hlens := lensOf_le hL
  have hc := countLoop_get L hlens
  have h := sumLoop_inv (countLoop L) (countLoop_size L) (below L)
    (by rw [hc]; simp [below])
    (by
      intro a ha _
      rw [hc, ite_of_false (by omega)]
      have := countP_lt_succ (lensOf L) (a - 1)
      rw [Nat.sub_add_cancel ha] at this
      simp only [below]
      omega)
    k (by simp [maxCodeLen]; omega)
  exact ⟨h.1, h.2⟩

/-- The count of one length, `base[n]` before the prefix sums: between 0 and `alphaSize`. -/
theorem countLoop_bound (L : Array UInt8) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21) (n : Nat) :
    0 ≤ (countLoop L)[n]! ∧ (countLoop L)[n]! ≤ L.size := by
  rw [← cntAt_full]
  exact cntAt_bound L L.size n

/-- The prefix sums: `base[n]` is the number of lengths below `n`. -/
theorem sumLoop_get' (L : Array UInt8) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21) (n : Nat)
    (hn : n < 23) : (sumLoop (countLoop L))[n]! = below L n := by
  rw [← sumAt_full, (sumAt_get L hL 22 (Nat.le_refl 22)).2 n, ite_of_true (by omega)]

theorem sumLoop_size' (L : Array UInt8) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21) :
    (sumLoop (countLoop L)).size = 23 := by
  rw [← sumAt_full]; exact (sumAt_get L hL 22 (Nat.le_refl 22)).1

/-! ### `limit` (`huffman.c:190-197`) -/

/-- `limit` and `vec` after `k` passes of the loop over `i = minLen..maxLen`, on the prefix sums
`B`. -/
def limAt (B : Array Int) (mn k : Nat) : Array Int × Int :=
  (List.range' mn k).foldl
    (fun b a => (b.1.set! a (b.2 + (B[a + 1]! - B[a]!) - 1), (b.2 + (B[a + 1]! - B[a]!)) * 2))
    (Array.replicate maxCodeLen 0, 0)

theorem limAt_succ (B : Array Int) (mn k : Nat) :
    limAt B mn (k + 1) =
      ((limAt B mn k).1.set! (mn + k) ((limAt B mn k).2 + (B[mn + k + 1]! - B[mn + k]!) - 1),
        ((limAt B mn k).2 + (B[mn + k + 1]! - B[mn + k]!)) * 2) := by
  unfold limAt
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Nat.one_mul]

theorem limAt_full (B : Array Int) (mn mx : Nat) :
    limAt B mn (mx + 1 - mn) = limitLoop B mn mx := rfl

theorem limAt_size (B : Array Int) (mn k : Nat) : (limAt B mn k).1.size = 23 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [limAt_succ, Array.size_set!, ih]

/-- `vec` on entering length `mn + k` is at most `2^k` times the number of lengths in
`mn..mn+k-1`, for non-decreasing `B` (prefix sums). -/
theorem limAt_vec (B : Array Int) (mn : Nat) (hB : ∀ n m, n ≤ m → m < 23 → B[n]! ≤ B[m]!) :
    ∀ k, mn + k < 23 → 0 ≤ (limAt B mn k).2 ∧ (limAt B mn k).2 ≤ 2 ^ k * (B[mn + k]! - B[mn]!) := by
  intro k
  induction k with
  | zero => intro _; simp [limAt]
  | succ k ih =>
    intro hk
    obtain ⟨h0, h1⟩ := ih (by omega)
    rw [limAt_succ]
    have hD := hB (mn + k) (mn + k + 1) (by omega) (by omega)
    have hm := hB mn (mn + k) (by omega) (by omega)
    have hp : (1 : Int) ≤ 2 ^ k := by
      have := pow_pos (show (0 : Int) < 2 by norm_num) k
      omega
    dsimp only
    refine ⟨by omega, ?_⟩
    rw [pow_succ, show mn + (k + 1) = mn + k + 1 by omega]
    nlinarith

/-- The entries of `limit`: `vec + count - 1` on lengths `mn..mn+k-1`, 0 elsewhere. -/
theorem limAt_get (B : Array Int) (mn k : Nat) (hk : mn + k < 23) (n : Nat) :
    (limAt B mn k).1[n]! = if mn ≤ n ∧ n < mn + k then
      (limAt B mn (n - mn)).2 + (B[n + 1]! - B[n]!) - 1 else 0 := by
  have h := limitLoop_inv B mn (fun a => B[a + 1]! - B[a]!) (fun j => (limAt B mn j).2)
    (fun j => (limAt B mn j).2 + (B[mn + j + 1]! - B[mn + j]!) - 1) (fun _ _ => rfl) rfl
    (fun j => by rw [limAt_succ]) (fun j => rfl)
    k (by simp [maxCodeLen]; omega)
  have e : (limAt B mn k) = (List.range' mn k).foldl
      (fun b a => (b.1.set! a (b.2 + (B[a + 1]! - B[a]!) - 1), (b.2 + (B[a + 1]! - B[a]!)) * 2))
      (Array.replicate maxCodeLen (0 : Int), (0 : Int)) := rfl
  rw [e, h.2.2 n]
  split
  · rename_i hn
    rw [show mn + (n - mn) = n by omega]
  · rfl

/-! ### The fix-up of `base` (`huffman.c:198-199`) -/

/-- `base` after `k` passes of the loop over `i = minLen+1..maxLen`, with `limit` `Lim`. -/
def fixAt (Lim B : Array Int) (mn k : Nat) : Array Int :=
  (List.range' (mn + 1) k).foldl (fun b a => b.set! a ((Lim[a - 1]! + 1) * 2 - b[a]!)) B

theorem fixAt_succ (Lim B : Array Int) (mn k : Nat) :
    fixAt Lim B mn (k + 1) = (fixAt Lim B mn k).set! (mn + 1 + k)
      ((Lim[mn + k]! + 1) * 2 - (fixAt Lim B mn k)[mn + 1 + k]!) := by
  unfold fixAt
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Nat.one_mul, show mn + 1 + k - 1 = mn + k by omega]

theorem fixAt_full (Lim B : Array Int) (mn mx : Nat) :
    fixAt Lim B mn (mx + 1 - (mn + 1)) = fixLoop Lim B mn mx := rfl

theorem fixAt_size (Lim B : Array Int) (mn k : Nat) : (fixAt Lim B mn k).size = B.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fixAt_succ, Array.size_set!, ih]

/-- An entry not yet fixed up is the prefix sum. -/
theorem fixAt_get_ge (Lim B : Array Int) (mn k : Nat) (n : Nat) (hn : mn + 1 + k ≤ n) :
    (fixAt Lim B mn k)[n]! = B[n]! := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fixAt_succ, getElem!_set!, ite_of_false (by omega), ih (by omega)]

/-- With at most 258 lengths, each at most 21, and `mn + k ≤ 21`: in pass `k` of the `limit`
loop, `vec` and the count it adds (`base[i+1] - base[i]`) are non-negative and twice their sum is
at most `2^22 * 258 < 2^31`. -/
theorem limAt_bound (L : Array UInt8) (hL : ∀ j < L.size, L[j]!.toNat ≤ 21) (ha : L.size ≤ 258)
    (mn k : Nat) (hk : mn + k ≤ 21) :
    0 ≤ (limAt (sumLoop (countLoop L)) mn k).2 ∧
    0 ≤ (sumLoop (countLoop L))[mn + k + 1]! - (sumLoop (countLoop L))[mn + k]! ∧
    ((limAt (sumLoop (countLoop L)) mn k).2 +
      ((sumLoop (countLoop L))[mn + k + 1]! - (sumLoop (countLoop L))[mn + k]!)) * 2 ≤
      2 ^ 22 * 258 := by
  have hB : ∀ n < 23, (sumLoop (countLoop L))[n]! = below L n :=
    fun n hn => sumLoop_get' L hL n hn
  have hmono : ∀ n m, n ≤ m → m < 23 →
      (sumLoop (countLoop L))[n]! ≤ (sumLoop (countLoop L))[m]! := fun n m h hm => by
    rw [hB n (by omega), hB m hm]; exact below_mono L h
  have h1 := limAt_vec (sumLoop (countLoop L)) mn hmono (k + 1) (by omega)
  rw [limAt_succ] at h1
  have h0 := limAt_vec (sumLoop (countLoop L)) mn hmono k (by omega)
  have hd := hmono (mn + k) (mn + k + 1) (by omega) (by omega)
  have hm := hmono mn (mn + k + 1) (by omega) (by omega)
  have hb1 : (sumLoop (countLoop L))[mn + k + 1]! ≤ 258 := by
    rw [hB _ (by omega)]; have := below_le L (mn + k + 1); omega
  have hb0 : 0 ≤ (sumLoop (countLoop L))[mn]! := by
    rw [hB _ (by omega)]; exact below_nonneg L mn
  have hp : (2 : Int) ^ (k + 1) ≤ 2 ^ 22 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp0 : (1 : Int) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
  refine ⟨h0.1, by omega, ?_⟩
  have h2 := h1.2
  rw [show mn + (k + 1) = mn + k + 1 by omega] at h2
  have h3 : (2 : Int) ^ (k + 1) * ((sumLoop (countLoop L))[mn + k + 1]! -
      (sumLoop (countLoop L))[mn]!) ≤ 2 ^ 22 * 258 := by
    nlinarith
  exact h2.trans h3

end Bzip2LeanMLIR.Fn.BZ2_hbCreateDecodeTables
