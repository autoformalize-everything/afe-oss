import fn.BZ2_decompress.SymbolsState

/-!
# What `moveToFront` does to the list

The entry `k` goes to the front, the entries before it move up by one, the others stay.
-/

set_option maxRecDepth 100000

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Oracle.Stream.Decompress.Parser

namespace Sym

theorem size_set (m : ByteArray) (i : Nat) (v : UInt8) : (m.set! i v).size = m.size := by
  cases m with | mk d => exact Array.size_setIfInBounds ..

theorem get_set (m : ByteArray) (i j : Nat) (v : UInt8) (hj : j < m.size) :
    (m.set! i v).get! j = if i = j then v else m.get! j := by
  cases m with
  | mk d =>
    have hj' : j < d.size := hj
    show (d.set! i v)[j]! = if i = j then v else d[j]!
    rw [Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simpa using hj'), getElem!_pos d j hj',
      Array.getElem_setIfInBounds]

theorem shiftUp_size (k : Nat) : ∀ m : ByteArray, (shiftUp m k).size = m.size := by
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    rw [shiftUp, ih, size_set]

theorem shiftUp_get (k : Nat) : ∀ (m : ByteArray) (j : Nat), k < m.size → j < m.size →
    (shiftUp m k).get! j = if 1 ≤ j ∧ j ≤ k then m.get! (j - 1) else m.get! j := by
  induction k with
  | zero =>
    intro m j _ _
    rw [if_neg (by omega)]
    rfl
  | succ k ih =>
    intro m j hk hj
    rw [shiftUp, ih _ j (by rw [size_set]; omega) (by rw [size_set]; omega)]
    by_cases c : 1 ≤ j ∧ j ≤ k
    · rw [if_pos c, if_pos (by omega), get_set _ _ _ _ (by omega), if_neg (by omega)]
    · rw [if_neg c, get_set _ _ _ _ hj]
      by_cases e : k + 1 = j
      · rw [if_pos e, if_pos (by omega), show j - 1 = k by omega]
      · rw [if_neg e, if_neg (by omega)]

/-- The entry `j` of the list after entry `k` is moved to the front. -/
def mtfAt (m : ByteArray) (k j : Nat) : UInt8 :=
  if j = 0 then m.get! k else if j ≤ k then m.get! (j - 1) else m.get! j

theorem moveToFront_fst (m : ByteArray) (k : Nat) : (moveToFront m k).1 = m.get! k := rfl

theorem moveToFront_size (m : ByteArray) (k : Nat) : (moveToFront m k).2.size = m.size := by
  show ((shiftUp m k).set! 0 (m.get! k)).size = m.size
  rw [size_set, shiftUp_size]

theorem moveToFront_get (m : ByteArray) (k j : Nat) (hk : k < m.size) (hj : j < m.size) :
    (moveToFront m k).2.get! j = mtfAt m k j := by
  show ((shiftUp m k).set! 0 (m.get! k)).get! j = _
  rw [get_set _ _ _ _ (by rw [shiftUp_size]; exact hj), shiftUp_get k m j hk hj]
  unfold mtfAt
  by_cases h0 : j = 0
  · rw [if_pos h0, if_pos h0.symm]
  · rw [if_neg h0, if_neg (show ¬ 0 = j by omega)]
    by_cases h : j ≤ k
    · rw [if_pos ⟨by omega, h⟩, if_pos h]
    · rw [if_neg (by omega), if_neg h]

/-- Where the entry `j` of the new list was. -/
def mtfFrom (k j : Nat) : Nat := if j = 0 then k else if j ≤ k then j - 1 else j

theorem mtfAt_eq (m : ByteArray) (k j : Nat) : mtfAt m k j = m.get! (mtfFrom k j) := by
  unfold mtfAt mtfFrom
  split
  · rfl
  · split <;> rfl

/-- `mtfFrom k` permutes the indices below `n`. -/
theorem mtfFrom_lt {k j n : Nat} (hk : k < n) (hj : j < n) : mtfFrom k j < n := by
  unfold mtfFrom
  split
  · exact hk
  · split <;> omega

theorem mtfFrom_surj {k i n : Nat} (hk : k < n) (hi : i < n) : ∃ j < n, mtfFrom k j = i := by
  unfold mtfFrom
  by_cases e : i = k
  · exact ⟨0, by omega, by rw [if_pos rfl]; exact e.symm⟩
  by_cases l : i < k
  · refine ⟨i + 1, by omega, ?_⟩
    rw [if_neg (by omega), if_pos (by omega)]
    omega
  · refine ⟨i, hi, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]

/-- Every byte value is still in the list. -/
theorem mtf_onto' {m : ByteArray} {k : Nat} (hs : m.size = 256) (hk : k < 256)
    (h : ∀ v < 256, ∃ j < 256, (m.get! j).toNat = v) :
    ∀ v < 256, ∃ j < 256, ((moveToFront m k).2.get! j).toNat = v := by
  intro v hv
  obtain ⟨i, hi, e⟩ := h v hv
  obtain ⟨j, hj, f⟩ := mtfFrom_surj hk hi
  refine ⟨j, hj, ?_⟩
  rw [moveToFront_get m k j (by omega) (by omega), mtfAt_eq, f]
  exact e

/-- The first `n` entries are still the bytes below `n`. -/
theorem mtf_used' {m : ByteArray} {k n : Nat} (hs : m.size = 256) (hk : k < n) (hn : n ≤ 256)
    (h : ∀ j < n, (m.get! j).toNat < n) :
    ∀ j < n, ((moveToFront m k).2.get! j).toNat < n := by
  intro j hj
  rw [moveToFront_get m k j (by omega) (by omega), mtfAt_eq]
  exact h _ (mtfFrom_lt hk hj)

end Sym

end Bzip2.Bridge.Fn.BZ2_decompress
