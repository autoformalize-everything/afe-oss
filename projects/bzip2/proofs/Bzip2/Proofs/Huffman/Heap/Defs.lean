import Mathlib.Data.List.Basic
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: the binary heap of `BZ2_hbMakeCodeLengths`, definitions

The compressor keeps the roots of the partial Huffman forest in a binary min-heap
(`huffman.c:33-59`, `UPHEAP` and `DOWNHEAP`): `heap[1 .. nHeap]` holds node numbers, ordered by
the key `weight[heap[i]]`, with the parent of position `i` at `i / 2`. This module states what
the proofs of `upHeap` and `downHeap` (`Heap.Up`, `Heap.Down`) and of the merge loop speak
about:

* `key heap weight i` is the key at position `i`;
* `HeapOrd heap weight n`: positions `1 .. n` are in heap order (every position `i ≥ 2` has a key
  at least that of its parent `i / 2`), so that position 1 has the least key
  (`HeapOrd.key_one_le`);
* `cnt heap n x`: how many of the positions `1 .. n` hold the node `x`. Equal counts for every `x`
  say that the positions `1 .. n` hold the same nodes with the same multiplicities
  (`cnt_set!` is how one write changes them).
-/

namespace Bzip2.Proofs.Huffman.Heap.Defs

open Bzip2.Proofs.Huffman.Loops

/-- The key of heap position `i`: the weight of the node stored there. -/
def key (heap weight : Array Nat) (i : Nat) : Nat := weight[heap[i]!]!

/-- Positions `1 .. n` of `heap` are in heap order for the keys given by `weight`: every position
`i` with `2 ≤ i ≤ n` has a key at least that of its parent `i / 2`. -/
def HeapOrd (heap weight : Array Nat) (n : Nat) : Prop :=
  ∀ i, 2 ≤ i → i ≤ n → key heap weight (i / 2) ≤ key heap weight i

/-- The number of the positions `1 .. n` of `heap` that hold the node `x`. -/
def cnt (heap : Array Nat) (n x : Nat) : Nat :=
  ((List.range' 1 n).filter (fun i => heap[i]! == x)).length

theorem cnt_zero (heap : Array Nat) (x : Nat) : cnt heap 0 x = 0 := by
  simp [cnt]

theorem cnt_succ (heap : Array Nat) (n x : Nat) :
    cnt heap (n + 1) x = cnt heap n x + (if heap[n + 1]! = x then 1 else 0) := by
  unfold cnt
  rw [List.range'_concat, List.filter_append, List.length_append]
  have e : 1 + 1 * n = n + 1 := by omega
  rw [e]
  by_cases h : heap[n + 1]! = x
  · simp [h]
  · simp [h]

/-- Counts depend only on what the positions `1 .. n` hold. -/
theorem cnt_congr {a b : Array Nat} {n : Nat} (h : ∀ i, 1 ≤ i → i ≤ n → a[i]! = b[i]!)
    (x : Nat) : cnt a n x = cnt b n x := by
  induction n with
  | zero => rw [cnt_zero, cnt_zero]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, ih (fun i h1 h2 => h i h1 (by omega)),
      h (n + 1) (by omega) (Nat.le_refl _)]

/-- A write inside the array changes the counts of the old and the new node by one each. -/
theorem cnt_set! (a : Array Nat) (n i v x : Nat) (hi : i < a.size) :
    cnt (a.set! i v) n x + (if 1 ≤ i ∧ i ≤ n ∧ a[i]! = x then 1 else 0) =
      cnt a n x + (if 1 ≤ i ∧ i ≤ n ∧ v = x then 1 else 0) := by
  induction n with
  | zero =>
    rw [cnt_zero, cnt_zero]
    have h1 : ¬ (1 ≤ i ∧ i ≤ 0 ∧ a[i]! = x) := by omega
    have h2 : ¬ (1 ≤ i ∧ i ≤ 0 ∧ v = x) := by omega
    rw [ite_of_false h1, ite_of_false h2]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, getElem!_set!]
    by_cases hin : i = n + 1
    · subst hin
      have hc : (n + 1 = n + 1 ∧ n + 1 < a.size) := ⟨rfl, hi⟩
      rw [ite_of_true hc]
      have h1 : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n ∧ a[n + 1]! = x) := by omega
      have h2 : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n ∧ v = x) := by omega
      rw [ite_of_false h1, ite_of_false h2] at ih
      have e1 : (1 ≤ n + 1 ∧ n + 1 ≤ n + 1 ∧ a[n + 1]! = x) ↔ a[n + 1]! = x := by omega
      have e2 : (1 ≤ n + 1 ∧ n + 1 ≤ n + 1 ∧ v = x) ↔ v = x := by omega
      simp only [e1, e2]
      omega
    · have hne : ¬ (i = n + 1 ∧ i < a.size) := fun h => hin h.1
      rw [ite_of_false hne]
      by_cases hle : i ≤ n
      · have e1 : (1 ≤ i ∧ i ≤ n + 1 ∧ a[i]! = x) ↔ (1 ≤ i ∧ i ≤ n ∧ a[i]! = x) := by omega
        have e2 : (1 ≤ i ∧ i ≤ n + 1 ∧ v = x) ↔ (1 ≤ i ∧ i ≤ n ∧ v = x) := by omega
        simp only [e1, e2]
        omega
      · have h1 : ¬ (1 ≤ i ∧ i ≤ n + 1 ∧ a[i]! = x) := by omega
        have h2 : ¬ (1 ≤ i ∧ i ≤ n + 1 ∧ v = x) := by omega
        have h3 : ¬ (1 ≤ i ∧ i ≤ n ∧ a[i]! = x) := by omega
        have h4 : ¬ (1 ≤ i ∧ i ≤ n ∧ v = x) := by omega
        rw [ite_of_false h1, ite_of_false h2]
        rw [ite_of_false h3, ite_of_false h4] at ih
        omega

/-- A node is held at some position of `1 .. n` iff its count there is positive. -/
theorem cnt_pos_iff (a : Array Nat) (n x : Nat) :
    0 < cnt a n x ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a[i]! = x := by
  induction n with
  | zero =>
    rw [cnt_zero]
    constructor
    · intro h; omega
    · rintro ⟨i, h1, h2, _⟩; omega
  | succ n ih =>
    rw [cnt_succ]
    constructor
    · intro h
      by_cases hx : a[n + 1]! = x
      · exact ⟨n + 1, by omega, Nat.le_refl _, hx⟩
      · rw [ite_of_false hx] at h
        obtain ⟨i, h1, h2, h3⟩ := ih.mp (by omega)
        exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      by_cases hi : i = n + 1
      · subst hi
        rw [ite_of_true h3]
        omega
      · have := ih.mpr ⟨i, h1, by omega, h3⟩
        omega

/-- The root of a heap has the least key. -/
theorem HeapOrd.key_one_le {heap weight : Array Nat} {n : Nat} (h : HeapOrd heap weight n) :
    ∀ i, 1 ≤ i → i ≤ n → key heap weight 1 ≤ key heap weight i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro h1 h2
    by_cases hi : i = 1
    · subst hi
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (i / 2) (by omega) (by omega) (by omega)) (h i (by omega) h2)

/-- A shorter prefix of a heap is a heap. -/
theorem HeapOrd.mono {heap weight : Array Nat} {n m : Nat} (h : HeapOrd heap weight n)
    (hm : m ≤ n) : HeapOrd heap weight m :=
  fun i h1 h2 => h i h1 (Nat.le_trans h2 hm)

end Bzip2.Proofs.Huffman.Heap.Defs
