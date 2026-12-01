import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Bzip2.Proofs.Huffman.Pass
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: the outer loop of `makeCodeLengths`

`BZ2_hbMakeCodeLengths` (`huffman.c:63-148`) builds the Huffman tree of the leaf weights and reads
the code lengths off it (`huffman.c:84-121`); if a length exceeds `maxLen` it scales the leaf
weights down, `c` to `1 + c / 2` (`huffman.c:142-146`), and builds the tree again
(`huffman.c:123`, `huffman.c:82-147`). This module proves what that loop returns from what one
trip delivers. The trip is a hypothesis here (`PassSpec`: what `Pass.pass` does to the weights
and lengths, proved where the tree is built):

* `outer_spec`, `makeCodeLengths_spec`: for an alphabet of 2 to 258 symbols and `maxLen ≥ 15`
  the loop ends, and the lengths it returns are in `1 .. maxLen` and have Kraft sum exactly 1
  (`∑ 2⁻ˡᵉⁿ = 1`: a complete prefix code).

The loop is `Lean.Loop.forIn`, which unfolds one step at a time but says nothing about a loop
that does not end (`Loops`), so the proof shows that it ends. A leaf weight is `c << 8` with the
count `c ≥ 1` (`huffman.c:79-80`, `huffman.c:145`). A trip that goes on has a length above
`maxLen ≥ 15`, so by `PassSpec` some leaf weight is above 512, a count `c ≥ 3`; the scaling
takes it to `1 + c / 2 < c` and takes no count above its value (`1 + c / 2 ≤ c` for `c ≥ 1`),
so the sum of the counts falls on every trip that goes on. When the loop stops, no length
exceeds `maxLen` (the flag of `PassSpec`), and the rest is what `PassSpec` says of the trip.
-/

namespace Bzip2.Proofs.Huffman.Outer

open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Loops

/-- What one trip of the outer loop (`Pass.pass`) delivers for leaf weights that are multiples of
256 and at least 256 (the weights `w << 8` with `w ≥ 1`, `huffman.c:79-80`, `huffman.c:144-145`):
the weights keep their size and their leaves; the lengths have one entry per leaf, each at least
1, with Kraft sum exactly 1 (the tree is full); the flag says that a length exceeds `maxLen`; and
if every leaf weight is at most 512 (`w ≤ 2`) no length exceeds 15. -/
def PassSpec (α maxLen : Nat) : Prop :=
  ∀ (weight len : Array Nat), 2 ≤ α → α ≤ 258 → weight.size = 2 * α + 2 → len.size = α →
    (∀ i, 1 ≤ i → i ≤ α → 256 ≤ weight[i]! ∧ weight[i]! % 256 = 0) →
    (pass weight α maxLen len).1.size = 2 * α + 2 ∧
    (∀ i, 1 ≤ i → i ≤ α → (pass weight α maxLen len).1[i]! = weight[i]!) ∧
    (pass weight α maxLen len).2.1.size = α ∧
    (∀ i, i < α → 1 ≤ (pass weight α maxLen len).2.1[i]!) ∧
    (∑ i ∈ Finset.range α, (1 / 2 : ℚ) ^ (pass weight α maxLen len).2.1[i]! = 1) ∧
    ((pass weight α maxLen len).2.2 = true ↔
      ∃ i, i < α ∧ maxLen < (pass weight α maxLen len).2.1[i]!) ∧
    ((∀ i, 1 ≤ i → i ≤ α → weight[i]! ≤ 512) →
      ∀ i, i < α → (pass weight α maxLen len).2.1[i]! ≤ 15)

/-! ### The loops of `initWeight` and `flatten` as folds -/

/-- The step of `initWeight` for the leaf `i + 1` (`huffman.c:79-80`). -/
def initStep (freq : Array Nat) (weight : Array Nat) (i : Nat) : Array Nat :=
  weight.set! (i + 1) ((if freq[i]! == 0 then 1 else freq[i]!) <<< 8)

/-- The step of `flatten` for the leaf `i` (`huffman.c:143-145`). -/
def flattenStep (weight : Array Nat) (i : Nat) : Array Nat :=
  weight.set! i ((1 + (weight[i]! >>> 8) / 2) <<< 8)

theorem initWeight_eq (freq : Array Nat) :
    initWeight freq = (List.range' 0 freq.size).foldl (initStep freq)
      (Array.replicate (freq.size * 2 + 2) 0) := by
  unfold initWeight
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  rfl

theorem flatten_eq (weight : Array Nat) (α : Nat) :
    flatten weight α = (List.range' 1 α).foldl flattenStep weight := by
  unfold flatten
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- After the first `k` leaves, `flatten` has scaled exactly those and kept the size
(`huffman.c:142-146`). -/
theorem flatten_fold (w : Array Nat) (k : Nat) :
    ((List.range' 1 k).foldl flattenStep w).size = w.size ∧
    ∀ j, ((List.range' 1 k).foldl flattenStep w)[j]! =
      if 1 ≤ j ∧ j ≤ k ∧ j < w.size then (1 + (w[j]! >>> 8) / 2) <<< 8 else w[j]! := by
  induction k with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    have h : ¬ (1 ≤ j ∧ j ≤ 0 ∧ j < w.size) := by omega
    rw [ite_of_false h]
    rfl
  | succ k ih =>
    obtain ⟨hsz, hget⟩ := ih
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul,
      Nat.add_comm 1 k]
    set a := (List.range' 1 k).foldl flattenStep w with ha
    unfold flattenStep
    have hk : a[k + 1]! = w[k + 1]! := by
      rw [hget (k + 1)]
      have h : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k ∧ k + 1 < w.size) := by omega
      rw [ite_of_false h]
    refine ⟨by rw [Array.size_set!, hsz], fun j => ?_⟩
    rw [getElem!_set!, hk, hsz, hget j]
    by_cases hjk : j = k + 1
    · subst hjk
      by_cases hs : k + 1 < w.size
      · have h1 : (k + 1 = k + 1 ∧ k + 1 < w.size) := ⟨rfl, hs⟩
        have h2 : (1 ≤ k + 1 ∧ k + 1 ≤ k + 1 ∧ k + 1 < w.size) := ⟨by omega, le_refl _, hs⟩
        rw [ite_of_true h1, ite_of_true h2]
      · have h1 : ¬ (k + 1 = k + 1 ∧ k + 1 < w.size) := fun h => hs h.2
        have h2 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k + 1 ∧ k + 1 < w.size) := fun h => hs h.2.2
        have h3 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k ∧ k + 1 < w.size) := by omega
        rw [ite_of_false h1, ite_of_false h2, ite_of_false h3]
    · have h1 : ¬ (k + 1 = j ∧ k + 1 < w.size) := fun h => hjk h.1.symm
      rw [ite_of_false h1]
      by_cases hc : 1 ≤ j ∧ j ≤ k ∧ j < w.size
      · have h2 : (1 ≤ j ∧ j ≤ k + 1 ∧ j < w.size) := ⟨hc.1, by omega, hc.2.2⟩
        rw [ite_of_true hc, ite_of_true h2]
      · have h2 : ¬ (1 ≤ j ∧ j ≤ k + 1 ∧ j < w.size) := by omega
        rw [ite_of_false hc, ite_of_false h2]

/-- After the first `k ≤ α` leaves, `initWeight` has a size of `2 α + 2` and those leaves have
weights that are multiples of 256 and at least 256 (`huffman.c:79-80`). -/
theorem initWeight_fold (freq : Array Nat) (k : Nat) (hk : k ≤ freq.size) :
    ((List.range' 0 k).foldl (initStep freq) (Array.replicate (freq.size * 2 + 2) 0)).size =
      2 * freq.size + 2 ∧
    ∀ j, 1 ≤ j → j ≤ k →
      256 ≤ ((List.range' 0 k).foldl (initStep freq) (Array.replicate (freq.size * 2 + 2) 0))[j]! ∧
      ((List.range' 0 k).foldl (initStep freq) (Array.replicate (freq.size * 2 + 2) 0))[j]! % 256
        = 0 := by
  induction k with
  | zero =>
    refine ⟨by simp only [List.range'_zero, List.foldl_nil, Array.size_replicate]; omega,
      fun j h1 h2 => by omega⟩
  | succ k ih =>
    obtain ⟨hsz, hget⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set a := (List.range' 0 k).foldl (initStep freq) (Array.replicate (freq.size * 2 + 2) 0)
      with ha
    unfold initStep
    have e : 0 + 1 * k = k := by omega
    rw [e]
    refine ⟨by rw [Array.size_set!, hsz], fun j h1 h2 => ?_⟩
    rw [getElem!_set!, hsz]
    by_cases hjk : k + 1 = j
    · subst hjk
      have h : (k + 1 = k + 1 ∧ k + 1 < 2 * freq.size + 2) := ⟨rfl, by omega⟩
      rw [ite_of_true h, Nat.shiftLeft_eq]
      by_cases hz : (freq[k]! == 0) = true
      · rw [ite_of_true hz]
        omega
      · rw [ite_of_false hz]
        have : 0 < freq[k]! := by
          simp only [beq_iff_eq] at hz
          omega
        omega
    · have h : ¬ (k + 1 = j ∧ k + 1 < 2 * freq.size + 2) := fun h => hjk h.1
      rw [ite_of_false h]
      exact hget j h1 (by omega)

/-- The leaf conditions of the loop state: the weights are multiples of 256, at least 256. -/
def LeafWeights (α : Nat) (weight : Array Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ α → 256 ≤ weight[i]! ∧ weight[i]! % 256 = 0

/-- The state of the outer loop between trips: the weights and the lengths of the previous trip
(`huffman.c:82-147`). -/
def Inv (α : Nat) (b : Array Nat × Array Nat) : Prop :=
  b.1.size = 2 * α + 2 ∧ b.2.size = α ∧ LeafWeights α b.1

/-- What the loop returns: lengths of `α` leaves in `1 .. maxLen` with Kraft sum 1. -/
def Concl (α maxLen : Nat) (len : Array Nat) : Prop :=
  len.size = α ∧ (∀ i, i < α → 1 ≤ len[i]! ∧ len[i]! ≤ maxLen) ∧
    ∑ i ∈ Finset.range α, (1 / 2 : ℚ) ^ len[i]! = 1

/-- The measure that falls on every trip that goes on: the sum of the leaf weights
(`weight >>> 8`, the counts). -/
def mu (α : Nat) (b : Array Nat × Array Nat) : Nat :=
  ∑ i ∈ Finset.range α, (b.1[i + 1]! >>> 8)

/-- The body of the outer loop: one trip, then stop if no length exceeds `maxLen`, else scale the
leaf weights (`huffman.c:123`, `huffman.c:142-146`). -/
def body (α maxLen : Nat) (_ : Unit) (s : Array Nat × Array Nat) :
    ForInStep (Array Nat × Array Nat) :=
  let p := pass s.1 α maxLen s.2
  if (!p.2.2) = true then ForInStep.done (p.1, p.2.1)
  else ForInStep.yield (flatten p.1 α, p.2.1)

/-- `outer` is the loop with `body`, from the initial weights and lengths. -/
theorem outer_eq (freq : Array Nat) (maxLen : Nat) :
    outer freq maxLen =
      (forIn (m := Id) Lean.Loop.mk ((initWeight freq, Array.replicate freq.size 0) :
        Array Nat × Array Nat) (body freq.size maxLen)).2 := by
  unfold outer body
  rfl

/-- The loop starts in a state that satisfies the invariant. -/
theorem inv_init (freq : Array Nat) :
    Inv freq.size (initWeight freq, Array.replicate freq.size 0) := by
  obtain ⟨hsz, hleaf⟩ := initWeight_fold freq freq.size (Nat.le_refl _)
  rw [← initWeight_eq] at hsz hleaf
  exact ⟨hsz, Array.size_replicate .., fun i h1 h2 => hleaf i h1 h2⟩

/-- A trip that stops returns what is wanted. -/
theorem body_done {α maxLen : Nat} (h2 : 2 ≤ α) (h258 : α ≤ 258) (hpass : PassSpec α maxLen)
    {b v : Array Nat × Array Nat} (hb : Inv α b) (hf : body α maxLen () b = ForInStep.done v) :
    Concl α maxLen v.2 := by
  obtain ⟨hw, hl, hleaf⟩ := hb
  obtain ⟨_, _, hsz, hone, hkraft, hiff, _⟩ := hpass b.1 b.2 h2 h258 hw hl hleaf
  unfold body at hf
  by_cases hc : (pass b.1 α maxLen b.2).2.2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf
    cases hf
  · have hc' : (pass b.1 α maxLen b.2).2.2 = false := by simpa using hc
    simp only [hc', Bool.not_false, ↓reduceIte, ForInStep.done.injEq] at hf
    subst hf
    show Concl α maxLen (pass b.1 α maxLen b.2).2.1
    refine ⟨hsz, fun i hi => ⟨hone i hi, ?_⟩, hkraft⟩
    by_contra hgt
    exact hc (hiff.mpr ⟨i, hi, by omega⟩)

/-- A trip that goes on keeps the invariant and lowers the measure. -/
theorem body_yield {α maxLen : Nat} (h2 : 2 ≤ α) (h258 : α ≤ 258) (hmax : 15 ≤ maxLen)
    (hpass : PassSpec α maxLen) {b v : Array Nat × Array Nat} (hb : Inv α b)
    (hf : body α maxLen () b = ForInStep.yield v) : Inv α v ∧ mu α v < mu α b := by
  obtain ⟨hw, hl, hleaf⟩ := hb
  obtain ⟨hpw, hpleaf, hsz, _, _, hiff, hsmall⟩ := hpass b.1 b.2 h2 h258 hw hl hleaf
  unfold body at hf
  by_cases hc : (pass b.1 α maxLen b.2).2.2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ForInStep.yield.injEq] at hf
    subst hf
    obtain ⟨hfsz, hget⟩ := flatten_fold (pass b.1 α maxLen b.2).1 α
    rw [← flatten_eq] at hfsz hget
    -- the leaves after scaling
    have hterm : ∀ i, 1 ≤ i → i ≤ α →
        (flatten (pass b.1 α maxLen b.2).1 α)[i]! = (1 + (b.1[i]! >>> 8) / 2) <<< 8 := by
      intro i h1 h3
      have hcond : 1 ≤ i ∧ i ≤ α ∧ i < (pass b.1 α maxLen b.2).1.size := ⟨h1, h3, by omega⟩
      rw [hget i, ite_of_true hcond, hpleaf i h1 h3]
    refine ⟨⟨by rw [hfsz]; exact hpw, hsz, fun i h1 h3 => ?_⟩, ?_⟩
    · rw [hterm i h1 h3]
      omega
    · -- some leaf weight is above 512: the scaling lowers it, and no leaf is raised
      have hex : ∃ j, 1 ≤ j ∧ j ≤ α ∧ 512 < b.1[j]! := by
        by_contra hno
        obtain ⟨i, hi, hgt⟩ := hiff.mp hc
        have hall : ∀ j, 1 ≤ j → j ≤ α → b.1[j]! ≤ 512 := by
          intro j hj1 hj2
          by_contra hj
          exact hno ⟨j, hj1, hj2, by omega⟩
        have := hsmall hall i hi
        omega
      obtain ⟨j, hj1, hj2, hj3⟩ := hex
      show ∑ i ∈ Finset.range α, ((flatten (pass b.1 α maxLen b.2).1 α)[i + 1]! >>> 8) <
        ∑ i ∈ Finset.range α, (b.1[i + 1]! >>> 8)
      apply Finset.sum_lt_sum
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        have hl1 := (hleaf (i + 1) (by omega) (by omega)).1
        rw [hterm (i + 1) (by omega) (by omega)]
        omega
      · refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hl1 := (hleaf j hj1 hj2).1
        have hl2 := (hleaf j hj1 hj2).2
        have e : j - 1 + 1 = j := by omega
        rw [e, hterm j hj1 hj2]
        omega
  · have hc' : (pass b.1 α maxLen b.2).2.2 = false := by simpa using hc
    simp only [hc', Bool.not_false, ↓reduceIte] at hf
    cases hf

/-- The outer loop ends, and what it returns: lengths in `1 .. maxLen` with Kraft sum 1. -/
theorem outer_spec (freq : Array Nat) (maxLen : Nat) (h2 : 2 ≤ freq.size) (h258 : freq.size ≤ 258)
    (hmax : 15 ≤ maxLen) (hpass : PassSpec freq.size maxLen) :
    (outer freq maxLen).size = freq.size ∧
    (∀ i, i < freq.size → 1 ≤ (outer freq maxLen)[i]! ∧ (outer freq maxLen)[i]! ≤ maxLen) ∧
    ∑ i ∈ Finset.range freq.size, (1 / 2 : ℚ) ^ (outer freq maxLen)[i]! = 1 := by
  rw [outer_eq]
  have key := forIn_loop_rel (Inv freq.size) (fun _ r => Concl freq.size maxLen r.2)
    (mu freq.size) (body freq.size maxLen)
    (fun b v hb hf => body_done h2 h258 hpass hb hf)
    (fun b v hb hf => by
      obtain ⟨hinv, hlt⟩ := body_yield h2 h258 hmax hpass hb hf
      exact ⟨hinv, hlt, fun r hr => hr⟩)
    (initWeight freq, Array.replicate freq.size 0) (inv_init freq)
  exact key

/-- `BZ2_hbMakeCodeLengths` returns lengths in `1 .. maxLen` with Kraft sum exactly 1, for an
alphabet of 2 to 258 symbols and `maxLen ≥ 15`, given what one trip delivers. -/
theorem makeCodeLengths_spec (freq : Array Nat) (maxLen : Nat) (h2 : 2 ≤ freq.size)
    (h258 : freq.size ≤ 258) (hmax : 15 ≤ maxLen) (hpass : PassSpec freq.size maxLen) :
    (makeCodeLengths freq maxLen).size = freq.size ∧
    (∀ i, i < freq.size →
      1 ≤ (makeCodeLengths freq maxLen)[i]! ∧ (makeCodeLengths freq maxLen)[i]! ≤ maxLen) ∧
    ∑ i ∈ Finset.range freq.size, (1 / 2 : ℚ) ^ (makeCodeLengths freq maxLen)[i]! = 1 := by
  rw [makeCodeLengths_eq]
  exact outer_spec freq maxLen h2 h258 hmax hpass

end Bzip2.Proofs.Huffman.Outer
