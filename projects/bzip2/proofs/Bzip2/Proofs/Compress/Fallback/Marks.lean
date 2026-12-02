import Bzip2.Proofs.Compress.Fallback.Eclass
import Bzip2.Proofs.Compress.Fallback.Quick

/-!
# The fallback sort's groups: finding them and marking where they split

Once the classes are filled in, a round of `fallbackSort` (`blocksort.c:273-306`) goes through the
groups of the rotation map, the runs of places that `heads` leaves unmarked after a head. It skips
a group of one place, and for a longer one counts its places in `nNotDone`
(`blocksort.c:296`), sorts it by the class (`blocksort.c:297`) and marks the places where the class
changes, so that they are heads of the next round (`blocksort.c:300-304`). C finds the next
group with word-wise scans of the head bits (`blocksort.c:278-292`); the oracle
(`FallbackSort.sort`) steps from the group's first place to the first later head.

This module has the loops of that scan and their specifications; the loop that goes through the
groups is in `Bzip2.Proofs.Compress.Fallback.Groups`.

* `groupEnd n heads lo` is the place after the group that starts at `lo` (`groupEnd_spec`): the
  first head after `lo`, or `n`.
* `markGroup` is the loop of `blocksort.c:300-304` over the places `lo .. hi - 1` of a sorted
  group (`markGroup_spec`): the first place of the group is marked, and every other place whose
  class differs from the one before. Places outside the group keep their marks.
* `toList_perm_range` and `isPerm_of_perm` pass between the two ways of saying that the
  rotation map lists every start index once: `IsPerm` and a permutation of `List.range n`.
-/

namespace Bzip2.Proofs.Compress.Fallback.Marks

open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Bwt.CountingSort

/-! ### The end of a group -/

/-- The place after the group that starts at `lo`: the first place after `lo` that is a head, or
`n` (`blocksort.c:286-291`). -/
def groupEnd (n : Nat) (heads : Array Bool) (lo : Nat) : Nat :=
  Id.run (forIn (m := Id) Lean.Loop.mk (lo + 1) fun _ hi =>
    if (decide (hi < n) && !heads[hi]!) = true then pure (ForInStep.yield (hi + 1))
    else pure (ForInStep.done hi))

/-- The group that starts at `lo`, a place of the block, ends after `lo`, at the block's end or
before a head, and has no head after its first place. -/
theorem groupEnd_spec (n : Nat) (heads : Array Bool) (lo : Nat) (hlo : lo < n) :
    lo < groupEnd n heads lo ∧ groupEnd n heads lo ≤ n ∧
      (∀ x, lo < x → x < groupEnd n heads lo → heads[x]! = false) ∧
      (groupEnd n heads lo < n → heads[groupEnd n heads lo]! = true) := by
  unfold groupEnd
  simp only [Id.run]
  exact while_step (fun hi => decide (hi < n) && !heads[hi]!) (fun hi => hi + 1)
    (fun hi => lo < hi ∧ hi ≤ n ∧ ∀ x, lo < x → x < hi → heads[x]! = false) (fun hi => n - hi)
    (fun hi => lo < hi ∧ hi ≤ n ∧ (∀ x, lo < x → x < hi → heads[x]! = false) ∧
      (hi < n → heads[hi]! = true))
    (fun hi ⟨h1, h2, h3⟩ hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      refine ⟨⟨by omega, by omega, fun x hx1 hx2 => ?_⟩, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx2 with h | h
      · exact h3 x hx1 h
      · rw [h]
        exact hc.2)
    (fun hi ⟨h1, h2, h3⟩ hc => ⟨h1, h2, h3, fun hlt => by simpa [hlt] using hc⟩)
    (lo + 1) ⟨by omega, by omega, fun x hx1 hx2 => absurd hx2 (by omega)⟩

/-! ### Marking the places where the class changes -/

/-- One iteration of the loop that marks the heads of the next round inside a group
(`blocksort.c:301-304`): the place `i` is marked when its class `E[p[i]]` differs from the class
before it, which the state keeps (`none` before the first place of the group). -/
def markStep (E p : Array Nat) (i : Nat) (s : Array Bool × Option Nat) :
    Id (ForInStep (Array Bool × Option Nat)) :=
  let ec := E[p[i]!]!
  let jp := fun (_ : Unit) (newHeads : Array Bool) =>
    pure (ForInStep.yield (newHeads, some ec))
  if (s.2 != some ec) = true then jp () (s.1.set! i true) else jp () s.1

/-- The heads after the marking of the places `lo .. hi - 1` (`blocksort.c:300-304`). -/
def markGroup (E p : Array Nat) (lo hi : Nat) (newHeads : Array Bool) : Array Bool :=
  (Id.run (forIn (m := Id) [lo:hi] (newHeads, none) (markStep E p))).1

theorem markStep_eq (E p : Array Nat) (i : Nat) (s : Array Bool × Option Nat) :
    markStep E p i s = pure (ForInStep.yield (if (s.2 != some E[p[i]!]!) = true then
      s.1.set! i true else s.1, some E[p[i]!]!)) := by
  unfold markStep
  by_cases hc : (s.2 != some E[p[i]!]!) = true <;> simp [hc]

/-- The loop marks the first place of the group `lo .. hi - 1` and the places whose class differs
from the one of the place before, and no other place. -/
theorem markGroup_spec (E p : Array Nat) (nh : Array Bool) (lo hi : Nat) (hlh : lo ≤ hi)
    (hhi : hi ≤ nh.size) :
    (markGroup E p lo hi nh).size = nh.size ∧ ∀ x, (markGroup E p lo hi nh)[x]! =
      if lo ≤ x ∧ x < hi ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!) then true else nh[x]! := by
  unfold markGroup
  simp only [Id.run]
  have key := forIn_range_from_inv (markStep E p)
    (fun i0 s => s.1.size = nh.size ∧
      s.2 = (if i0 = lo then none else some E[p[i0 - 1]!]!) ∧
      ∀ x, s.1[x]! = if lo ≤ x ∧ x < i0 ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!) then true
        else nh[x]!) lo hi hlh ?_ (nh, none) ?_
  · exact ⟨key.1, key.2.2⟩
  · intro i0 s hlo hhi' ⟨h1, h2, h3⟩
    have hmark : (s.2 != some E[p[i0]!]!) = true ↔ (i0 = lo ∨ E[p[i0 - 1]!]! ≠ E[p[i0]!]!) := by
      by_cases hi0 : i0 = lo
      · rw [h2, Bzip2.Proofs.Huffman.Loops.ite_of_true hi0]
        simp [hi0]
      · rw [h2, Bzip2.Proofs.Huffman.Loops.ite_of_false hi0]
        simp [hi0]
    refine ⟨(if (s.2 != some E[p[i0]!]!) = true then s.1.set! i0 true else s.1,
      some E[p[i0]!]!), by rw [markStep_eq]; rfl, ?_, ?_, ?_⟩
    · split_ifs <;> simpa using h1
    · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (show ¬ (i0 + 1 = lo) by omega)]
      simp
    · intro x
      by_cases hmk : (s.2 != some E[p[i0]!]!) = true
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hmk,
          Bzip2.Proofs.Huffman.Loops.getElem!_set!]
        by_cases hx : i0 = x
        · subst hx
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨rfl, by omega⟩,
            Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨hlo, by omega, hmark.1 hmk⟩]
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => hx hc.1), h3 x]
          have : (lo ≤ x ∧ x < i0 + 1 ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!)) ↔
              (lo ≤ x ∧ x < i0 ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!)) := by omega
          simp only [this]
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hmk, h3 x]
        have hnm : ¬ (i0 = lo ∨ E[p[i0 - 1]!]! ≠ E[p[i0]!]!) := fun hc => hmk (hmark.2 hc)
        by_cases hx : i0 = x
        · subst hx
          rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
            Bzip2.Proofs.Huffman.Loops.ite_of_false (fun hc => hnm hc.2.2)]
        · have : (lo ≤ x ∧ x < i0 + 1 ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!)) ↔
              (lo ≤ x ∧ x < i0 ∧ (x = lo ∨ E[p[x - 1]!]! ≠ E[p[x]!]!)) := by omega
          simp only [this]
  · refine ⟨rfl, by simp, fun x => ?_⟩
    rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]

/-! ### Permutations of the rotation map -/

/-- An array of size `n` that holds every start index once lists the numbers below `n`, in some
order. -/
theorem toList_perm_range {p : Array Nat} {n : Nat} (hsz : p.size = n)
    (h : IsPerm n (fun r => p[r]!)) : p.toList.Perm (List.range n) := by
  have hmap : (List.range n).map (fun r => p[r]!) = p.toList := by
    apply List.ext_getElem (by simp [hsz])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    exact getElem!_pos p i (by omega)
  rw [← hmap]
  exact h.map_perm

/-- An array of size `n` that lists the numbers below `n`, in some order, holds every start
index once. -/
theorem isPerm_of_toList_perm {p : Array Nat} {n : Nat} (hsz : p.size = n)
    (h : p.toList.Perm (List.range n)) : IsPerm n (fun r => p[r]!) := by
  have hnd : p.toList.Nodup := h.nodup_iff.2 List.nodup_range
  refine ⟨fun r hr => ?_, fun r s hr hs hrs => ?_⟩
  · have hmem : p[r]! ∈ p.toList := by
      rw [getElem!_pos p r (by omega)]
      exact Array.mem_toList_iff.2 (Array.getElem_mem _)
    exact List.mem_range.1 (h.subset hmem)
  · simp only [getElem!_pos p r (by omega), getElem!_pos p s (by omega)] at hrs
    have := (List.Nodup.getElem_inj_iff (l := p.toList) hnd (i := r) (j := s)
      (hi := by simp; omega) (hj := by simp; omega)).1 (by simpa using hrs)
    exact this

/-- A rearrangement of a rotation map that lists every start index once does so too. -/
theorem isPerm_of_perm {p q : Array Nat} {n : Nat} (hp : IsPerm n (fun r => p[r]!))
    (hsz : p.size = n) (hq : q.Perm p) : IsPerm n (fun r => q[r]!) :=
  isPerm_of_toList_perm (hq.size_eq.trans hsz) (hq.toList.trans (toList_perm_range hsz hp))

end Bzip2.Proofs.Compress.Fallback.Marks
