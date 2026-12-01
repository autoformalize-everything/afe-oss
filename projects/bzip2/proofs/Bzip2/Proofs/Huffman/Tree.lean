import Mathlib.Algebra.BigOperators.Intervals
import Bzip2.Proofs.Huffman.Outer
import Bzip2.Proofs.Huffman.Merge
import Bzip2.Proofs.Huffman.Walk
import Bzip2.Proofs.Huffman.Kraft

/-!
# Huffman proofs: what one trip of `makeCodeLengths` delivers

`pass_spec` is `Outer.PassSpec` for every `α` and `maxLen`: from the leaf weights `weight[1 .. α]`
(`2 ≤ α ≤ 258`, each a multiple of 256 and at least 256: a count in the upper 24 bits) one trip of
the outer loop (`Pass.pass`: the heap, the merge loop, the lengths loop: `huffman.c:84-123`)
leaves the leaf weights alone and returns `α` code lengths that are all at least 1, whose Kraft
sum is exactly 1, and which exceed `maxLen` iff the flag is set; and when every leaf count is 1
or 2 (where the scaling loop of `huffman.c:142-146` ends) every length is at most 15.

* `Merge.heapBuild_spec`, `Merge.MInv_init`, `Merge.mergeLoop_inv`: the tree the heap builds;
* `Walk.lengthsLoop_spec`: the lengths loop writes the number of steps from the leaf to the
  root, `Walk.depth`;
* `Kraft.kraft_leaves`: the Kraft sum of the depths of the leaves of a tree whose inner nodes
  have two children is 1;
* `Merge.reaches_le_height`: with `SmallInv` a leaf is no deeper than the height of the root,
  which is at most 15 (`Weights.height_le_15`).
-/

namespace Bzip2.Proofs.Huffman.Tree

open Bzip2.Proofs.Huffman.Loops Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Chain
  Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Walk Bzip2.Proofs.Huffman.Kraft
  Bzip2.Proofs.Huffman.Outer Bzip2.Proofs.Huffman.Weights

/-- The sum over the leaves `1 .. α`, shifted by one. -/
theorem sum_range_add_one (f : Nat → ℚ) (α : Nat) :
    ∑ i ∈ Finset.range α, f (i + 1) = ∑ x ∈ Finset.Icc 1 α, f x := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

/-- The walk from a node ends at a root of the forest. -/
theorem reaches_isRoot (N : Nat) (parent : Array Nat)
    (hv : ∀ x : Nat, parent[x]! ≠ 0 → 1 ≤ x ∧ x < parent[x]! ∧ parent[x]! ≤ N) {x r d : Nat}
    (hr : Reaches parent x r d) (h1 : 1 ≤ x) (h2 : x ≤ N) : IsRoot N parent r := by
  induction hr with
  | root h0 => exact ⟨h1, h2, h0⟩
  | step hne _ ih =>
    obtain ⟨a1, a2, a3⟩ := hv _ hne
    exact ih (by omega) a3

theorem pass_spec (α maxLen : Nat) : PassSpec α maxLen := by
  intro weight len h2 h258 hw hlen hleaf
  have hw0size : (weight.set! 0 0).size = 2 * α + 2 := by
    rw [Array.size_set!]
    exact hw
  have hw00 : (weight.set! 0 0)[0]! = 0 := by
    rw [getElem!_set!, ite_of_true ⟨rfl, by omega⟩]
  have hw0i : ∀ i, 1 ≤ i → (weight.set! 0 0)[i]! = weight[i]! := by
    intro i hi
    rw [getElem!_set!, ite_of_false (fun h => by omega)]
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := heapBuild_spec (weight.set! 0 0) α hw00
  have hinit := MInv_init α (weight.set! 0 0) (by omega) hw0size hw00
    (heapBuild (weight.set! 0 0) α).2 hb2 hb3 hb4 hb5
  obtain ⟨hfin, hn1⟩ := mergeLoop_inv α _ _ α α _ _ h258 hinit
  generalize hml : mergeLoop (weight.set! 0 0) α α (heapBuild (weight.set! 0 0) α).2
    (Array.replicate (2 * α + 2) 0) = ml at hfin hn1
  have hpass : pass weight α maxLen len =
      (ml.1, (lengthsLoop ml.2.2.2.2 α maxLen len).1, (lengthsLoop ml.2.2.2.2 α maxLen len).2) := by
    unfold pass
    simp only [hb1, show α * 2 + 2 = 2 * α + 2 from by omega, hml]
  rw [hpass]
  obtain ⟨w', N', n', h', p'⟩ := ml
  dsimp only at hfin hn1 ⊢
  have hn' : n' = 1 := by
    have := hfin.hpos
    omega
  subst hn'
  obtain ⟨hN, hroots⟩ := final_root α _ w' N' h' p' hfin
  have hvalid := hfin.valid
  have hv : ValidParents p' (N' + 1) := fun x hx =>
    ⟨(hvalid x hx).2.2.1, by have := (hvalid x hx).2.2.2; omega⟩
  obtain ⟨l1, l2, l3⟩ := lengthsLoop_spec p' (N' + 1) α maxLen len hv hlen
  have hdep : ∀ i, i < α → (lengthsLoop p' α maxLen len).1[i]! = depth p' (i + 1) := by
    intro i hi
    have := l2 (i + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel] at this
  have hleafnotroot : ∀ x, 1 ≤ x → x ≤ α → p'[x]! ≠ 0 := by
    intro x hx1 hx2 h0
    have := (hroots x).mp ⟨hx1, by omega, h0⟩
    omega
  refine ⟨hfin.wsize, fun i h1 h2 => ?_, l1, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [hfin.leaves i h1 h2, hw0i i h1]
  · rw [hdep i hi]
    have := depth_step hv (hleafnotroot (i + 1) (by omega) (by omega))
    omega
  · have hK := kraft_leaves α N' (fun x => p'[x]!) (depth p') (by omega)
      (fun x _ _ hx => ⟨(hvalid x hx).2.1, (hvalid x hx).2.2.1, (hvalid x hx).2.2.2⟩)
      (fun x _ _ hx => depth_step hv hx) (fun x _ _ hx => depth_root hx)
      (fun c hc1 hc2 => kids_card α N' p' hfin.kids c hc1 hc2) (roots_card N' p' hroots)
    refine Eq.trans ?_ hK
    rw [← sum_range_add_one]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hdep i (Finset.mem_range.mp hi)]
  · rw [l3]
    constructor
    · rintro ⟨i, h1, h2, h3⟩
      refine ⟨i - 1, by omega, ?_⟩
      rw [hdep (i - 1) (by omega), Nat.sub_add_cancel h1]
      exact h3
    · rintro ⟨i, h1, h3⟩
      rw [hdep i h1] at h3
      exact ⟨i + 1, by omega, by omega, h3⟩
  · intro hl i hi
    rw [hdep i hi]
    have hlight : Light α (weight.set! 0 0) := fun j hj1 hj2 => by
      rw [hw0i j hj1]
      exact ⟨(hleaf j hj1 hj2).1, (hleaf j hj1 hj2).2, hl j hj1 hj2⟩
    have hsm := hfin.small hlight
    obtain ⟨r, hr⟩ := reaches_depth hv (i + 1)
    have hroot := reaches_isRoot N' p'
      (fun x hx => ⟨(hvalid x hx).1, (hvalid x hx).2.2.1, (hvalid x hx).2.2.2⟩) hr (by omega)
      (by omega)
    have hrN : r = N' := (hroots r).mp hroot
    have hh := reaches_le_height w' p' hsm.height hr
    have hg := hsm.growth r hroot
    have htot := hsm.total
    rw [roots_eq N' p' hroots, Finset.sum_singleton] at htot
    rw [hrN] at hh hg
    have hH := height_le_15 _ _ hg (by omega)
    omega

end Bzip2.Proofs.Huffman.Tree
