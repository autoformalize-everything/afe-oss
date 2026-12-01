import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# Huffman proofs: the Kraft sum of a full binary tree

`BZ2_hbMakeCodeLengths` builds a binary tree whose leaves are the symbols `1 .. α` and whose inner
nodes `α + 1 .. N` each have exactly two children (`huffman.c:100-110`: the two lightest roots
get the new node as their parent), and reads each code length off it as the number of steps from
the leaf to the root (`huffman.c:114-121`). `kraft_leaves` is the fact about such trees that makes
the lengths a complete code: `∑ 2 ^ (-length) = 1` over the leaves.

The tree is given by its parent function `P` (`0` for a node without parent) and the depth `d` of
each node, which is `0` at the root and one more than the depth of the parent below it. The sum
is counted twice: the non-roots are the children of the inner nodes, two for each, and each child
has half the share `2 ^ (-d)` of its parent, so the non-roots carry exactly the shares of the
inner nodes; the shares of all nodes are those of the leaves, the inner nodes and nothing else;
and the one root has share 1. What is left for the leaves is that share.
-/

namespace Bzip2.Proofs.Huffman.Kraft

/-- The Kraft sum of the leaves `1 .. α` of a tree on the nodes `1 .. N` is 1. A node `x` has
parent `P x` (`0` when it has none) and depth `d x`. Every non-root has an inner node
(`α < P x ≤ N`) as parent and one more than its parent's depth, the root has depth 0, each inner
node has exactly two children, and there is exactly one root. -/
theorem kraft_leaves (α N : Nat) (P d : Nat → Nat) (hα : α ≤ N)
    (hP : ∀ x, 1 ≤ x → x ≤ N → P x ≠ 0 → α < P x ∧ x < P x ∧ P x ≤ N)
    (hd : ∀ x, 1 ≤ x → x ≤ N → P x ≠ 0 → d x = d (P x) + 1)
    (hroot : ∀ x, 1 ≤ x → x ≤ N → P x = 0 → d x = 0)
    (hch : ∀ c, α < c → c ≤ N → ((Finset.Icc 1 N).filter (fun x => P x = c)).card = 2)
    (hone : ((Finset.Icc 1 N).filter (fun x => P x = 0)).card = 1) :
    ∑ x ∈ Finset.Icc 1 α, (1 / 2 : ℚ) ^ d x = 1 := by
  -- the nodes are the leaves and the inner nodes
  have hsplit : ∑ x ∈ Finset.Icc 1 N, (1 / 2 : ℚ) ^ d x =
      ∑ x ∈ Finset.Icc 1 α, (1 / 2 : ℚ) ^ d x + ∑ c ∈ Finset.Ioc α N, (1 / 2 : ℚ) ^ d c := by
    have e1 : Finset.Icc 1 α = Finset.Ioc 0 α := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have e2 : Finset.Icc 1 N = Finset.Ioc 0 N := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [e1, e2]
    exact (Finset.sum_Ioc_consecutive (fun x => (1 / 2 : ℚ) ^ d x) (Nat.zero_le α) hα).symm
  -- the one root has share 1
  have hroots : ∑ x ∈ (Finset.Icc 1 N).filter (fun x => P x = 0), (1 / 2 : ℚ) ^ d x = 1 := by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
    have hmem : r ∈ (Finset.Icc 1 N).filter (fun x => P x = 0) := by
      rw [hr]
      exact Finset.mem_singleton_self r
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    rw [hr, Finset.sum_singleton, hroot r hmem.1.1 hmem.1.2 hmem.2, pow_zero]
  -- the non-roots are two children of each inner node, each with half the share of its parent
  have hnon : ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ¬ P x = 0), (1 / 2 : ℚ) ^ d x =
      ∑ c ∈ Finset.Ioc α N, (1 / 2 : ℚ) ^ d c := by
    have hmaps : ∀ x ∈ (Finset.Icc 1 N).filter (fun x => ¬ P x = 0), P x ∈ Finset.Ioc α N := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      have h := hP x hx.1.1 hx.1.2 hx.2
      rw [Finset.mem_Ioc]
      exact ⟨h.1, h.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_Ioc] at hc
    have hfib : ((Finset.Icc 1 N).filter (fun x => ¬ P x = 0)).filter (fun x => P x = c) =
        (Finset.Icc 1 N).filter (fun x => P x = c) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, by omega⟩, h3⟩
    rw [hfib]
    have hhalf : ∀ x ∈ (Finset.Icc 1 N).filter (fun x => P x = c),
        (1 / 2 : ℚ) ^ d x = (1 / 2 : ℚ) ^ d c / 2 := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rw [hd x hx.1.1 hx.1.2 (by omega), hx.2, pow_succ]
      ring
    rw [Finset.sum_congr rfl hhalf, Finset.sum_const, hch c hc.1 hc.2, nsmul_eq_mul]
    ring
  have htotal := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun x => P x = 0)
    (fun x => (1 / 2 : ℚ) ^ d x)
  rw [hroots, hnon, hsplit] at htotal
  exact (add_right_cancel htotal).symm

end Bzip2.Proofs.Huffman.Kraft
