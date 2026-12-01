import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Proofs.Huffman.Loops
import Bzip2.Proofs.Huffman.Chain
import Bzip2.Proofs.Huffman.Pass
import Bzip2.Proofs.Huffman.Weights
import Bzip2.Proofs.Huffman.Heap.Defs
import Bzip2.Proofs.Huffman.Heap.Up
import Bzip2.Proofs.Huffman.Heap.Down

/-!
# Huffman proofs: the heap and the merge loop of `makeCodeLengths`

The compressor builds the Huffman tree of `BZ2_hbMakeCodeLengths` with a heap of roots
(`huffman.c:91-110`): the leaves go in one by one (`heapBuild`), then, while two roots are left,
the two lightest are removed and become the children of a new node whose weight adds theirs, and
the new node goes in (`mergeLoop`, one pass is `mergeStep`). This module proves what the loop
leaves, as `mergeLoop_inv`: the invariant `MInv` holds when it ends, with one root.

`MInv` says, at every pass: the arrays have their sizes; `nNodes + nHeap = 2 α`; the heap holds
each root once and nothing else, in heap order (`Heap.Up`, `Heap.Down`); every parent is a later
node, an inner node (above the leaves `1 .. α`); every inner node has exactly two children; and
the leaf weights are untouched. These hold for any weights. What the termination of
`makeCodeLengths` needs is the `SmallInv` part, which holds when `Light` does: every leaf count is
1 or 2, the counts that the scaling of `huffman.c:142-146` (`w` becomes `1 + w / 2`) leaves alone.
Then the counts of the roots are within a factor of 2 of each other (the merged roots are the two
lightest, so the new count is at most twice that of any other root), so a root of height `h` has
count at least `(3 / 2) ^ h` (`Weights.growth_merge`), and the counts of the roots add up to at
most `2 α`: every height, and so every length, is at most 15 (`Weights.height_le_15`).

The loops are the copies of `Pass` (`Pass.mergeLoop`); `mergeLoop_eq` shows by `rfl` that it is
`forIn` of `mergeBody`, so that `Loops.forIn_loop_rel` applies with the number of roots as the
measure.
-/

namespace Bzip2.Proofs.Huffman.Merge

open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman.Loops Bzip2.Proofs.Huffman.Pass
  Bzip2.Proofs.Huffman.Weights Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up
  Bzip2.Proofs.Huffman.Heap.Down
open private upHeap downHeap from Bzip2.Oracle.Compress.Huffman

/-! ### The heap of leaves -/

/-- One leaf put into the heap: the loop body of `heapBuild` (`huffman.c:91-96`). -/
def heapStep (weight : Array Nat) (b : Nat × Array Nat) (i : Nat) : Nat × Array Nat :=
  (b.1 + 1, upHeap (b.2.set! (b.1 + 1) i) weight (b.1 + 1))

theorem heapBuild_eq (weight : Array Nat) (α : Nat) : heapBuild weight α =
    (List.range' 1 α).foldl (heapStep weight) (0, Array.replicate (α + 2) 0) := by
  unfold heapBuild
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.add_sub_cancel, Nat.div_one]
  rfl

/-- After `k ≤ α` leaves the heap holds exactly the leaves `1 .. k`, in heap order. -/
theorem heapFold_spec (weight : Array Nat) (α : Nat) (hw0 : weight[0]! = 0) :
    ∀ k, k ≤ α →
      ((List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0)).1 = k ∧
      ((List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0)).2.size = α + 2 ∧
      ((List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0)).2[0]! = 0 ∧
      HeapOrd ((List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0)).2
        weight k ∧
      ∀ x, cnt ((List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0)).2 k x =
        if 1 ≤ x ∧ x ≤ k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, by simp, ?_, fun i h1 h2 => by omega, fun x => ?_⟩
    · simp
    · rw [cnt_zero]
      have : ¬ (1 ≤ x ∧ x ≤ 0) := by omega
      rw [ite_of_false this]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set s := (List.range' 1 k).foldl (heapStep weight) (0, Array.replicate (α + 2) 0) with hs
    have hstep : heapStep weight s (1 + 1 * k) =
        (k + 1, upHeap (s.2.set! (k + 1) (k + 1)) weight (k + 1)) := by
      unfold heapStep
      rw [h1]
      have e : 1 + 1 * k = k + 1 := by omega
      rw [e]
    rw [hstep]
    have hsent : weight[s.2[0]!]! = 0 := by rw [h3]; exact hw0
    obtain ⟨p1, p2, p3, p4⟩ := push_spec s.2 weight k (k + 1) (by omega) hsent h4
    refine ⟨rfl, ?_, ?_, p2, fun x => ?_⟩
    · exact p1.trans h2
    · exact p4.trans h3
    · rw [p3, h5]
      by_cases hx : x = k + 1
      · subst hx
        have a1 : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
        have a2 : (1 ≤ k + 1 ∧ k + 1 ≤ k + 1) := by omega
        rw [ite_of_false a1, ite_of_true a2, ite_of_true rfl]
      · have a3 : ¬ (k + 1 = x) := fun h => hx h.symm
        rw [ite_of_false a3]
        by_cases hx2 : 1 ≤ x ∧ x ≤ k
        · rw [ite_of_true hx2, ite_of_true ⟨hx2.1, by omega⟩]
        · rw [ite_of_false hx2, ite_of_false (fun h => hx2 ⟨h.1, by omega⟩)]

/-- The heap `heapBuild` leaves: all `α` leaves, in heap order, sentinel 0 in place. -/
theorem heapBuild_spec (weight : Array Nat) (α : Nat) (hw0 : weight[0]! = 0) :
    (heapBuild weight α).1 = α ∧ (heapBuild weight α).2.size = α + 2 ∧
    (heapBuild weight α).2[0]! = 0 ∧ HeapOrd (heapBuild weight α).2 weight α ∧
    ∀ x, cnt (heapBuild weight α).2 α x = if 1 ≤ x ∧ x ≤ α then 1 else 0 := by
  rw [heapBuild_eq]
  exact heapFold_spec weight α hw0 α (Nat.le_refl _)

/-! ### The invariant of the merge loop -/

/-- Node `x` is a root of the forest built so far: one of the nodes `1 .. nNodes` without a
parent. -/
def IsRoot (nNodes : Nat) (parent : Array Nat) (x : Nat) : Prop :=
  1 ≤ x ∧ x ≤ nNodes ∧ parent[x]! = 0

instance (nNodes : Nat) (parent : Array Nat) (x : Nat) : Decidable (IsRoot nNodes parent x) := by
  unfold IsRoot
  infer_instance

/-- The leaves of the tree are light: every leaf weight `w0[i]` (`1 ≤ i ≤ α`) is a count of 1 or 2
shifted by 8 (`w0[i] = 256 * count`), the counts that the scaling of `BZ2_hbMakeCodeLengths`
leaves alone (`huffman.c:142-146`: `1 + 1 / 2 = 1`, `1 + 2 / 2 = 2`). -/
def Light (α : Nat) (w0 : Array Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ α → 256 ≤ w0[i]! ∧ w0[i]! % 256 = 0 ∧ w0[i]! ≤ 512

/-- What the merging keeps true when the leaves are light: a node of height `h` (the low byte
of its weight) and count `W` (the weight divided by 256) satisfies `(3 / 2) ^ h ≤ W`; the counts
of all roots are within a factor of 2 of each other; a parent is higher than its children; and
the counts of the roots add up to at most `2 α`. -/
structure SmallInv (α : Nat) (weight : Array Nat) (nNodes : Nat) (parent : Array Nat) : Prop where
  /-- A root of height `h` has count at least `(3 / 2) ^ h`. -/
  growth : ∀ x, IsRoot nNodes parent x →
    3 ^ (weight[x]! % 256) ≤ 2 ^ (weight[x]! % 256) * (weight[x]! / 256)
  /-- The counts of two roots are within a factor of 2. -/
  ratio : ∀ x y, IsRoot nNodes parent x → IsRoot nNodes parent y →
    weight[x]! / 256 ≤ 2 * (weight[y]! / 256)
  /-- A parent is higher than its child. -/
  height : ∀ x : Nat, parent[x]! ≠ 0 → weight[x]! % 256 + 1 ≤ weight[parent[x]!]! % 256
  /-- The counts of the roots add up to at most `2 α`. -/
  total : ∑ x ∈ (Finset.Icc 1 nNodes).filter (fun x => parent[x]! = 0), weight[x]! / 256
    ≤ 2 * α

/-- What the merge loop keeps true: the sizes of the arrays; `nNodes + nHeap = 2 α` (every merge
adds a node and removes a root); the sentinels; the leaf weights untouched; the heap in heap
order, holding each root once and nothing else; the parents larger than their children and not
leaves; every inner node the parent of exactly two nodes; and the light case's `SmallInv`. -/
structure MInv (α : Nat) (w0 weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    Prop where
  /-- Size of `weight`. -/
  wsize : weight.size = 2 * α + 2
  /-- Size of `heap`. -/
  hsize : heap.size = α + 2
  /-- Size of `parent`. -/
  psize : parent.size = 2 * α + 2
  /-- Every merge adds one node and removes one root. -/
  count : nNodes + nHeap = 2 * α
  /-- There is always a root. -/
  hpos : 1 ≤ nHeap
  /-- There are at most `α` roots. -/
  hle : nHeap ≤ α
  /-- The sentinel of the heap. -/
  heap0 : heap[0]! = 0
  /-- The sentinel weight. -/
  weight0 : weight[0]! = 0
  /-- The weights of the leaves are those the loop started with. -/
  leaves : ∀ i, 1 ≤ i → i ≤ α → weight[i]! = w0[i]!
  /-- The heap is in heap order. -/
  order : HeapOrd heap weight nHeap
  /-- The heap holds each root once and nothing else. -/
  roots : ∀ x, cnt heap nHeap x = if IsRoot nNodes parent x then 1 else 0
  /-- A parent is a larger node, an inner node. -/
  valid : ∀ x : Nat, parent[x]! ≠ 0 → 1 ≤ x ∧ α < parent[x]! ∧ x < parent[x]! ∧ parent[x]! ≤ nNodes
  /-- Every inner node has exactly two children. -/
  kids : ∀ c, α < c → c ≤ nNodes → ∃ a b, a ≠ b ∧ 1 ≤ a ∧ a ≤ nNodes ∧ 1 ≤ b ∧ b ≤ nNodes ∧
    ∀ x, 1 ≤ x → x ≤ nNodes → (parent[x]! = c ↔ x = a ∨ x = b)
  /-- The light case. -/
  small : Light α w0 → SmallInv α weight nNodes parent

/-- The state the merge loop starts from. -/
theorem MInv_init (α : Nat) (w0 : Array Nat) (hα : 1 ≤ α) (hw : w0.size = 2 * α + 2)
    (hw0 : w0[0]! = 0) (heap : Array Nat) (hhs : heap.size = α + 2) (hh0 : heap[0]! = 0)
    (hord : HeapOrd heap w0 α) (hcnt : ∀ x, cnt heap α x = if 1 ≤ x ∧ x ≤ α then 1 else 0) :
    MInv α w0 w0 α α heap (Array.replicate (2 * α + 2) 0) := by
  have hp : ∀ x : Nat, (Array.replicate (2 * α + 2) 0)[x]! = 0 := by
    intro x
    rw [getElem!_replicate]
    split <;> rfl
  refine ⟨hw, hhs, by simp, by omega, hα, Nat.le_refl _, hh0, hw0, fun i _ _ => rfl, hord,
    fun x => ?_, fun x h => absurd (hp x) h, fun c h1 h2 => by omega, fun hl => ?_⟩
  · rw [hcnt x]
    have : IsRoot α (Array.replicate (2 * α + 2) 0) x ↔ (1 ≤ x ∧ x ≤ α) := by
      unfold IsRoot
      simp only [hp x, and_true]
    by_cases h : 1 ≤ x ∧ x ≤ α
    · rw [ite_of_true h, ite_of_true (this.mpr h)]
    · rw [ite_of_false h, ite_of_false (fun h' => h (this.mp h'))]
  · have hpar : ∀ x : Nat, (Array.replicate (2 * α + 2) 0)[x]! = 0 := hp
    refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x hx => absurd (hpar x) hx, ?_⟩
    · obtain ⟨h1, h2, _⟩ := hx
      obtain ⟨l1, l2, l3⟩ := hl x h1 h2
      have : w0[x]! / 256 ≥ 1 := by omega
      rw [l2]
      simp only [pow_zero, one_mul]
      omega
    · obtain ⟨h1, h2, _⟩ := hx
      obtain ⟨h3, h4, _⟩ := hy
      obtain ⟨l1, l2, l3⟩ := hl x h1 h2
      obtain ⟨m1, m2, m3⟩ := hl y h3 h4
      omega
    · simp only [hpar, Finset.filter_true_of_mem, implies_true]
      calc ∑ x ∈ Finset.Icc 1 α, w0[x]! / 256 ≤ ∑ _x ∈ Finset.Icc 1 α, 2 := by
            apply Finset.sum_le_sum
            intro x hx
            rw [Finset.mem_Icc] at hx
            have := hl x hx.1 hx.2
            omega
        _ = 2 * α := by
          rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.card_Icc]
          omega

/-! ### One pass of the merge loop -/

/-- The state of the merge loop: `weight`, `nNodes`, `nHeap`, `heap`, `parent`. -/
abbrev MState : Type := Array Nat × Nat × Nat × Array Nat × Array Nat

/-- One pass of the merge loop (`huffman.c:101-109`). -/
def mergeStep (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) : MState :=
  let n1 := heap[1]!
  let heap := heap.set! 1 heap[nHeap]!
  let nHeap := nHeap - 1
  let heap := downHeap heap weight nHeap 1
  let n2 := heap[1]!
  let heap := heap.set! 1 heap[nHeap]!
  let nHeap := nHeap - 1
  let heap := downHeap heap weight nHeap 1
  let nNodes := nNodes + 1
  let parent := (parent.set! n1 nNodes).set! n2 nNodes
  let w1 := weight[n1]!
  let w2 := weight[n2]!
  let weight := weight.set! nNodes
    (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff)))
  let nHeap := nHeap + 1
  let heap := heap.set! nHeap nNodes
  let heap := upHeap heap weight nHeap
  (weight, nNodes, nHeap, heap, parent)

/-- The body of the merge loop: a pass while more than one root is left (`huffman.c:100`). -/
def mergeBody (_ : Unit) (s : MState) : Id (ForInStep MState) :=
  if s.2.2.1 > 1 then pure (.yield (mergeStep s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2))
  else pure (.done s)

theorem mergeLoop_eq (weight : Array Nat) (nNodes nHeap : Nat) (heap parent : Array Nat) :
    mergeLoop weight nNodes nHeap heap parent =
      forIn Lean.Loop.mk (weight, nNodes, nHeap, heap, parent) mergeBody := by
  unfold mergeLoop mergeBody mergeStep
  rfl

/-! ### The heap in one pass -/

/-- The heap-level effect of one pass of the merge loop (`huffman.c:101-109`): the root is
removed twice and the new node put in. `n1` and `n2` are the two removed nodes: roots of the
forest, different, and no heavier than any other root; `h3` is the new heap, in heap order for
the weights `w'`. -/
theorem step_heap (heap weight w' : Array Nat) (n c : Nat) (hn : 2 ≤ n) (hns : n < heap.size)
    (hsent : w'[heap[0]!]! = 0) (hord : HeapOrd heap weight n)
    (hone : ∀ x, cnt heap n x ≤ 1) (hlt : ∀ x, 0 < cnt heap n x → x < c)
    (hw' : ∀ x, x < c → w'[x]! = weight[x]!)
    (n1 n2 : Nat) (h1 h2 h3 : Array Nat) (e1 : n1 = heap[1]!)
    (e2 : h1 = downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1) (e3 : n2 = h1[1]!)
    (e4 : h2 = downHeap (h1.set! 1 h1[n - 1]!) weight (n - 1 - 1) 1)
    (e5 : h3 = upHeap (h2.set! (n - 1 - 1 + 1) c) w' (n - 1 - 1 + 1)) :
    0 < cnt heap n n1 ∧ 0 < cnt heap n n2 ∧ n1 ≠ n2 ∧
    (∀ x, 0 < cnt heap n x → weight[n1]! ≤ weight[x]!) ∧
    (∀ x, 0 < cnt heap n x → x ≠ n1 → weight[n2]! ≤ weight[x]!) ∧
    h3.size = heap.size ∧ HeapOrd h3 w' (n - 1) ∧ h3[0]! = heap[0]! ∧
    (∀ x, cnt h3 (n - 1) x + (if n1 = x then 1 else 0) + (if n2 = x then 1 else 0) =
      cnt heap n x + (if c = x then 1 else 0)) := by
  have hn' : n - 1 - 1 + 1 = n - 1 := by omega
  obtain ⟨p1s, p1o, p1c, p10⟩ := pop_spec heap weight n (by omega) hns hord
  rw [← e2, ← e1] at p1c
  rw [← e2] at p1s p1o p10
  obtain ⟨p2s, p2o, p2c, p20⟩ := pop_spec h1 weight (n - 1) (by omega) (by omega) p1o
  rw [← e3] at p2c
  rw [← e4] at p2s p2o p2c p20
  -- n1 and n2 are in the heap
  have hn1 : 0 < cnt heap n n1 :=
    (cnt_pos_iff heap n n1).mpr ⟨1, Nat.le_refl _, by omega, e1.symm⟩
  have hn2' : 0 < cnt h1 (n - 1) n2 :=
    (cnt_pos_iff h1 (n - 1) n2).mpr ⟨1, Nat.le_refl _, by omega, e3.symm⟩
  have hn2 : 0 < cnt heap n n2 := by
    have := p1c n2
    omega
  have hne : n1 ≠ n2 := by
    intro heq
    have a1 := p1c n2
    have a2 := hone n2
    rw [heq, ite_of_true rfl] at a1
    omega
  refine ⟨hn1, hn2, hne, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi1, hi2, hi3⟩ := (cnt_pos_iff heap n x).mp hx
    have := hord.key_one_le i hi1 hi2
    unfold key at this
    rw [← e1, hi3] at this
    exact this
  · intro x hx hxn
    have hc1 : 0 < cnt h1 (n - 1) x := by
      have := p1c x
      have h0 : ¬ (n1 = x) := fun h => hxn h.symm
      rw [ite_of_false h0] at this
      omega
    obtain ⟨i, hi1, hi2, hi3⟩ := (cnt_pos_iff h1 (n - 1) x).mp hc1
    have := p1o.key_one_le i hi1 hi2
    unfold key at this
    rw [← e3, hi3] at this
    exact this
  · -- the new heap
    have hbound : ∀ x, 0 < cnt h2 (n - 1 - 1) x → x < c := by
      intro x hx
      apply hlt
      have a1 := p1c x
      have a2 := p2c x
      omega
    have hord2 : HeapOrd h2 w' (n - 1 - 1) := by
      intro i hi1 hi2
      have hk := p2o i hi1 hi2
      have b1 : 0 < cnt h2 (n - 1 - 1) (h2[i / 2]!) :=
        (cnt_pos_iff h2 (n - 1 - 1) _).mpr ⟨i / 2, by omega, by omega, rfl⟩
      have b2 : 0 < cnt h2 (n - 1 - 1) (h2[i]!) :=
        (cnt_pos_iff h2 (n - 1 - 1) _).mpr ⟨i, by omega, hi2, rfl⟩
      unfold key at hk ⊢
      rw [hw' _ (hbound _ b1), hw' _ (hbound _ b2)]
      exact hk
    have hsent2 : w'[h2[0]!]! = 0 := by rw [p20, p10]; exact hsent
    obtain ⟨q1, q2, q3, q4⟩ := push_spec h2 w' (n - 1 - 1) c (by omega) hsent2 hord2
    rw [← e5] at q1 q2 q3 q4
    rw [hn'] at q2 q3
    refine ⟨by omega, q2, by rw [q4, p20, p10], fun x => ?_⟩
    have a1 := p1c x
    have a2 := p2c x
    have a3 := q3 x
    rw [← hn'] at *
    omega

/-! ### The light case: one merge keeps `SmallInv` -/

/-- The roots of the forest after a merge of `n1` and `n2` into the node `N + 1`. -/
theorem isRoot_merge (N : Nat) (parent parent' : Array Nat) (n1 n2 : Nat)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) (hn1 : n1 ≤ N) (hn2 : n2 ≤ N) (x : Nat) :
    IsRoot (N + 1) parent' x ↔ x = N + 1 ∨ (IsRoot N parent x ∧ x ≠ n1 ∧ x ≠ n2) := by
  unfold IsRoot
  rw [hpar x]
  by_cases hx : x = N + 1
  · have h0 : ¬ (x = n1 ∨ x = n2) := by omega
    rw [ite_of_false h0, hx, hpc]
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      omega
  · by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12]
      constructor
      · rintro ⟨_, _, h⟩
        omega
      · rintro (h | ⟨_, h1, h2⟩)
        · exact absurd h hx
        · rcases hx12 with h | h
          · exact absurd h h1
          · exact absurd h h2
    · rw [ite_of_false hx12]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact Or.inr ⟨⟨h1, by omega, h3⟩, fun h => hx12 (Or.inl h), fun h => hx12 (Or.inr h)⟩
      · rintro (h | ⟨⟨h1, h2, h3⟩, _, _⟩)
        · exact absurd h hx
        · exact ⟨h1, by omega, h3⟩

/-- One merge keeps `SmallInv`: the new node has the sum of the counts and one more than the
greater height, and the merged roots are the two lightest, so the counts stay within a factor of 2
and the growth inequality follows from that of the children. -/
theorem small_step (α : Nat) (weight weight' : Array Nat) (N : Nat) (parent parent' : Array Nat)
    (n1 n2 wc : Nat) (hα : α ≤ 258) (hsm : SmallInv α weight N parent)
    (hvalid : ∀ x : Nat, parent[x]! ≠ 0 → x < parent[x]! ∧ parent[x]! ≤ N)
    (hr1 : IsRoot N parent n1) (hr2 : IsRoot N parent n2) (hne : n1 ≠ n2)
    (hmin1 : ∀ x, IsRoot N parent x → weight[n1]! ≤ weight[x]!)
    (hmin2 : ∀ x, IsRoot N parent x → x ≠ n1 → weight[n2]! ≤ weight[x]!)
    (hwc : wc = ((weight[n1]! &&& 0xffffff00) + (weight[n2]! &&& 0xffffff00)) |||
      (1 + max (weight[n1]! &&& 0xff) (weight[n2]! &&& 0xff)))
    (hw' : ∀ x, weight'[x]! = if x = N + 1 then wc else weight[x]!)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) :
    SmallInv α weight' (N + 1) parent' := by
  have hroot := isRoot_merge N parent parent' n1 n2 hpar hpc hr1.2.1 hr2.2.1
  obtain ⟨h11, h12, h13⟩ := hr1
  obtain ⟨h21, h22, h23⟩ := hr2
  -- the sum of the counts of the roots, with the two merged ones taken out
  set R := (Finset.Icc 1 N).filter (fun x => parent[x]! = 0) with hR
  have hn1R : n1 ∈ R := by rw [hR, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h11, h12⟩, h13⟩
  have hn2R : n2 ∈ R.erase n1 := by
    rw [Finset.mem_erase, hR, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => hne h.symm, ⟨h21, h22⟩, h23⟩
  have hsum1 := Finset.add_sum_erase R (fun x => weight[x]! / 256) hn1R
  have hsum2 := Finset.add_sum_erase (R.erase n1) (fun x => weight[x]! / 256) hn2R
  have htot := hsm.total
  rw [← hR] at htot
  set S := ∑ x ∈ (R.erase n1).erase n2, weight[x]! / 256 with hS
  have hWsum : weight[n1]! / 256 + weight[n2]! / 256 + S ≤ 2 * α := by omega
  -- the bytes of the two merged roots
  have hg1 := hsm.growth n1 ⟨h11, h12, h13⟩
  have hg2 := hsm.growth n2 ⟨h21, h22, h23⟩
  have hH1 := height_le_15 _ _ hg1 (by omega)
  have hH2 := height_le_15 _ _ hg2 (by omega)
  have hlt1 : weight[n1]! < 2 ^ 32 := by omega
  have hlt2 : weight[n2]! < 2 ^ 32 := by omega
  have hwc' := addWeights_eq _ _ hlt1 hlt2 (by omega)
  rw [← hwc] at hwc'
  have hwcd : wc / 256 = weight[n1]! / 256 + weight[n2]! / 256 := by omega
  have hwcm : wc % 256 = 1 + max (weight[n1]! % 256) (weight[n2]! % 256) := by omega
  have hmin1' : ∀ x, IsRoot N parent x → weight[n1]! / 256 ≤ weight[x]! / 256 :=
    fun x hx => Nat.div_le_div_right (hmin1 x hx)
  have hmin2' : ∀ x, IsRoot N parent x → x ≠ n1 → weight[n2]! / 256 ≤ weight[x]! / 256 :=
    fun x hx hxn => Nat.div_le_div_right (hmin2 x hx hxn)
  have hw'old : ∀ x, x ≤ N → weight'[x]! = weight[x]! := by
    intro x hx
    rw [hw' x, ite_of_false (by omega)]
  have hw'new : weight'[N + 1]! = wc := by rw [hw', ite_of_true rfl]
  refine ⟨fun x hx => ?_, fun x y hx hy => ?_, fun x hx => ?_, ?_⟩
  · -- growth
    rcases (hroot x).mp hx with h | ⟨hx', hx1, hx2⟩
    · subst h
      rw [hw'new, hwcd, hwcm]
      exact growth_merge _ _ _ _ hg1 hg2 (hsm.ratio _ _ ⟨h11, h12, h13⟩ ⟨h21, h22, h23⟩)
        (hsm.ratio _ _ ⟨h21, h22, h23⟩ ⟨h11, h12, h13⟩)
    · rw [hw'old x hx'.2.1]
      exact hsm.growth x hx'
  · -- ratio
    rcases (hroot x).mp hx with hx0 | ⟨hx', hx1, hx2⟩ <;>
      rcases (hroot y).mp hy with hy0 | ⟨hy', hy1, hy2⟩
    · subst hx0; subst hy0; omega
    · subst hx0
      rw [hw'new, hw'old y hy'.2.1, hwcd]
      have := hmin2' y hy' hy1
      have := hmin1' n2 ⟨h21, h22, h23⟩
      omega
    · subst hy0
      rw [hw'new, hw'old x hx'.2.1, hwcd]
      have := hsm.ratio x n1 hx' ⟨h11, h12, h13⟩
      omega
    · rw [hw'old x hx'.2.1, hw'old y hy'.2.1]
      exact hsm.ratio x y hx' hy'
  · -- height
    rw [hpar x] at hx ⊢
    by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12] at hx ⊢
      rw [hw'new]
      rcases hx12 with h | h
      · subst h
        rw [hw'old _ h12, hwcm]
        omega
      · subst h
        rw [hw'old _ h22, hwcm]
        omega
    · rw [ite_of_false hx12] at hx ⊢
      obtain ⟨hv1, hv2⟩ := hvalid x hx
      rw [hw'old x (by omega), hw'old _ hv2]
      exact hsm.height x hx
  · -- total
    have hRset : (Finset.Icc 1 (N + 1)).filter (fun x => parent'[x]! = 0) =
        insert (N + 1) ((R.erase n1).erase n2) := by
      ext x
      have hx := hroot x
      unfold IsRoot at hx
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_erase, hR, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro h
        rcases hx.mp ⟨h.1.1, h.1.2, h.2⟩ with h0 | ⟨⟨a1, a2, a3⟩, a4, a5⟩
        · exact Or.inl h0
        · exact Or.inr ⟨a5, a4, ⟨a1, a2⟩, a3⟩
      · rintro (h | ⟨a5, a4, ⟨a1, a2⟩, a3⟩)
        · have := hx.mpr (Or.inl h)
          exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
        · have := hx.mpr (Or.inr ⟨⟨a1, a2, a3⟩, a4, a5⟩)
          exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
    rw [hRset]
    have hnot : N + 1 ∉ (R.erase n1).erase n2 := by
      rw [Finset.mem_erase, Finset.mem_erase, hR, Finset.mem_filter, Finset.mem_Icc]
      rintro ⟨_, _, ⟨_, h⟩, _⟩
      omega
    rw [Finset.sum_insert hnot]
    have hcongr : ∑ x ∈ (R.erase n1).erase n2, weight'[x]! / 256 = S := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_erase, Finset.mem_erase, hR, Finset.mem_filter, Finset.mem_Icc] at hx
      rw [hw'old x hx.2.2.1.2]
    rw [hcongr, hw'new, hwcd]
    omega

/-! ### One pass of the merge loop keeps the invariant -/

/-- Setting the parent of two nodes. -/
theorem parent_get (parent : Array Nat) (n1 n2 c x : Nat) (h1 : n1 < parent.size)
    (h2 : n2 < parent.size) :
    ((parent.set! n1 c).set! n2 c)[x]! = if x = n1 ∨ x = n2 then c else parent[x]! := by
  rw [getElem!_set!, Array.size_set!, getElem!_set!]
  by_cases hx2 : n2 = x
  · rw [ite_of_true ⟨hx2, h2⟩, ite_of_true (Or.inr hx2.symm)]
  · rw [ite_of_false (fun h => hx2 h.1)]
    by_cases hx1 : n1 = x
    · rw [ite_of_true ⟨hx1, h1⟩, ite_of_true (Or.inl hx1.symm)]
    · rw [ite_of_false (fun h => hx1 h.1)]
      have hn : ¬ (x = n1 ∨ x = n2) := by
        rintro (h | h)
        · exact hx1 h.symm
        · exact hx2 h.symm
      rw [ite_of_false hn]

/-- One pass of the merge loop keeps `MInv`: the two lightest roots become the children of a new
node. -/
theorem mergeStep_inv (α : Nat) (w0 weight : Array Nat) (N n : Nat) (heap parent : Array Nat)
    (hα258 : α ≤ 258) (h : MInv α w0 weight N n heap parent) (hn : 1 < n)
    (weight' : Array Nat) (N' n' : Nat) (heap' parent' : Array Nat)
    (heq : mergeStep weight N n heap parent = (weight', N', n', heap', parent')) :
    MInv α w0 weight' N' n' heap' parent' := by
  simp only [mergeStep, Prod.mk.injEq] at heq
  obtain ⟨hw', hN', hn', hheap', hparent'⟩ := heq
  subst hN' hn'
  generalize hn1 : heap[1]! = n1 at hw' hheap' hparent'
  generalize hh1 : downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1 = h1 at hw' hheap' hparent'
  generalize hn2 : h1[1]! = n2 at hw' hheap' hparent'
  generalize hh2 : downHeap (h1.set! 1 h1[n - 1]!) weight (n - 1 - 1) 1 = h2 at hheap'
  generalize hwc : ((weight[n1]! &&& 4294967040) + (weight[n2]! &&& 4294967040) |||
    1 + max (weight[n1]! &&& 255) (weight[n2]! &&& 255)) = wc at hw' hheap'
  subst hw'
  have hone : ∀ x, cnt heap n x ≤ 1 := by
    intro x
    rw [h.roots x]
    split <;> omega
  have hcr : ∀ x, 0 < cnt heap n x → IsRoot N parent x := by
    intro x hx
    by_contra hnr
    rw [h.roots x, ite_of_false hnr] at hx
    omega
  have hcr' : ∀ x, IsRoot N parent x → 0 < cnt heap n x := by
    intro x hx
    rw [h.roots x, ite_of_true hx]
    omega
  have hlt : ∀ x, 0 < cnt heap n x → x < N + 1 := fun x hx => by
    have := (hcr x hx).2.1
    omega
  have hcw : N + 1 < weight.size := by
    have := h.wsize
    have := h.count
    omega
  have hwget : ∀ x, (weight.set! (N + 1) wc)[x]! = if x = N + 1 then wc else weight[x]! := by
    intro x
    rw [getElem!_set!]
    by_cases hx : N + 1 = x
    · rw [ite_of_true ⟨hx, hcw⟩, ite_of_true hx.symm]
    · rw [ite_of_false (fun h' => hx h'.1), ite_of_false (fun h' => hx h'.symm)]
  have hw'lt : ∀ x, x < N + 1 → (weight.set! (N + 1) wc)[x]! = weight[x]! := fun x hx => by
    rw [hwget x, ite_of_false (by omega)]
  have hsent : (weight.set! (N + 1) wc)[heap[0]!]! = 0 := by
    rw [h.heap0, hw'lt 0 (by omega)]
    exact h.weight0
  have hnle : n < heap.size := by
    rw [h.hsize]
    have := h.hle
    omega
  obtain ⟨s1, s2, sne, smin1, smin2, ssize, sord, s0, scnt⟩ := step_heap heap weight
    (weight.set! (N + 1) wc) n (N + 1) (by omega) hnle hsent h.order hone hlt hw'lt n1 n2 h1 h2
    heap' hn1.symm hh1.symm hn2.symm hh2.symm hheap'.symm
  have hr1 := hcr n1 s1
  have hr2 := hcr n2 s2
  have hpc : parent[N + 1]! = 0 := by
    by_contra hne
    have := h.valid (N + 1) hne
    omega
  have hn1p : n1 < parent.size := by
    have := h.psize
    have := hr1.2.1
    have := h.count
    omega
  have hn2p : n2 < parent.size := by
    have := h.psize
    have := hr2.2.1
    have := h.count
    omega
  have hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]! := by
    intro x
    rw [← hparent']
    exact parent_get parent n1 n2 (N + 1) x hn1p hn2p
  have hroot := isRoot_merge N parent parent' n1 n2 hpar hpc hr1.2.1 hr2.2.1
  have hnN : α ≤ N := by
    have := h.count
    have := h.hle
    omega
  have e : n - 1 - 1 + 1 = n - 1 := by omega
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sord, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_set!]
    exact h.wsize
  · rw [ssize]
    exact h.hsize
  · rw [← hparent', Array.size_set!, Array.size_set!]
    exact h.psize
  · have := h.count
    omega
  · omega
  · have := h.hle
    omega
  · rw [s0]
    exact h.heap0
  · rw [hw'lt 0 (by omega)]
    exact h.weight0
  · intro i hi1 hi2
    rw [hw'lt i (by omega)]
    exact h.leaves i hi1 hi2
  · -- the heap holds each root once
    intro x
    have a := scnt x
    rw [h.roots x] at a
    by_cases hA : x = N + 1
    · have hP : IsRoot (N + 1) parent' x := (hroot x).mpr (Or.inl hA)
      have hnr : ¬ IsRoot N parent x := by
        rintro ⟨_, h2, _⟩
        omega
      have i1 : ¬ (n1 = x) := by
        have := hr1.2.1
        omega
      have i2 : ¬ (n2 = x) := by
        have := hr2.2.1
        omega
      have i0 : N + 1 = x := hA.symm
      rw [ite_of_false hnr, ite_of_false i1, ite_of_false i2, ite_of_true i0] at a
      rw [ite_of_true hP]
      omega
    · have j0 : ¬ (N + 1 = x) := fun h' => hA h'.symm
      rw [ite_of_false j0] at a
      by_cases hB : x = n1
      · have hnr : ¬ IsRoot (N + 1) parent' x := by
          intro hr
          rcases (hroot x).mp hr with h0 | ⟨_, h3, _⟩
          · exact hA h0
          · exact h3 hB
        have i1 : n1 = x := hB.symm
        have i2 : ¬ (n2 = x) := fun h2 => sne (hB.symm.trans h2.symm)
        have hxr : IsRoot N parent x := by rw [hB]; exact hr1
        rw [ite_of_true i1, ite_of_false i2, ite_of_true hxr] at a
        rw [ite_of_false hnr]
        omega
      · have i1 : ¬ (n1 = x) := fun h' => hB h'.symm
        by_cases hC : x = n2
        · have hnr : ¬ IsRoot (N + 1) parent' x := by
            intro hr
            rcases (hroot x).mp hr with h0 | ⟨_, _, h4⟩
            · exact hA h0
            · exact h4 hC
          have i2 : n2 = x := hC.symm
          have hxr : IsRoot N parent x := by rw [hC]; exact hr2
          rw [ite_of_false i1, ite_of_true i2, ite_of_true hxr] at a
          rw [ite_of_false hnr]
          omega
        · have i2 : ¬ (n2 = x) := fun h' => hC h'.symm
          rw [ite_of_false i1, ite_of_false i2] at a
          by_cases hD : IsRoot N parent x
          · have hP : IsRoot (N + 1) parent' x := (hroot x).mpr (Or.inr ⟨hD, hB, hC⟩)
            rw [ite_of_true hD] at a
            rw [ite_of_true hP]
            omega
          · have hP : ¬ IsRoot (N + 1) parent' x := by
              intro hr
              rcases (hroot x).mp hr with h0 | ⟨h5, _, _⟩
              · exact hA h0
              · exact hD h5
            rw [ite_of_false hD] at a
            rw [ite_of_false hP]
            omega
  · -- the parents
    intro x hx
    rw [hpar x] at hx ⊢
    by_cases hx12 : x = n1 ∨ x = n2
    · rw [ite_of_true hx12] at hx ⊢
      have hxr : IsRoot N parent x := by
        rcases hx12 with h' | h'
        · rw [h']
          exact hr1
        · rw [h']
          exact hr2
      have := hxr.1
      have := hxr.2.1
      exact ⟨hxr.1, by omega, by omega, Nat.le_refl _⟩
    · rw [ite_of_false hx12] at hx ⊢
      obtain ⟨a1, a2, a3, a4⟩ := h.valid x hx
      exact ⟨a1, a2, a3, by omega⟩
  · -- the children
    intro c hc1 hc2
    by_cases hcN : c = N + 1
    · refine ⟨n1, n2, sne, hr1.1, by have := hr1.2.1; omega, hr2.1, by have := hr2.2.1; omega,
        fun x hx1 hx2 => ?_⟩
      rw [hpar x, hcN]
      by_cases hx12 : x = n1 ∨ x = n2
      · rw [ite_of_true hx12]
        exact ⟨fun _ => hx12, fun _ => rfl⟩
      · rw [ite_of_false hx12]
        constructor
        · intro hp
          have hp0 : parent[x]! ≠ 0 := by omega
          have := (h.valid x hp0).2.2.2
          omega
        · intro h12
          exact absurd h12 hx12
    · obtain ⟨a, b, hab, ha1, ha2, hb1, hb2, hk⟩ := h.kids c hc1 (by omega)
      refine ⟨a, b, hab, ha1, by omega, hb1, by omega, fun x hx1 hx2 => ?_⟩
      have hnb : ∀ y, IsRoot N parent y → y ≠ a ∧ y ≠ b := by
        intro y hy
        have hk' := hk y hy.1 hy.2.1
        have hpy := hy.2.2
        constructor
        · intro hya
          have := hk'.mpr (Or.inl hya)
          omega
        · intro hyb
          have := hk'.mpr (Or.inr hyb)
          omega
      rw [hpar x]
      by_cases hx12 : x = n1 ∨ x = n2
      · rw [ite_of_true hx12]
        have hxr : IsRoot N parent x := by
          rcases hx12 with h' | h'
          · rw [h']
            exact hr1
          · rw [h']
            exact hr2
        have := hnb x hxr
        constructor
        · intro hp
          omega
        · rintro (h' | h')
          · exact absurd h' this.1
          · exact absurd h' this.2
      · rw [ite_of_false hx12]
        by_cases hxN : x = N + 1
        · rw [hxN, hpc]
          constructor
          · intro hp
            omega
          · rintro (h' | h')
            · omega
            · omega
        · exact hk x hx1 (by omega)
  · -- the light case
    intro hl
    exact small_step α weight (weight.set! (N + 1) wc) N parent parent' n1 n2 wc hα258
      (h.small hl) (fun x hx => ⟨(h.valid x hx).2.2.1, (h.valid x hx).2.2.2⟩) hr1 hr2 sne
      (fun x hx => smin1 x (hcr' x hx)) (fun x hx hxn => smin2 x (hcr' x hx) hxn) hwc.symm hwget
      hpar hpc

/-! ### The whole merge loop -/

theorem mergeStep_nHeap (weight : Array Nat) (N n : Nat) (heap parent : Array Nat) :
    (mergeStep weight N n heap parent).2.2.1 = n - 1 - 1 + 1 := rfl

/-- The merge loop ends with the invariant and one root left (`huffman.c:100`). -/
theorem mergeLoop_inv (α : Nat) (w0 weight : Array Nat) (N n : Nat) (heap parent : Array Nat)
    (hα258 : α ≤ 258) (h : MInv α w0 weight N n heap parent) :
    MInv α w0 (mergeLoop weight N n heap parent).1 (mergeLoop weight N n heap parent).2.1
      (mergeLoop weight N n heap parent).2.2.1 (mergeLoop weight N n heap parent).2.2.2.1
      (mergeLoop weight N n heap parent).2.2.2.2 ∧
    (mergeLoop weight N n heap parent).2.2.1 ≤ 1 := by
  rw [mergeLoop_eq]
  refine forIn_loop_rel (fun s : MState => MInv α w0 s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
    (fun _ r => MInv α w0 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ r.2.2.1 ≤ 1)
    (fun s => s.2.2.1) mergeBody ?_ ?_ (weight, N, n, heap, parent) h
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
    · rw [ite_of_false hgt] at hv
      cases hv
      exact ⟨hb, by omega⟩
  · intro b v hb hv
    unfold mergeBody at hv
    by_cases hgt : b.2.2.1 > 1
    · rw [ite_of_true hgt] at hv
      cases hv
      refine ⟨mergeStep_inv α w0 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 hα258 hb hgt _ _ _ _ _
        rfl, ?_, fun r hr => hr⟩
      rw [mergeStep_nHeap]
      omega
    · rw [ite_of_false hgt] at hv
      cases hv

/-! ### The tree the merge loop leaves -/

/-- With one root left, that root is the last node `nNodes = 2 α - 1`. -/
theorem final_root (α : Nat) (w0 weight : Array Nat) (N : Nat) (heap parent : Array Nat)
    (h : MInv α w0 weight N 1 heap parent) :
    N = 2 * α - 1 ∧ ∀ x, IsRoot N parent x ↔ x = N := by
  have hN : N = 2 * α - 1 := by
    have := h.count
    have := h.hle
    omega
  have hlast : IsRoot N parent N := by
    have := h.hle
    refine ⟨by omega, Nat.le_refl _, ?_⟩
    by_contra hne
    have := h.valid N hne
    omega
  refine ⟨hN, fun x => ⟨fun hx => ?_, fun hx => hx ▸ hlast⟩⟩
  have c1 := h.roots x
  have c2 := h.roots N
  rw [ite_of_true hx] at c1
  rw [ite_of_true hlast] at c2
  unfold cnt at c1 c2
  simp only [List.range'_one, List.filter_cons, List.filter_nil] at c1 c2
  by_cases e1 : (heap[1]! == x) = true
  · by_cases e2 : (heap[1]! == N) = true
    · simp only [beq_iff_eq] at e1 e2
      omega
    · rw [ite_of_false e2] at c2
      simp at c2
  · rw [ite_of_false e1] at c1
    simp at c1

/-- The inner nodes have exactly two children in the nodes `1 .. N`. -/
theorem kids_card (α N : Nat) (parent : Array Nat)
    (hk : ∀ c, α < c → c ≤ N → ∃ a b, a ≠ b ∧ 1 ≤ a ∧ a ≤ N ∧ 1 ≤ b ∧ b ≤ N ∧
      ∀ x, 1 ≤ x → x ≤ N → (parent[x]! = c ↔ x = a ∨ x = b)) (c : Nat) (hc1 : α < c)
    (hc2 : c ≤ N) : ((Finset.Icc 1 N).filter (fun x => parent[x]! = c)).card = 2 := by
  obtain ⟨a, b, hab, ha1, ha2, hb1, hb2, hx⟩ := hk c hc1 hc2
  have : (Finset.Icc 1 N).filter (fun x => parent[x]! = c) = {a, b} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact (hx x h1 h2).mp h3
    · intro h3
      rcases h3 with h3 | h3
      · rw [h3]
        exact ⟨⟨ha1, ha2⟩, (hx a ha1 ha2).mpr (Or.inl rfl)⟩
      · rw [h3]
        exact ⟨⟨hb1, hb2⟩, (hx b hb1 hb2).mpr (Or.inr rfl)⟩
  rw [this, Finset.card_pair hab]

/-- The root is the only node without a parent. -/
theorem roots_eq (N : Nat) (parent : Array Nat) (hr : ∀ x, IsRoot N parent x ↔ x = N) :
    (Finset.Icc 1 N).filter (fun x => parent[x]! = 0) = {N} := by
  ext x
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (hr x).mp ⟨h1, h2, h3⟩
  · intro h3
    have := (hr x).mpr h3
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- There is exactly one node without a parent. -/
theorem roots_card (N : Nat) (parent : Array Nat) (hr : ∀ x, IsRoot N parent x ↔ x = N) :
    ((Finset.Icc 1 N).filter (fun x => parent[x]! = 0)).card = 1 := by
  rw [roots_eq N parent hr, Finset.card_singleton]

/-- In the light case a walk of `d` steps from a node to a root is at most the root's height
(low byte of its weight) long. -/
theorem reaches_le_height (weight parent : Array Nat)
    (hh : ∀ x : Nat, parent[x]! ≠ 0 → weight[x]! % 256 + 1 ≤ weight[parent[x]!]! % 256)
    {x r d : Nat} (hr : Chain.Reaches parent x r d) : weight[x]! % 256 + d ≤ weight[r]! % 256 := by
  induction hr with
  | root _ => omega
  | step hne _ ih =>
    have := hh _ hne
    omega

end Bzip2.Proofs.Huffman.Merge
