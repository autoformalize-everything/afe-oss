import BZ2_hbMakeCodeLengths.Heaps

/-!
# `BZ2_hbMakeCodeLengths`: the weights stay below `2 ^ 31` (Oracle side)

The C compares weights as `Int32`s (`icmp slt`), the Oracle as naturals: they agree while every
weight is below `2 ^ 31`. A weight is a count (`w / 256`) and a height byte; `ADDWEIGHTS`
(`huffman.c:29-31`) gives a count at most the sum of the two counts plus 1 (the `|` with
`1 + MYMAX(...)` can carry into the count only when the height byte is 255). So the counts of
the roots add up to at most `T + (nNodes - alphaSize)`, `T` the leaf counts' sum (`RootSum`),
and every new weight is below `256 * (T + alphaSize)`; `T + alphaSize ≤ 2 ^ 23` keeps that below
`2 ^ 31`. `MI` is the merge loop's invariant: `Merge.MInv`, the bound on every weight, and
`RootSum`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Weights Bzip2.Proofs.Huffman.Heap.Defs
open private upHeap downHeap from Bzip2.Oracle.Compress.Huffman

/-- The counts of the roots add up to at most `T + (N - α)`. -/
def RootSum (α T : Nat) (weight : Array Nat) (N : Nat) (parent : Array Nat) : Prop :=
  ∑ x ∈ (Finset.Icc 1 N).filter (fun x => parent[x]! = 0), weight[x]! / 256 ≤ T + (N - α)

/-- `ADDWEIGHTS` adds the counts, plus at most 1. -/
theorem addWeights_le (w1 w2 : Nat) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32) :
    (((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max (w1 &&& 0xff) (w2 &&& 0xff))) / 256
      ≤ w1 / 256 + w2 / 256 + 1 := by
  have a1 := and_mask_hi w1 h1
  have a2 := and_mask_hi w2 h2
  have b1 : w1 &&& 0xff ≤ 255 := by rw [and_mask_lo]; omega
  have b2 : w2 &&& 0xff ≤ 255 := by rw [and_mask_lo]; omega
  have b : max (w1 &&& 0xff) (w2 &&& 0xff) ≤ 255 := max_le b1 b2
  have := Nat.or_le_add (a := (w1 &&& 0xffffff00) + (w2 &&& 0xffffff00))
    (b := 1 + max (w1 &&& 0xff) (w2 &&& 0xff))
  omega

/-- One merge keeps `RootSum`: the new root's count is at most the two merged ones' plus 1. -/
theorem rootSum_step (α T : Nat) (weight weight' : Array Nat) (N : Nat)
    (parent parent' : Array Nat) (n1 n2 wc : Nat) (hrs : RootSum α T weight N parent)
    (hαN : α ≤ N) (hr1 : IsRoot N parent n1) (hr2 : IsRoot N parent n2) (hne : n1 ≠ n2)
    (hwc : wc / 256 ≤ weight[n1]! / 256 + weight[n2]! / 256 + 1)
    (hw' : ∀ x, weight'[x]! = if x = N + 1 then wc else weight[x]!)
    (hpar : ∀ x, parent'[x]! = if x = n1 ∨ x = n2 then N + 1 else parent[x]!)
    (hpc : parent[N + 1]! = 0) :
    RootSum α T weight' (N + 1) parent' ∧
      weight[n1]! / 256 + weight[n2]! / 256 ≤ T + (N - α) := by
  have hroot := isRoot_merge N parent parent' n1 n2 hpar hpc hr1.2.1 hr2.2.1
  obtain ⟨h11, h12, h13⟩ := hr1
  obtain ⟨h21, h22, h23⟩ := hr2
  set R := (Finset.Icc 1 N).filter (fun x => parent[x]! = 0) with hR
  have hn1R : n1 ∈ R := by rw [hR, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨h11, h12⟩, h13⟩
  have hn2R : n2 ∈ R.erase n1 := by
    rw [Finset.mem_erase, hR, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => hne h.symm, ⟨h21, h22⟩, h23⟩
  have hsum1 := Finset.add_sum_erase R (fun x => weight[x]! / 256) hn1R
  have hsum2 := Finset.add_sum_erase (R.erase n1) (fun x => weight[x]! / 256) hn2R
  have htot : ∑ x ∈ R, weight[x]! / 256 ≤ T + (N - α) := hrs
  set S := ∑ x ∈ (R.erase n1).erase n2, weight[x]! / 256 with hS
  have hWsum : weight[n1]! / 256 + weight[n2]! / 256 + S ≤ T + (N - α) := by omega
  have hw'old : ∀ x, x ≤ N → weight'[x]! = weight[x]! := by
    intro x hx
    rw [hw' x, ite_of_false (by omega)]
  have hw'new : weight'[N + 1]! = wc := by rw [hw', ite_of_true rfl]
  refine ⟨?_, by omega⟩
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
  unfold RootSum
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
  rw [hcongr, hw'new]
  omega

/-- The merge loop's invariant for the C: `MInv`, every weight below `2 ^ 31`, and the counts of
the roots within `T + (N - α)`, with `T + α ≤ 2 ^ 23`. -/
structure MI (α T : Nat) (w0 : Array Nat) (b : MState) : Prop where
  inv : MInv α w0 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
  wlt : ∀ j : Nat, b.1[j]! < 2 ^ 31
  sum : RootSum α T b.1 b.2.1 b.2.2.2.2
  tα : T + α ≤ 2 ^ 23
  α258 : α ≤ 258

/-- The heap's entries `0 .. n` are nodes `0 .. N`. -/
theorem minv_heap_le {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) : ∀ j : Nat, j ≤ n → hh[j]! ≤ N := by
  intro j hj
  by_cases j0 : j = 0
  · subst j0; rw [h.heap0]; omega
  · have hp : 0 < cnt hh n hh[j]! := (cnt_pos_iff _ _ _).mpr ⟨j, by omega, hj, rfl⟩
    rw [h.roots] at hp
    split at hp
    · rename_i hr; exact hr.2.1
    · omega

theorem minv_N {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) : N + n = 2 * α := h.count

theorem mergeStep_eq (w : Array Nat) (N n : Nat) (hh p : Array Nat) :
    mergeStep w N n hh p =
      (w.set! (N + 1) (((w[hh[1]!]! &&& 0xffffff00) +
          (w[(downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]!]! &&& 0xffffff00)) |||
          (1 + max (w[hh[1]!]! &&& 0xff)
            (w[(downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]!]! &&& 0xff))),
        N + 1, n - 1 - 1 + 1,
        upHeap ((downHeap ((downHeap (hh.set! 1 hh[n]!) w (n - 1) 1).set! 1
            (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[n - 1]!) w (n - 1 - 1) 1).set!
          (n - 1 - 1 + 1) (N + 1))
          (w.set! (N + 1) (((w[hh[1]!]! &&& 0xffffff00) +
            (w[(downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]!]! &&& 0xffffff00)) |||
            (1 + max (w[hh[1]!]! &&& 0xff)
              (w[(downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]!]! &&& 0xff))))
          (n - 1 - 1 + 1),
        (p.set! hh[1]! (N + 1)).set! (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]! (N + 1)) :=
  rfl

/-- One pass of the merge loop keeps `MI`. -/
theorem mi_step {α T : Nat} {w0 : Array Nat} {b : MState} (h : MI α T w0 b) (hn : 1 < b.2.2.1) :
    MI α T w0 (mergeStep b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) := by
  obtain ⟨w, N, n, hh, p⟩ := b
  simp only at hn ⊢
  obtain ⟨hinv, hwlt, hsum, htα, h258⟩ := h
  simp only at hinv hwlt hsum
  have hinv' := mergeStep_inv α w0 w N n hh p h258 hinv hn _ _ _ _ _ rfl
  refine ⟨hinv', ?_, ?_, htα, h258⟩ <;> rw [mergeStep_eq] <;> simp only
  all_goals
    generalize hn1 : hh[1]! = n1
    generalize hh1 : downHeap (hh.set! 1 hh[n]!) w (n - 1) 1 = h1
    generalize hn2 : h1[1]! = n2
    generalize hwc : ((w[n1]! &&& 0xffffff00) + (w[n2]! &&& 0xffffff00)) |||
      (1 + max (w[n1]! &&& 0xff) (w[n2]! &&& 0xff)) = wc
  -- the facts both goals need: `n1`, `n2` are different roots, `N + 1` is new
  all_goals
    have hcount := hinv.count
    have hle := hinv.hle
    have hone : ∀ x, cnt hh n x ≤ 1 := by
      intro x
      rw [hinv.roots x]
      split <;> omega
    have hlt : ∀ x, 0 < cnt hh n x → x < N + 1 := by
      intro x hx
      rw [hinv.roots x] at hx
      split at hx
      · rename_i hr; exact Nat.lt_succ_of_le hr.2.1
      · omega
    have hsz := hinv.wsize
    have hw' : ∀ x, x < N + 1 → (w.set! (N + 1) wc)[x]! = w[x]! := by
      intro x hx
      rw [getElem!_set!, ite_of_false (by omega)]
    obtain ⟨c1, c2, hne, -, -, -, -, -, -⟩ := step_heap hh w (w.set! (N + 1) wc) n (N + 1)
      (by omega) (by rw [hinv.hsize]; omega)
      (by rw [hinv.heap0, getElem!_set!, ite_of_false (by omega)]; exact hinv.weight0)
      hinv.order hone hlt hw' n1 n2 h1 _ _ hn1.symm hh1.symm hn2.symm rfl rfl
    rw [hinv.roots] at c1 c2
    have hr1 : IsRoot N p n1 := by
      by_contra hc; rw [ite_of_false hc] at c1; omega
    have hr2 : IsRoot N p n2 := by
      by_contra hc; rw [ite_of_false hc] at c2; omega
    have hpc : p[N + 1]! = 0 := by
      by_contra hc
      have := hinv.valid (N + 1) hc
      omega
    have hn1N := hr1.2.1
    have hn2N := hr2.2.1
    have hwcle : wc / 256 ≤ w[n1]! / 256 + w[n2]! / 256 + 1 := by
      rw [← hwc]
      exact addWeights_le _ _ (by have := hwlt n1; omega) (by have := hwlt n2; omega)
    have hpar : ∀ x, ((p.set! n1 (N + 1)).set! n2 (N + 1))[x]! =
        if x = n1 ∨ x = n2 then N + 1 else p[x]! :=
      fun x => parent_get p n1 n2 (N + 1) x (by rw [hinv.psize]; omega)
        (by rw [hinv.psize]; omega)
    have hwx : ∀ x, (w.set! (N + 1) wc)[x]! = if x = N + 1 then wc else w[x]! := by
      intro x
      rw [getElem!_set!]
      by_cases hx : x = N + 1
      · rw [ite_of_true ⟨hx.symm, by omega⟩, ite_of_true hx]
      · rw [ite_of_false (fun h => hx h.1.symm), ite_of_false hx]
    obtain ⟨hrs', hsum12⟩ := rootSum_step α T w (w.set! (N + 1) wc) N p
      ((p.set! n1 (N + 1)).set! n2 (N + 1)) n1 n2 wc hsum (by omega) hr1 hr2 hne hwcle hwx hpar hpc
  · -- every weight stays below `2 ^ 31`
    intro j
    rw [hwx j]
    split
    · have : wc / 256 ≤ T + α - 1 := by omega
      have : wc < 256 * (T + α) := by omega
      omega
    · exact hwlt j
  · exact hrs'

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
