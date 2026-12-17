import Batteries.Tactic.OpenPrivate
import Bzip2.Proofs.Huffman.Tree
import Bzip2.Proofs.Huffman.Tables

/-!
# `BZ2_hbMakeCodeLengths`: facts about the Oracle's loops

`Oracle.Compress.Huffman.makeCodeLengths` is split into its loops by `Proofs.Huffman.Pass`, and
`Proofs.Huffman.Merge`, `Heap.Up`, `Heap.Down`, `Walk` and `Outer` prove what they do. The bridge
proof runs each loop of the lifted code against the Oracle's, one iteration at a time; this module
gives the Oracle-side facts that needs, none of them about the bridge:

* `ures` and `dres`: where the `while` loops of `UPHEAP` and `DOWNHEAP` (`huffman.c:33-59`) stop,
  one iteration at a time (`ures_done`, `ures_yield`, `dres_done`, `dres_yield`), with the
  positions and entries they keep in range (`ures_inv`, `dres_inv`);
* `MI`: the merge loop's invariant `Merge.MInv` with every weight below `2 ^ 31` and the counts of
  the roots bounded (`RootSum`), kept by each merge (`mi_step`, `mi_loop`): the C compares
  weights as `Int32`s, the Oracle as naturals, and they agree below `2 ^ 31`;
* the initial weights (`initWeight_get`), the measure of the outer loop (`mu_init_le`) and the
  scaling (`flatten_lt`).

`ures`, `dres`, `RootSum`, `MI` and their lemmas follow the `leanmlir` track's proof of the same
function (`leanmlir/fn/BZ2_hbMakeCodeLengths/Heaps.lean`, `Merge.lean`, `Bound.lean`,
`Trip.lean`, `Refines.lean`), which states them about the same Oracle.
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Merge Bzip2.Proofs.Huffman.Weights
  Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Heap.Up Bzip2.Proofs.Huffman.Outer
open private upHeap downHeap from Bzip2.Oracle.Compress.Huffman

/-! ## The heap loops -/

/-- Where the loop of `DOWNHEAP` stops: the heap and `zz`. -/
def dres (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk (hh, zz) (Heap.Down.step w n tmp)

/-- Where the loop of `UPHEAP` stops: the heap and `zz`. -/
def ures (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk (hh, zz) (fun _ b => upBody w tmp b)

theorem dres_done (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : n < zz * 2 ∨ (zz * 2 ≤ n ∧
      w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!)) :
    dres w n tmp hh zz = (hh, zz) := by
  unfold dres
  rw [forIn_loop_unfold, Heap.Down.step_eq]
  rcases h with h | ⟨h1, h2⟩
  · rw [ite_eq_left (by simpa using h)]
  · rw [ite_eq_right (by simp; omega), ite_eq_left h2]

theorem dres_yield (w : Array Nat) (n tmp : Nat) (hh : Array Nat) (zz : Nat) (h1 : zz * 2 ≤ n)
    (h2 : ¬ w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!) :
    dres w n tmp hh zz = dres w n tmp (hh.set! zz hh[Heap.Down.minChild hh w n zz]!)
      (Heap.Down.minChild hh w n zz) := by
  conv => lhs; unfold dres
  rw [forIn_loop_unfold, Heap.Down.step_eq, ite_eq_right (by simp; omega), ite_eq_right h2]
  rfl

theorem ures_done (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : ¬ w[tmp]! < w[hh[zz / 2]!]!) : ures w tmp hh zz = (hh, zz) := by
  unfold ures
  rw [forIn_loop_unfold]
  unfold upBody
  rw [ite_eq_right h]
  rfl

theorem ures_yield (w : Array Nat) (tmp : Nat) (hh : Array Nat) (zz : Nat)
    (h : w[tmp]! < w[hh[zz / 2]!]!) :
    ures w tmp hh zz = ures w tmp (hh.set! zz hh[zz / 2]!) (zz / 2) := by
  conv => lhs; unfold ures
  rw [forIn_loop_unfold]
  unfold upBody
  rw [ite_eq_left h]
  rfl

/-- The C's choice of the child (`huffman.c:51-53`) is one of the two children. -/
theorem minChild_ge (hh w : Array Nat) (n zz : Nat) :
    zz * 2 ≤ Heap.Down.minChild hh w n zz ∧ Heap.Down.minChild hh w n zz ≤ zz * 2 + 1 := by
  unfold Heap.Down.minChild
  split <;> omega

/-- The heap's entries at positions `0 .. n` are nodes `0 .. N`. -/
def Small (hh : Array Nat) (n N : Nat) : Prop := ∀ j, j ≤ n → hh[j]! ≤ N

theorem Small.set {hh : Array Nat} {n N : Nat} (h : Small hh n N) (k x : Nat) (hx : x ≤ N) :
    Small (hh.set! k x) n N := by
  intro j hj
  rw [getElem!_set!]
  split
  · exact hx
  · exact h j hj

theorem Small.mono {hh : Array Nat} {n N n' N' : Nat} (h : Small hh n N) (hn : n' ≤ n)
    (hN : N ≤ N') : Small hh n' N' :=
  fun j hj => le_trans (h j (le_trans hj hn)) hN

/-- What the loop of `UPHEAP` keeps: it stops at a position in `1 .. zz`, the heap keeps its
size, its sentinel and its entries in range. -/
theorem ures_inv (w : Array Nat) (tmp n N : Nat) (hw0 : w[0]! = 0) :
    ∀ zz (hh : Array Nat), 1 ≤ zz → zz ≤ n → n < hh.size → hh[0]! = 0 → Small hh n N →
      1 ≤ (ures w tmp hh zz).2 ∧ (ures w tmp hh zz).2 ≤ zz ∧
      (ures w tmp hh zz).1.size = hh.size ∧ (ures w tmp hh zz).1[0]! = 0 ∧
      Small (ures w tmp hh zz).1 n N := by
  intro zz
  induction zz using Nat.strong_induction_on with
  | _ zz ih =>
  intro hh hz hzn hn h0 hs
  by_cases hlt : w[tmp]! < w[hh[zz / 2]!]!
  · rw [ures_yield w tmp hh zz hlt]
    have hz2 : 2 ≤ zz := by
      by_contra hc
      have : zz / 2 = 0 := by omega
      rw [this, h0, hw0] at hlt
      omega
    have h0' : (hh.set! zz hh[zz / 2]!)[0]! = 0 := by
      rw [getElem!_set!, ite_of_false (by omega), h0]
    have := ih (zz / 2) (by omega) (hh.set! zz hh[zz / 2]!) (by omega) (by omega)
      (by rw [Array.size_set!]; exact hn) h0' (hs.set zz _ (hs (zz / 2) (by omega)))
    rw [Array.size_set!] at this
    exact ⟨this.1, by omega, this.2.2.1, this.2.2.2⟩
  · rw [ures_done w tmp hh zz hlt]
    exact ⟨hz, le_rfl, rfl, h0, hs⟩

/-- What the loop of `DOWNHEAP` keeps: it stops at a position at least `zz` and at most
`max zz n`, the heap keeps its size, its entry 0 and its entries in range. -/
theorem dres_inv (w : Array Nat) (n tmp N : Nat) :
    ∀ d zz (hh : Array Nat), n + 1 - zz = d → 1 ≤ zz → n < hh.size → Small hh n N →
      zz ≤ (dres w n tmp hh zz).2 ∧ ((dres w n tmp hh zz).2 = zz ∨ (dres w n tmp hh zz).2 ≤ n) ∧
      (dres w n tmp hh zz).1.size = hh.size ∧ (dres w n tmp hh zz).1[0]! = hh[0]! ∧
      Small (dres w n tmp hh zz).1 n N := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro zz hh hd hz hn hs
  by_cases h1 : n < zz * 2
  · rw [dres_done w n tmp hh zz (Or.inl h1)]
    exact ⟨le_rfl, Or.inl rfl, rfl, rfl, hs⟩
  by_cases h2 : w[tmp]! < w[hh[Heap.Down.minChild hh w n zz]!]!
  · rw [dres_done w n tmp hh zz (Or.inr ⟨by omega, h2⟩)]
    exact ⟨le_rfl, Or.inl rfl, rfl, rfl, hs⟩
  rw [dres_yield w n tmp hh zz (by omega) h2]
  have hm := minChild_ge hh w n zz
  have hmn := (Heap.Down.minChild_spec hh w n zz (by omega)).2.2.1
  have := ih _ (by omega) (Heap.Down.minChild hh w n zz)
    (hh.set! zz hh[Heap.Down.minChild hh w n zz]!) rfl (by omega)
    (by rw [Array.size_set!]; exact hn) (hs.set zz _ (hs _ hmn))
  rw [Array.size_set!, getElem!_set!, ite_of_false (by omega)] at this
  refine ⟨by omega, ?_, this.2.2⟩
  rcases this.2.1 with h | h
  · right; omega
  · right; exact h

theorem downHeap_dres (hh w : Array Nat) (n : Nat) (h : 1 < hh.size) (x : Nat) :
    downHeap (hh.set! 1 x) w n 1 =
      (dres w n x (hh.set! 1 x) 1).1.set! (dres w n x (hh.set! 1 x) 1).2 x := by
  rw [Heap.Down.downHeap_eq]
  have : (hh.set! 1 x)[1]! = x := by rw [getElem!_set!, ite_of_true ⟨rfl, h⟩]
  rw [this]
  rfl

theorem upHeap_ures (hh w : Array Nat) (k x : Nat) (h : k < hh.size) :
    upHeap (hh.set! k x) w k =
      (ures w x (hh.set! k x) k).1.set! (ures w x (hh.set! k x) k).2 x := by
  rw [upHeap_eq]
  have : (hh.set! k x)[k]! = x := by rw [getElem!_set!, ite_of_true ⟨rfl, h⟩]
  rw [this]
  rfl

/-! ## The weights stay below `2 ^ 31` -/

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
theorem minv_small {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) : Small hh n N := by
  intro j hj
  by_cases j0 : j = 0
  · subst j0; rw [h.heap0]; omega
  · have hp : 0 < cnt hh n hh[j]! := (cnt_pos_iff _ _ _).mpr ⟨j, by omega, hj, rfl⟩
    rw [h.roots] at hp
    split at hp
    · rename_i hr; exact hr.2.1
    · omega

/-- The heap's entries `1 .. n` are nodes `1 .. N`. -/
theorem minv_pos {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ hh[j]! := by
  intro j hj1 hj
  have hp : 0 < cnt hh n hh[j]! := (cnt_pos_iff _ _ _).mpr ⟨j, hj1, hj, rfl⟩
  rw [h.roots] at hp
  split at hp
  · rename_i hr; exact hr.1
  · omega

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

/-- The two merged nodes are roots, different, and `N + 1` has no parent yet. -/
theorem merge_roots {α : Nat} {w0 w : Array Nat} {N n : Nat} {hh p : Array Nat}
    (h : MInv α w0 w N n hh p) (hn : 1 < n) :
    IsRoot N p hh[1]! ∧ IsRoot N p (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]! ∧
      hh[1]! ≠ (downHeap (hh.set! 1 hh[n]!) w (n - 1) 1)[1]! ∧ p[N + 1]! = 0 := by
  have hcount := h.count
  have hle := h.hle
  have hone : ∀ x, cnt hh n x ≤ 1 := by
    intro x
    rw [h.roots x]
    split <;> omega
  have hlt : ∀ x, 0 < cnt hh n x → x < N + 1 := by
    intro x hx
    rw [h.roots x] at hx
    split at hx
    · rename_i hr; exact Nat.lt_succ_of_le hr.2.1
    · omega
  have hw' : ∀ x, x < N + 1 → w[x]! = w[x]! := fun _ _ => rfl
  obtain ⟨c1, c2, hne, -, -, -, -, -, -⟩ := step_heap hh w w n (N + 1)
    (by omega) (by rw [h.hsize]; omega) (by rw [h.heap0]; exact h.weight0)
    h.order hone hlt hw' _ _ _ _ _ rfl rfl rfl rfl rfl
  rw [h.roots] at c1 c2
  refine ⟨?_, ?_, hne, ?_⟩
  · by_contra hc; rw [ite_of_false hc] at c1; omega
  · by_contra hc; rw [ite_of_false hc] at c2; omega
  · by_contra hc
    have := h.valid (N + 1) hc
    omega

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
    have hwcle : wc / 256 ≤ w[n1]! / 256 + w[n2]! / 256 + 1 := by
      rw [← hwc]
      exact addWeights_le _ _ (by have := hwlt n1; omega) (by have := hwlt n2; omega)
    have hpar : ∀ x, ((p.set! n1 (N + 1)).set! n2 (N + 1))[x]! =
        if x = n1 ∨ x = n2 then N + 1 else p[x]! :=
      fun x => parent_get p n1 n2 (N + 1) x (by have := hr1.2.1; rw [hinv.psize]; omega)
        (by have := hr2.2.1; rw [hinv.psize]; omega)
    have hwx : ∀ x, (w.set! (N + 1) wc)[x]! = if x = N + 1 then wc else w[x]! := by
      intro x
      rw [getElem!_set!]
      by_cases hx : x = N + 1
      · rw [ite_of_true ⟨hx.symm, by omega⟩, ite_of_true hx]
      · rw [ite_of_false (fun h => hx h.1.symm), ite_of_false hx]
    obtain ⟨hrs', hsum12⟩ := rootSum_step α T w (w.set! (N + 1) wc) N p
      ((p.set! n1 (N + 1)).set! n2 (N + 1)) n1 n2 wc hsum (by omega) hr1 hr2 hne hwcle hwx hpar
      hpc
  · intro j
    rw [hwx j]
    split
    · have : wc / 256 ≤ T + α - 1 := by omega
      have : wc < 256 * (T + α) := by omega
      omega
    · exact hwlt j
  · exact hrs'

/-- The new weight of a merge stays below `2 ^ 31`: the weights of `mergeStep`. -/
theorem mi_wlt {α T : Nat} {w0 : Array Nat} {b : MState} (h : MI α T w0 b) (hn : 1 < b.2.2.1) :
    ∀ j : Nat, (mergeStep b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2).1[j]! < 2 ^ 31 :=
  (mi_step h hn).wlt

/-- `MI` holds through the Oracle's merge loop, which ends with at most one root. -/
theorem mi_loop {α T : Nat} {w0 : Array Nat} (b : MState) (h : MI α T w0 b) :
    MI α T w0 (forIn (m := Id) Lean.Loop.mk b mergeBody) ∧
      (forIn (m := Id) Lean.Loop.mk b mergeBody).2.2.1 ≤ 1 := by
  refine forIn_loop_rel (fun s => MI α T w0 s) (fun _ r => MI α T w0 r ∧ r.2.2.1 ≤ 1)
    (fun s => s.2.2.1) mergeBody ?_ ?_ b h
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
      refine ⟨mi_step hb hgt, ?_, fun r hr => hr⟩
      rw [mergeStep_nHeap]
      omega
    · rw [ite_of_false hgt] at hv
      cases hv

theorem mloop_yield (b : MState) (hn : 1 < b.2.2.1) :
    forIn (m := Id) Lean.Loop.mk b mergeBody =
      forIn (m := Id) Lean.Loop.mk (mergeStep b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)
        mergeBody := by
  conv => lhs; rw [forIn_loop_unfold]
  unfold mergeBody
  rw [ite_of_true hn]
  rfl

theorem mloop_done (b : MState) (hn : ¬ 1 < b.2.2.1) :
    forIn (m := Id) Lean.Loop.mk b mergeBody = b := by
  rw [forIn_loop_unfold]
  unfold mergeBody
  rw [ite_of_false hn]
  rfl

/-! ## The weights of the outer loop -/

theorem sum_Icc_shift (f : Nat → Nat) :
    ∀ n, ∑ x ∈ Finset.Icc 1 n, f x = ∑ i ∈ Finset.range n, f (i + 1)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← sum_Icc_shift f n, Finset.sum_Icc_succ_top (by omega)]

/-- At the start of the merge, every leaf is a root: the counts add up to `mu`. -/
theorem rootSum_init (al : Nat) (w len : Array Nat) :
    RootSum al (mu al (w, len)) (w.set! 0 0) al (Array.replicate (al * 2 + 2) 0) := by
  unfold RootSum mu
  have hf : (Finset.Icc 1 al).filter (fun x => (Array.replicate (al * 2 + 2) 0)[x]! = 0) =
      Finset.Icc 1 al := by
    apply Finset.filter_true_of_mem
    intro x _
    rw [getElem!_replicate]
    split <;> rfl
  rw [hf, Nat.sub_self, Nat.add_zero, sum_Icc_shift]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [getElem!_set!, ite_of_false (by omega), Nat.shiftRight_eq_div_pow]

/-- The flattened weights stay below `2 ^ 31`. -/
theorem flatten_lt (w : Array Nat) (al : Nat) (hwb : ∀ j : Nat, w[j]! < 2 ^ 31) :
    ∀ j : Nat, (flatten w al)[j]! < 2 ^ 31 := by
  intro j
  rw [flatten_eq, (flatten_fold w al).2 j]
  split
  · have := hwb j
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  · exact hwb j

theorem initStep_get (F w : Array Nat) (k j : Nat) (hk : k + 1 < w.size) :
    (initStep F w k)[j]! =
      if j = k + 1 then (if F[k]! = 0 then 1 else F[k]!) * 256 else w[j]! := by
  unfold initStep
  rw [getElem!_set!]
  by_cases hj : j = k + 1
  · have hc : k + 1 = j ∧ k + 1 < w.size := ⟨hj.symm, hk⟩
    rw [ite_of_true hc, ite_of_true hj]
    by_cases hz : F[k]! = 0 <;> simp [hz, Nat.shiftLeft_eq]
  · have hc : ¬ (k + 1 = j ∧ k + 1 < w.size) := fun h => hj h.1.symm
    rw [ite_of_false hc, ite_of_false hj]

theorem foldl_range'_succ {β : Type} (f : β → Nat → β) (b : β) (s k : Nat) :
    (List.range' s (k + 1)).foldl f b = f ((List.range' s k).foldl f b) (s + k) := by
  rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]

/-- The weights `huffman.c:79-80` sets: leaf `j` has `max (freq[j-1], 1) * 256`. -/
theorem initWeight_get (F : Array Nat) (j : Nat) :
    (initWeight F)[j]! =
      if 1 ≤ j ∧ j ≤ F.size then (if F[j - 1]! = 0 then 1 else F[j - 1]!) * 256 else 0 := by
  rw [initWeight_eq]
  suffices h : ∀ k ≤ F.size,
      ((List.range' 0 k).foldl (initStep F) (Array.replicate (F.size * 2 + 2) 0))[j]! =
        if 1 ≤ j ∧ j ≤ k then (if F[j - 1]! = 0 then 1 else F[j - 1]!) * 256 else 0 from
    h F.size le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range'_zero, List.foldl_nil]
    rw [getElem!_replicate]
    have hc : ¬ (1 ≤ j ∧ j ≤ 0) := by omega
    rw [ite_of_false hc]
    split <;> rfl
  | succ k ih =>
    intro hk
    rw [foldl_range'_succ, Nat.zero_add]
    have hsz := (initWeight_fold F k (by omega)).1
    rw [initStep_get F _ k j (by omega), ih (by omega)]
    by_cases hj : j = k + 1
    · subst hj
      have hc : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := ⟨by omega, le_rfl⟩
      rw [ite_of_true (rfl : k + 1 = k + 1), ite_of_true hc, Nat.add_sub_cancel]
    · rw [ite_of_false hj]
      by_cases h1 : 1 ≤ j ∧ j ≤ k
      · have h1' : 1 ≤ j ∧ j ≤ k + 1 := ⟨h1.1, by omega⟩
        rw [ite_of_true h1, ite_of_true h1']
      · have h1' : ¬ (1 ≤ j ∧ j ≤ k + 1) := by omega
        rw [ite_of_false h1, ite_of_false h1']

theorem freq_le_sum (F : Array Nat) {i : Nat} (hi : i < F.size) :
    F[i]! ≤ ∑ k ∈ Finset.range F.size, F[k]! :=
  Finset.single_le_sum (f := fun k => F[k]!) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

/-- The Oracle's measure at the start: the counts, each at least 1. -/
theorem mu_init_le (F : Array Nat) :
    mu F.size (initWeight F, Array.replicate F.size 0) ≤
      ∑ i ∈ Finset.range F.size, F[i]! + F.size := by
  unfold mu
  calc ∑ i ∈ Finset.range F.size, ((initWeight F, Array.replicate F.size 0).1[i + 1]! >>> 8)
      ≤ ∑ i ∈ Finset.range F.size, (F[i]! + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        simp only
        rw [initWeight_get, ite_of_true ⟨by omega, by omega⟩, Nat.add_sub_cancel,
          Nat.shiftRight_eq_div_pow]
        split <;> omega
    _ = ∑ i ∈ Finset.range F.size, F[i]! + F.size := by
        rw [Finset.sum_add_distrib]; simp

theorem initWeight_lt (F : Array Nat) (hsum : ∑ i ∈ Finset.range F.size, F[i]! ≤ 2 ^ 22) :
    ∀ j : Nat, (initWeight F)[j]! < 2 ^ 31 := by
  intro j
  rw [initWeight_get]
  split
  · rename_i hj
    have := freq_le_sum F (i := j - 1) (by omega)
    split <;> omega
  · omega

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
