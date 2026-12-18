module

public import fn.BZ2_hbMakeCodeLengths.Model

/-!
# `BZ2_hbMakeCodeLengths`: the heap of `UPHEAP` and `DOWNHEAP` (`huffman.c:33-59`)

The compressor keeps the roots of the partial Huffman forest in a binary min-heap: `heap[1 ..
nHeap]` holds node numbers ordered by the key `weight[heap[i]]`, the parent of position `i` at
`i / 2`. This module proves, for the model's `upHeap` and `downHeap` (`Model.lean`, the Oracle's
copied), what the merge loop needs:

* `HeapOrd heap weight n`: positions `1 .. n` are in heap order, so position 1 holds the least
  key (`HeapOrd.key_one_le`); `cnt heap n x`: how many of the positions `1 .. n` hold `x`.
* `upHeap_spec`, `push_spec`: `UPHEAP` after a write at the end of a heap gives a heap of the old
  nodes and the new one (`huffman.c:94-95`, `107-109`).
* `downHeap_spec`, `pop_spec`: `heap[1] = heap[nHeap]; nHeap--; DOWNHEAP(1)` gives a heap of the
  other nodes (`huffman.c:101-102`).

The proofs are those of the bzip2 project's `proofs/Bzip2/Proofs/Huffman/Heap/Defs.lean`,
`Up.lean`, `Down.lean` and `Loops.lean` (Lean 4.36 + Mathlib, which this package, without Mathlib,
cannot import), ported to core Lean over the copies in `Model.lean`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

/-! ## Loops (`proofs/.../Huffman/Loops.lean`) -/


/-- Rule for `while` loops in `Id`: `R b r` says that the loop started at `b` may return `r`.
It holds when `R b v` for every step that stops with `v`, and for every step that continues
with `v` such that `P v` holds, a measure decreases, and `R v r` gives `R b r`. -/
theorem forIn_loop_rel {β : Type} (P : β → Prop) (R : β → β → Prop) (μ : β → Nat)
    (f : Unit → β → Id (ForInStep β))
    (hdone : ∀ b v, P b → f () b = .done v → R b v)
    (hyield : ∀ b v, P b → f () b = .yield v → P v ∧ μ v < μ b ∧ ∀ r, R v r → R b r) :
    ∀ b, P b → R b (forIn Lean.Loop.mk b f) := by
  intro b
  induction h : μ b using Nat.strongRecOn generalizing b with
  | _ m ih =>
    intro hb
    rw [forIn_loop_unfold]
    cases hfb : f () b with
    | done v => exact hdone b v hb hfb
    | yield v =>
      obtain ⟨hv, hlt, hR⟩ := hyield b v hb hfb
      exact hR _ (ih (μ v) (h ▸ hlt) v rfl hv)


/-- `if` with a true condition. -/
theorem ite_of_true {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- `if` with a false condition. -/
theorem ite_of_false {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]


/-- `a[n]!` of a replicated array. -/
theorem getElem!_replicate {α : Type} [Inhabited α] (k n : Nat) (v : α) :
    (Array.replicate k v)[n]! = if n < k then v else default := by
  by_cases hn : n < k
  · have hn' : n < (Array.replicate k v).size := by simpa using hn
    rw [getElem!_pos (Array.replicate k v) n hn']
    simp [hn]
  · have hn' : ¬ n < (Array.replicate k v).size := by simpa using hn
    rw [getElem!_neg (Array.replicate k v) n hn']
    simp [hn]

/-! ## Heap order and counts (`Heap/Defs.lean`) -/

/-- The key of heap position `i`: the weight of the node stored there. -/
@[expose] def key (heap weight : Array Nat) (i : Nat) : Nat := weight[heap[i]!]!

/-- Positions `1 .. n` of `heap` are in heap order for the keys given by `weight`: every position
`i` with `2 ≤ i ≤ n` has a key at least that of its parent `i / 2`. -/
@[expose] def HeapOrd (heap weight : Array Nat) (n : Nat) : Prop :=
  ∀ i, 2 ≤ i → i ≤ n → key heap weight (i / 2) ≤ key heap weight i

/-- The number of the positions `1 .. n` of `heap` that hold the node `x`. -/
@[expose] def cnt (heap : Array Nat) (n x : Nat) : Nat :=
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

/-! ## `UPHEAP` (`Heap/Up.lean`) -/


/-- `upHeap` is the loop `upBody` started at the heap and `z`, followed by the write of the
carried node into the last hole (`huffman.c:36-41`). -/
theorem upHeap_eq' (heap weight : Array Nat) (z : Nat) :
    upHeap heap weight z =
      (forIn Lean.Loop.mk ((heap, z) : Array Nat × Nat)
        (fun _ b => upBody weight heap[z]! b)).1.set!
        (forIn Lean.Loop.mk ((heap, z) : Array Nat × Nat)
        (fun _ b => upBody weight heap[z]! b)).2 heap[z]! := by
  unfold upHeap upBody
  rfl

/-- The invariant of the loop of `upHeap` started on `heap₀` at position `z` with the carried
node `tmp`: the loop is in the state `H` and `zz`. The hole `zz` is a position of the heap
(`1 ≤ zz ≤ z`); `H` has the size and the entry 0 of `heap₀`; writing `tmp` into the hole gives
back the nodes of `heap₀`, with the same multiplicities; a position that is neither the hole nor
a child of the hole is at least its parent; a child of the hole is at least `tmp`, and at least
the parent of the hole. -/
@[expose] def UpInv (heap₀ weight : Array Nat) (z tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  1 ≤ zz ∧ zz ≤ z ∧ H.size = heap₀.size ∧ H[0]! = heap₀[0]! ∧
  (∀ x, cnt (H.set! zz tmp) z x = cnt heap₀ z x) ∧
  (∀ i, 2 ≤ i → i ≤ z → i ≠ zz → i / 2 ≠ zz → key H weight (i / 2) ≤ key H weight i) ∧
  (∀ i, 2 ≤ i → i ≤ z → i / 2 = zz → weight[tmp]! ≤ key H weight i) ∧
  (2 ≤ zz → ∀ c, 2 ≤ c → c ≤ z → c / 2 = zz → key H weight (zz / 2) ≤ key H weight c)

/-- The key of a position after one write: the written node's weight at the written position. -/
theorem key_set!_up (H weight : Array Nat) (zz v i : Nat) (hz : zz < H.size) :
    key (H.set! zz v) weight i = if zz = i then weight[v]! else key H weight i := by
  unfold key
  rw [getElem!_set!]
  by_cases h : zz = i
  · have hc : zz = i ∧ zz < H.size := ⟨h, hz⟩
    rw [ite_of_true hc, ite_of_true h]
  · rw [ite_of_false (fun h' => h h'.1), ite_of_false h]

/-- `cnt_set!` for a write at a position inside the counted range. -/
theorem cnt_set!_mem (a : Array Nat) (n i v x : Nat) (hi : i < a.size) (h1 : 1 ≤ i)
    (hn : i ≤ n) :
    cnt (a.set! i v) n x + (if a[i]! = x then 1 else 0) =
      cnt a n x + (if v = x then 1 else 0) := by
  have h := cnt_set! a n i v x hi
  have e1 : (1 ≤ i ∧ i ≤ n ∧ a[i]! = x) ↔ a[i]! = x := by omega
  have e2 : (1 ≤ i ∧ i ≤ n ∧ v = x) ↔ v = x := by omega
  simp only [e1, e2] at h
  exact h

/-- The invariant holds when the loop starts: the hole is `z` and `tmp = heap₀[z]`. -/
theorem up_init (heap weight : Array Nat) (z : Nat) (hz : 1 ≤ z) (hzs : z < heap.size)
    (hord : HeapOrd heap weight (z - 1)) : UpInv heap weight z heap[z]! heap z := by
  have hset : ∀ i : Nat, (heap.set! z heap[z]!)[i]! = heap[i]! := by
    intro i
    rw [getElem!_set!]
    by_cases h : z = i
    · have hc : z = i ∧ z < heap.size := ⟨h, hzs⟩
      rw [ite_of_true hc, h]
    · rw [ite_of_false (fun h' => h h'.1)]
  refine ⟨hz, Nat.le_refl z, rfl, rfl,
    fun x => cnt_congr (a := heap.set! z heap[z]!) (b := heap) (n := z) (fun i _ _ => hset i) x,
    ?_, ?_, ?_⟩
  · intro i hi2 hiz hne _
    exact hord i hi2 (by omega)
  · intro i _ hiz hi
    omega
  · intro _ c _ hcz hc
    omega

/-- One pass of the loop keeps the invariant: the node at the parent moves into the hole. -/
theorem up_step (heap₀ weight : Array Nat) (z tmp : Nat) (hz : z < heap₀.size)
    (H : Array Nat) (zz : Nat) (hinv : UpInv heap₀ weight z tmp H zz) (hzz : 2 ≤ zz)
    (hlt : weight[tmp]! < weight[H[zz / 2]!]!) :
    UpInv heap₀ weight z tmp (H.set! zz H[zz / 2]!) (zz / 2) := by
  obtain ⟨h1, h2, hsz, h0, hcnt, hA, hB, hC⟩ := hinv
  have hzH : zz < H.size := by omega
  have hkH : ∀ j, key (H.set! zz H[zz / 2]!) weight j =
      if zz = j then key H weight (zz / 2) else key H weight j :=
    fun j => key_set!_up H weight zz H[zz / 2]! j hzH
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Array.size_set!]
    exact hsz
  · rw [getElem!_set!, ite_of_false (fun h => by omega)]
    exact h0
  · intro x
    have hBp : (H.set! zz H[zz / 2]!)[zz / 2]! = H[zz / 2]! := by
      rw [getElem!_set!, ite_of_false (fun h => by omega)]
    have hBs : zz / 2 < (H.set! zz H[zz / 2]!).size := by
      rw [Array.size_set!]
      omega
    have e1 := cnt_set!_mem H z zz tmp x hzH (by omega) h2
    have e2 := cnt_set!_mem H z zz H[zz / 2]! x hzH (by omega) h2
    have e3 := cnt_set!_mem (H.set! zz H[zz / 2]!) z (zz / 2) tmp x hBs (by omega) (by omega)
    rw [hBp] at e3
    have := hcnt x
    omega
  · intro i hi2 hiz hip hip2
    rw [hkH (i / 2), hkH i, ite_of_false (show ¬ zz = i by omega)]
    by_cases hc : zz = i / 2
    · rw [ite_of_true hc]
      exact hC (by omega) i hi2 hiz hc.symm
    · rw [ite_of_false hc]
      exact hA i hi2 hiz (by omega) (fun h => hc h.symm)
  · intro i hi2 hiz hip
    rw [hkH i]
    by_cases hc : zz = i
    · rw [ite_of_true hc]
      exact Nat.le_of_lt hlt
    · rw [ite_of_false hc]
      have h3 := hA i hi2 hiz (fun h => hc h.symm) (by omega)
      rw [hip] at h3
      exact Nat.le_trans (Nat.le_of_lt hlt) h3
  · intro hp c hc2 hcz hcp
    rw [hkH (zz / 2 / 2), hkH c, ite_of_false (show ¬ zz = zz / 2 / 2 by omega)]
    have h3 := hA (zz / 2) hp (by omega) (by omega) (by omega)
    by_cases hc : zz = c
    · rw [ite_of_true hc]
      exact h3
    · rw [ite_of_false hc]
      have h4 := hA c hc2 hcz (fun h => hc h.symm) (by omega)
      rw [hcp] at h4
      exact Nat.le_trans h3 h4

/-- When the loop ends, writing the carried node into the hole gives a heap. -/
theorem up_final (heap₀ weight : Array Nat) (z tmp : Nat) (hz : z < heap₀.size)
    (H : Array Nat) (zz : Nat) (hinv : UpInv heap₀ weight z tmp H zz)
    (hex : ¬ weight[tmp]! < weight[H[zz / 2]!]!) :
    (H.set! zz tmp).size = heap₀.size ∧ HeapOrd (H.set! zz tmp) weight z ∧
    (∀ x, cnt (H.set! zz tmp) z x = cnt heap₀ z x) ∧ (H.set! zz tmp)[0]! = heap₀[0]! := by
  obtain ⟨h1, h2, hsz, h0, hcnt, hA, hB, _⟩ := hinv
  have hzH : zz < H.size := by omega
  refine ⟨by rw [Array.size_set!]; exact hsz, ?_, hcnt, ?_⟩
  · intro i hi2 hiz
    rw [key_set!_up H weight zz tmp (i / 2) hzH, key_set!_up H weight zz tmp i hzH]
    by_cases hc : zz = i
    · subst hc
      rw [ite_of_false (show ¬ zz = zz / 2 by omega), ite_of_true rfl]
      exact Nat.le_of_not_lt hex
    · rw [ite_of_false hc]
      by_cases hd : zz = i / 2
      · rw [ite_of_true hd]
        exact hB i hi2 hiz hd.symm
      · rw [ite_of_false hd]
        exact hA i hi2 hiz (fun h => hc h.symm) (fun h => hd h.symm)
  · rw [getElem!_set!, ite_of_false (fun h => by omega)]
    exact h0

/-- `upHeap` keeps the first `z` positions a heap, with the same nodes, and the array's size and
entry 0, when the first `z - 1` positions are a heap and the sentinel is in place
(`huffman.c:33-42`). -/
theorem upHeap_spec (heap weight : Array Nat) (z : Nat) (hz : 1 ≤ z) (hzs : z < heap.size)
    (hsent : weight[heap[0]!]! = 0) (hord : HeapOrd heap weight (z - 1)) :
    (upHeap heap weight z).size = heap.size ∧
    HeapOrd (upHeap heap weight z) weight z ∧
    (∀ x, cnt (upHeap heap weight z) z x = cnt heap z x) ∧
    (upHeap heap weight z)[0]! = heap[0]! := by
  rw [upHeap_eq']
  have key := forIn_loop_rel (β := Array Nat × Nat)
    (fun b => UpInv heap weight z heap[z]! b.1 b.2)
    (fun _ r => UpInv heap weight z heap[z]! r.1 r.2 ∧
      ¬ weight[heap[z]!]! < weight[r.1[r.2 / 2]!]!)
    (fun b => b.2) (fun _ b => upBody weight heap[z]! b) ?_ ?_ (heap, z)
    (up_init heap weight z hz hzs hord)
  · exact up_final heap weight z heap[z]! hzs _ _ key.1 key.2
  · intro b v hb h
    unfold upBody at h
    split at h
    · cases h
    · rename_i hn
      have hv : b = v := by cases h; rfl
      subst hv
      exact ⟨hb, hn⟩
  · intro b v hb h
    unfold upBody at h
    split at h
    · rename_i hlt
      have hv : v = (b.1.set! b.2 b.1[b.2 / 2]!, b.2 / 2) := by
        injection h with h
        exact h.symm
      have hz2 : 2 ≤ b.2 := by
        refine Classical.byContradiction fun hcon => ?_
        have h1 : b.2 = 1 := by have := hb.1; omega
        rw [h1, show 1 / 2 = 0 by decide, hb.2.2.2.1, hsent] at hlt
        exact Nat.not_lt_zero _ hlt
      subst hv
      exact ⟨up_step heap weight z heap[z]! hzs b.1 b.2 hb hz2 hlt, by
        show b.2 / 2 < b.2
        omega, fun r hr => hr⟩
    · cases h

/-- Adding a node at the position after the last one of a heap and lifting it keeps a heap, whose
nodes are the old ones and the new one (`huffman.c:107-109`). -/
theorem push_spec (heap weight : Array Nat) (n v : Nat) (hn : n + 1 < heap.size)
    (hsent : weight[heap[0]!]! = 0) (hord : HeapOrd heap weight n) :
    (upHeap (heap.set! (n + 1) v) weight (n + 1)).size = heap.size ∧
    HeapOrd (upHeap (heap.set! (n + 1) v) weight (n + 1)) weight (n + 1) ∧
    (∀ x, cnt (upHeap (heap.set! (n + 1) v) weight (n + 1)) (n + 1) x =
      cnt heap n x + (if v = x then 1 else 0)) ∧
    (upHeap (heap.set! (n + 1) v) weight (n + 1))[0]! = heap[0]! := by
  have hsz : (heap.set! (n + 1) v).size = heap.size := Array.size_set! ..
  have h0 : (heap.set! (n + 1) v)[0]! = heap[0]! := by
    rw [getElem!_set!, ite_of_false (fun h => by omega)]
  have hsame : ∀ i, i ≤ n → (heap.set! (n + 1) v)[i]! = heap[i]! := by
    intro i hi
    rw [getElem!_set!, ite_of_false (fun h => by omega)]
  have hord' : HeapOrd (heap.set! (n + 1) v) weight (n + 1 - 1) := by
    intro i hi2 hin
    unfold key
    rw [hsame i (by omega), hsame (i / 2) (by omega)]
    exact hord i hi2 (by omega)
  obtain ⟨s1, s2, s3, s4⟩ := upHeap_spec (heap.set! (n + 1) v) weight (n + 1) (by omega)
    (by omega) (by rw [h0]; exact hsent) hord'
  refine ⟨by rw [s1]; exact hsz, s2, fun x => ?_, by rw [s4]; exact h0⟩
  rw [s3 x, cnt_succ, cnt_congr (fun i _ hi => hsame i (by omega)) x, getElem!_set!,
    ite_of_true (show n + 1 = n + 1 ∧ n + 1 < heap.size from ⟨rfl, hn⟩)]

/-! ## `DOWNHEAP` (`Heap/Down.lean`) -/


/-- `downHeap` is the loop `step` followed by putting `tmp` where the loop stopped. -/
theorem downHeap_eq' (heap weight : Array Nat) (n z : Nat) :
    downHeap heap weight n z =
      (forIn Lean.Loop.mk (heap, z) (downStep weight n heap[z]!)).fst.set!
        (forIn Lean.Loop.mk (heap, z) (downStep weight n heap[z]!)).snd heap[z]! := by
  unfold downHeap downStep
  rfl



theorem minChild_spec (heap weight : Array Nat) (n zz : Nat) (h : zz * 2 ≤ n) :
    minChild heap weight n zz / 2 = zz ∧ zz * 2 ≤ minChild heap weight n zz ∧
    minChild heap weight n zz ≤ n ∧
    ∀ c, c / 2 = zz → c ≤ n → weight[heap[minChild heap weight n zz]!]! ≤ weight[heap[c]!]! := by
  unfold minChild
  by_cases hc : zz * 2 < n ∧ weight[heap[zz * 2 + 1]!]! < weight[heap[zz * 2]!]!
  · rw [ite_of_true hc]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro c hc1 hc2
    have hcc : c = zz * 2 ∨ c = zz * 2 + 1 := by omega
    rcases hcc with rfl | rfl
    · exact Nat.le_of_lt hc.2
    · exact Nat.le_refl _
  · rw [ite_of_false hc]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro c hc1 hc2
    have hcc : c = zz * 2 ∨ c = zz * 2 + 1 := by omega
    rcases hcc with rfl | rfl
    · exact Nat.le_refl _
    · have h' : zz * 2 < n := by omega
      have h'' : ¬ weight[heap[zz * 2 + 1]!]! < weight[heap[zz * 2]!]! := fun hh => hc ⟨h', hh⟩
      omega

/-- The key at a position after a write. -/
theorem key_set! (a weight : Array Nat) (i v p : Nat) :
    key (a.set! i v) weight p = if i = p ∧ i < a.size then weight[v]! else key a weight p := by
  unfold key
  rw [getElem!_set!]
  by_cases h : i = p ∧ i < a.size
  · rw [ite_of_true h, ite_of_true h]
  · rw [ite_of_false h, ite_of_false h]

/-- The key at a position after a write inside the array. -/
theorem key_set!_eq (a weight : Array Nat) (i v p : Nat) (hi : i < a.size) :
    key (a.set! i v) weight p = if p = i then weight[v]! else key a weight p := by
  rw [key_set!]
  by_cases h : p = i
  · have hc : i = p ∧ i < a.size := ⟨h.symm, hi⟩
    rw [ite_of_true hc, ite_of_true h]
  · have hc : ¬ (i = p ∧ i < a.size) := fun hh => h hh.1.symm
    rw [ite_of_false hc, ite_of_false h]

/-- The invariant of the loop of `downHeap` on the state `(H, zz)`, for the start `heap₀`, the
value `tmp = heap₀[1]` being sifted down and `n = nHeap`. With the hole `zz` holding `tmp`
(`A = H.set! zz tmp`): the array keeps its size and sentinel and the nodes of `heap₀`; every
position of `1 .. n` is at least its parent, except the children of the hole; and the parent of
the hole is at most its children. -/
@[expose] def DInv (heap₀ weight : Array Nat) (n tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  1 ≤ zz ∧ H.size = heap₀.size ∧ H[0]! = heap₀[0]! ∧
  (∀ x, cnt (H.set! zz tmp) n x = cnt heap₀ n x) ∧
  (∀ i, 2 ≤ i → i ≤ n → i / 2 ≠ zz →
    key (H.set! zz tmp) weight (i / 2) ≤ key (H.set! zz tmp) weight i) ∧
  (2 ≤ zz → ∀ c, c / 2 = zz → c ≤ n →
    key (H.set! zz tmp) weight (zz / 2) ≤ key (H.set! zz tmp) weight c)

/-- The loop has stopped at `zz`: no child of `zz` has a key below that of `tmp`. -/
@[expose] def DExit (weight : Array Nat) (n tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  ∀ c, c / 2 = zz → c ≤ n → weight[tmp]! ≤ weight[H[c]!]!

theorem dinv_init (heap₀ weight : Array Nat) (n : Nat) (hn : n < heap₀.size)
    (hord : ∀ i, 4 ≤ i → i ≤ n → key heap₀ weight (i / 2) ≤ key heap₀ weight i) :
    DInv heap₀ weight n heap₀[1]! heap₀ 1 := by
  refine ⟨Nat.le_refl 1, rfl, rfl, ?_, ?_, ?_⟩
  · intro x
    by_cases hn0 : n = 0
    · subst hn0
      rw [cnt_zero, cnt_zero]
    · have h := cnt_set! heap₀ n 1 heap₀[1]! x (by omega)
      omega
  · intro i h2 hi hne
    have hi4 : 4 ≤ i := by omega
    rw [key_set!_eq _ _ _ _ _ (by omega), key_set!_eq _ _ _ _ _ (by omega),
      ite_of_false hne, ite_of_false (by omega)]
    exact hord i hi4 hi
  · intro h
    omega

/-- Exchanging the contents of two positions of `1 .. n` leaves the counts alone: the array
below is `heap.set! zz tmp` with position `zz` holding `heap[y]` and position `y` holding `tmp`. -/
theorem cnt_swap (H : Array Nat) (n zz y tmp x : Nat) (hzy : zz ≠ y) (hz1 : 1 ≤ zz)
    (hzn : zz ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) (hzs : zz < H.size) (hys : y < H.size) :
    cnt ((H.set! zz H[y]!).set! y tmp) n x = cnt (H.set! zz tmp) n x := by
  have h1 := cnt_set! (H.set! zz H[y]!) n y tmp x (by rw [Array.size_set!]; exact hys)
  have h2 := cnt_set! H n zz H[y]! x hzs
  have h3 := cnt_set! H n zz tmp x hzs
  have e : (H.set! zz H[y]!)[y]! = H[y]! := by
    rw [getElem!_set!]
    exact ite_of_false (fun hh => hzy hh.1) _ _
  rw [e] at h1
  have c1 : (1 ≤ y ∧ y ≤ n ∧ H[y]! = x) ↔ H[y]! = x := by omega
  have c2 : (1 ≤ y ∧ y ≤ n ∧ tmp = x) ↔ tmp = x := by omega
  have c3 : (1 ≤ zz ∧ zz ≤ n ∧ H[zz]! = x) ↔ H[zz]! = x := by omega
  have c4 : (1 ≤ zz ∧ zz ≤ n ∧ H[y]! = x) ↔ H[y]! = x := by omega
  have c5 : (1 ≤ zz ∧ zz ≤ n ∧ tmp = x) ↔ tmp = x := by omega
  simp only [c1, c2, c3, c4, c5] at h1 h2 h3
  omega

/-- One pass of the loop that continues keeps the invariant: the smaller child `y` of the hole
`zz` moves up into it, `y` becomes the hole. -/
theorem dinv_step (heap₀ weight : Array Nat) (n tmp : Nat) (hn : n < heap₀.size)
    (H : Array Nat) (zz y : Nat) (hI : DInv heap₀ weight n tmp H zz)
    (hy1 : y / 2 = zz) (hy2 : y ≤ n)
    (hmin : ∀ c, c / 2 = zz → c ≤ n → weight[H[y]!]! ≤ weight[H[c]!]!)
    (hle : weight[H[y]!]! ≤ weight[tmp]!) :
    DInv heap₀ weight n tmp (H.set! zz H[y]!) y := by
  obtain ⟨hz1, hsz, h0, hcnt, hinv1, hinv3⟩ := hI
  have hzy : zz < y := by omega
  have hzs : zz < H.size := by omega
  have hys : y < H.size := by omega
  have hys' : y < (H.set! zz H[y]!).size := by rw [Array.size_set!]; exact hys
  have kAo : ∀ p, p ≠ zz → key (H.set! zz tmp) weight p = key H weight p := by
    intro p hp
    rw [key_set!_eq _ _ _ _ _ hzs, ite_of_false hp]
  have kBy : key ((H.set! zz H[y]!).set! y tmp) weight y = weight[tmp]! := by
    have hyy : y = y := rfl
    rw [key_set!_eq _ _ _ _ _ hys', ite_of_true hyy]
  have kBz : key ((H.set! zz H[y]!).set! y tmp) weight zz = weight[H[y]!]! := by
    have hzz : zz = zz := rfl
    rw [key_set!_eq _ _ _ _ _ hys', ite_of_false (by omega), key_set!_eq _ _ _ _ _ hzs,
      ite_of_true hzz]
  have kBo : ∀ p, p ≠ y → p ≠ zz →
      key ((H.set! zz H[y]!).set! y tmp) weight p = key H weight p := by
    intro p hpy hpz
    rw [key_set!_eq _ _ _ _ _ hys', ite_of_false hpy, key_set!_eq _ _ _ _ _ hzs,
      ite_of_false hpz]
  refine ⟨by omega, by rw [Array.size_set!]; exact hsz, ?_, ?_, ?_, ?_⟩
  · rw [getElem!_set!, ite_of_false (by omega)]
    exact h0
  · intro x
    rw [cnt_swap H n zz y tmp x (by omega) hz1 (by omega) (by omega) hy2 hzs hys]
    exact hcnt x
  · intro i hi2 hin hne
    by_cases hiy : i = y
    · have e1 : i / 2 = zz := by rw [hiy]; exact hy1
      rw [e1, kBz, hiy, kBy]
      exact hle
    · by_cases hiz : i / 2 = zz
      · have hizz : i ≠ zz := by omega
        rw [hiz, kBz, kBo i hiy hizz]
        exact hmin i hiz hin
      · by_cases hizz : i = zz
        · have hz2 : 2 ≤ zz := by omega
          have h3 := hinv3 hz2 y hy1 hy2
          rw [kAo (zz / 2) (by omega), kAo y (by omega)] at h3
          rw [hizz, kBz, kBo (zz / 2) (by omega) (by omega)]
          exact h3
        · have h1 := hinv1 i hi2 hin hiz
          rw [kAo (i / 2) hiz, kAo i hizz] at h1
          rw [kBo (i / 2) hne hiz, kBo i hiy hizz]
          exact h1
  · intro _ c hc1 hc2
    have hcy : c ≠ y := by omega
    have hcz : c ≠ zz := by omega
    have h1 := hinv1 c (by omega) hc2 (by omega)
    rw [kAo (c / 2) (by omega), kAo c hcz] at h1
    rw [hy1, kBz, kBo c hcy hcz]
    rw [hc1] at h1
    exact h1

/-- The loop of `downHeap`, started at the root, ends in a state that satisfies the invariant and
in which no child of the hole has a key below that of `tmp`. -/
theorem down_loop_spec (heap₀ weight : Array Nat) (n : Nat) (hn : n < heap₀.size)
    (hord : ∀ i, 4 ≤ i → i ≤ n → key heap₀ weight (i / 2) ≤ key heap₀ weight i) :
    DInv heap₀ weight n heap₀[1]! (forIn Lean.Loop.mk (heap₀, 1) (downStep weight n heap₀[1]!)).1
        (forIn Lean.Loop.mk (heap₀, 1) (downStep weight n heap₀[1]!)).2 ∧
      DExit weight n heap₀[1]! (forIn Lean.Loop.mk (heap₀, 1) (downStep weight n heap₀[1]!)).1
        (forIn Lean.Loop.mk (heap₀, 1) (downStep weight n heap₀[1]!)).2 := by
  refine forIn_loop_rel (fun s => DInv heap₀ weight n heap₀[1]! s.1 s.2)
    (fun _ r => DInv heap₀ weight n heap₀[1]! r.1 r.2 ∧ DExit weight n heap₀[1]! r.1 r.2)
    (fun s => n + 1 - s.2) (downStep weight n heap₀[1]!) ?_ ?_ (heap₀, 1)
    (dinv_init heap₀ weight n hn hord)
  · intro b v hb hf
    rw [downStep_eq] at hf
    by_cases h1 : b.2 * 2 > n
    · rw [ite_of_true h1] at hf
      have hv : b = v := ForInStep.done.inj hf
      subst hv
      refine ⟨hb, ?_⟩
      intro c hc1 hc2
      omega
    · rw [ite_of_false h1] at hf
      by_cases h2 : weight[heap₀[1]!]! < weight[b.1[minChild b.1 weight n b.2]!]!
      · rw [ite_of_true h2] at hf
        have hv : b = v := ForInStep.done.inj hf
        subst hv
        refine ⟨hb, ?_⟩
        obtain ⟨_, _, _, hm⟩ := minChild_spec b.1 weight n b.2 (by omega)
        intro c hc1 hc2
        have := hm c hc1 hc2
        omega
      · rw [ite_of_false h2] at hf
        cases hf
  · intro b v hb hf
    rw [downStep_eq] at hf
    by_cases h1 : b.2 * 2 > n
    · rw [ite_of_true h1] at hf
      cases hf
    · rw [ite_of_false h1] at hf
      by_cases h2 : weight[heap₀[1]!]! < weight[b.1[minChild b.1 weight n b.2]!]!
      · rw [ite_of_true h2] at hf
        cases hf
      · rw [ite_of_false h2] at hf
        have hv : (b.1.set! b.2 b.1[minChild b.1 weight n b.2]!, minChild b.1 weight n b.2) = v :=
          ForInStep.yield.inj hf
        subst hv
        obtain ⟨hm1, hm2, hm3, hm4⟩ := minChild_spec b.1 weight n b.2 (by omega)
        have hb1 : 1 ≤ b.2 := hb.1
        refine ⟨?_, ?_, fun r hr => hr⟩
        · exact dinv_step heap₀ weight n heap₀[1]! hn b.1 b.2 (minChild b.1 weight n b.2) hb hm1
            hm3 hm4 (by omega)
        · show n + 1 - minChild b.1 weight n b.2 < n + 1 - b.2
          omega

/-- `downHeap` from the root, on a heap whose only broken pairs are the two below the root, makes
a heap of the same nodes (`huffman.c:44-59`). -/
theorem downHeap_spec (heap weight : Array Nat) (n : Nat) (hn : n < heap.size)
    (hord : ∀ i, 4 ≤ i → i ≤ n → key heap weight (i / 2) ≤ key heap weight i) :
    (downHeap heap weight n 1).size = heap.size ∧
    HeapOrd (downHeap heap weight n 1) weight n ∧
    (∀ x, cnt (downHeap heap weight n 1) n x = cnt heap n x) ∧
    (downHeap heap weight n 1)[0]! = heap[0]! := by
  obtain ⟨⟨hz1, hsz, h0, hcnt, hinv1, _⟩, hE⟩ := down_loop_spec heap weight n hn hord
  rw [downHeap_eq']
  generalize forIn Lean.Loop.mk (heap, 1) (downStep weight n heap[1]!) = r at hsz h0 hcnt hinv1 hE hz1 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Array.size_set!]
    exact hsz
  · intro i hi2 hin
    by_cases hiz : i / 2 = r.2
    · have hzs : r.2 < r.1.size := by omega
      have hzz : r.2 = r.2 := rfl
      rw [hiz, key_set!_eq _ _ _ _ _ hzs, ite_of_true hzz, key_set!_eq _ _ _ _ _ hzs,
        ite_of_false (by omega)]
      exact hE i hiz hin
    · exact hinv1 i hi2 hin hiz
  · intro x
    exact hcnt x
  · rw [getElem!_set!, ite_of_false (by omega)]
    exact h0

/-- Taking the root off a heap of `n` entries: the last entry goes to the root and is sifted down
within the first `n - 1` positions (`huffman.c:101-102`: `heap[1] = heap[nHeap]; nHeap--;
DOWNHEAP(1)`). The result is a heap of the other `n - 1` nodes, the count of the root's node one
less. -/
theorem pop_spec (heap weight : Array Nat) (n : Nat) (hn1 : 1 ≤ n) (hn : n < heap.size)
    (hord : HeapOrd heap weight n) :
    (downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1).size = heap.size ∧
    HeapOrd (downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1) weight (n - 1) ∧
    (∀ x, cnt (downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1) (n - 1) x +
        (if heap[1]! = x then 1 else 0) = cnt heap n x) ∧
    (downHeap (heap.set! 1 heap[n]!) weight (n - 1) 1)[0]! = heap[0]! := by
  have h1s : 1 < heap.size := by omega
  have hsz : (heap.set! 1 heap[n]!).size = heap.size := Array.size_set! ..
  have hord' : ∀ i, 4 ≤ i → i ≤ n - 1 →
      key (heap.set! 1 heap[n]!) weight (i / 2) ≤ key (heap.set! 1 heap[n]!) weight i := by
    intro i hi4 hin
    rw [key_set!_eq _ _ _ _ _ h1s, key_set!_eq _ _ _ _ _ h1s, ite_of_false (by omega),
      ite_of_false (by omega)]
    exact hord i (by omega) (by omega)
  obtain ⟨hs, ho, hc, h0⟩ :=
    downHeap_spec (heap.set! 1 heap[n]!) weight (n - 1) (by omega) hord'
  refine ⟨by rw [hs, hsz], ho, ?_, ?_⟩
  · intro x
    rw [hc x]
    have hset := cnt_set! heap (n - 1) 1 heap[n]! x h1s
    have hsucc := cnt_succ heap (n - 1) x
    have e : n - 1 + 1 = n := by omega
    rw [e] at hsucc
    by_cases h2 : 2 ≤ n
    · have e1 : (1 ≤ 1 ∧ 1 ≤ n - 1 ∧ heap[1]! = x) ↔ heap[1]! = x := by omega
      have e2 : (1 ≤ 1 ∧ 1 ≤ n - 1 ∧ heap[n]! = x) ↔ heap[n]! = x := by omega
      simp only [e1, e2] at hset
      omega
    · have hn1' : n = 1 := by omega
      have e1 : ¬ (1 ≤ 1 ∧ 1 ≤ n - 1 ∧ heap[1]! = x) := by omega
      have e2 : ¬ (1 ≤ 1 ∧ 1 ≤ n - 1 ∧ heap[n]! = x) := by omega
      rw [ite_of_false e1, ite_of_false e2] at hset
      have e3 : heap[n]! = heap[1]! := by rw [hn1']
      rw [e3] at hsucc
      omega
  · rw [h0, getElem!_set!, ite_of_false (by omega)]

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
