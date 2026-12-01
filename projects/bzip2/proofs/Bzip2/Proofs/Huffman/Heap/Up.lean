import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Proofs.Huffman.Heap.Defs
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: `UPHEAP` keeps the heap in order

When a node is added at position `z` of the heap of `BZ2_hbMakeCodeLengths`, `UPHEAP`
(`huffman.c:33-42`) lifts it towards the root: it keeps the node `tmp` aside, and while `tmp` is
lighter than the node at the parent `zz / 2` of the hole `zz`, that node moves down into the hole
and the hole moves up; `tmp` goes into the last hole. The sentinel at position 0 (`weight[0] = 0`,
`huffman.c:87-88`) stops the loop at the root, since no weight is below 0.

`upHeap_spec`: if positions `1 .. z - 1` are a heap (`HeapOrd`) and the sentinel is in place,
then positions `1 .. z` are a heap holding the same nodes with the same multiplicities (`cnt`),
the array keeps its size and its entry 0. `push_spec` is the same for a node written at the
position after the last one, which is how the merge loop adds a node (`huffman.c:107-109`).

The loop is argued with the invariant `UpInv`, stated on the array `H` the loop works on and the
hole `zz`: the array `H` with `tmp` written into the hole is `heap₀` rearranged; every pair of
a position and its parent is in order, except the pair of the hole and its parent and the pairs
of the hole and its children, which are weaker: `tmp` is at most each child of the hole, and the
parent of the hole is at most each child of the hole. That is what lets the node at the parent
move down into the hole.
-/

namespace Bzip2.Proofs.Huffman.Heap.Up

open Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Loops
open private upHeap from Bzip2.Oracle.Compress.Huffman

/-- The body of the `while` loop of `UPHEAP` (`huffman.c:37-40`): the state is the heap and the
position `zz` of the hole. While the carried node `tmp` is lighter than the node at the parent
`zz / 2`, that node moves down into the hole and the hole moves up; otherwise the loop ends. -/
def upBody (weight : Array Nat) (tmp : Nat) (b : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) :=
  if weight[tmp]! < weight[b.1[b.2 / 2]!]! then
    pure (ForInStep.yield (b.1.set! b.2 b.1[b.2 / 2]!, b.2 / 2))
  else pure (ForInStep.done b)

/-- `upHeap` is the loop `upBody` started at the heap and `z`, followed by the write of the
carried node into the last hole (`huffman.c:36-41`). -/
theorem upHeap_eq (heap weight : Array Nat) (z : Nat) :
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
def UpInv (heap₀ weight : Array Nat) (z tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  1 ≤ zz ∧ zz ≤ z ∧ H.size = heap₀.size ∧ H[0]! = heap₀[0]! ∧
  (∀ x, cnt (H.set! zz tmp) z x = cnt heap₀ z x) ∧
  (∀ i, 2 ≤ i → i ≤ z → i ≠ zz → i / 2 ≠ zz → key H weight (i / 2) ≤ key H weight i) ∧
  (∀ i, 2 ≤ i → i ≤ z → i / 2 = zz → weight[tmp]! ≤ key H weight i) ∧
  (2 ≤ zz → ∀ c, 2 ≤ c → c ≤ z → c / 2 = zz → key H weight (zz / 2) ≤ key H weight c)

/-- The key of a position after one write: the written node's weight at the written position. -/
theorem key_set! (H weight : Array Nat) (zz v i : Nat) (hz : zz < H.size) :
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
    fun j => key_set! H weight zz H[zz / 2]! j hzH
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
    rw [key_set! H weight zz tmp (i / 2) hzH, key_set! H weight zz tmp i hzH]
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
  rw [upHeap_eq]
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
        by_contra hcon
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

end Bzip2.Proofs.Huffman.Heap.Up
