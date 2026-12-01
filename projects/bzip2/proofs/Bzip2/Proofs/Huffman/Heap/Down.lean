import Batteries.Tactic.OpenPrivate
import Bzip2.Oracle.Compress.Huffman
import Bzip2.Proofs.Huffman.Heap.Defs
import Bzip2.Proofs.Huffman.Loops

/-!
# Huffman proofs: `downHeap` keeps a heap a heap

`DOWNHEAP(z)` (`huffman.c:44-59`) sifts the value `tmp = heap[z]` down a binary min-heap of
`nHeap` entries: at each pass it takes the child of the hole with the smaller key (the right child
only when strictly smaller, `huffman.c:51-53`) and stops if `tmp` is strictly below it
(`huffman.c:54`); otherwise the child moves up into the hole and becomes the hole
(`huffman.c:55-56`); at the end `tmp` is written into the hole (`huffman.c:58`). The oracle's
`downHeap` is private to its module, so it is reached with `open private`.

* `downHeap_spec`: called from the root on a heap whose only broken pairs are the two below the
  root (every pair `(i, i / 2)` with `i ≥ 4` is in order), the result is in heap order for
  `1 .. n` (`Defs.HeapOrd`), holds the same nodes with the same multiplicities there
  (`Defs.cnt`), and has the same size and sentinel entry `heap[0]`. Nothing is claimed about the
  entries beyond `n`; `n < heap.size` keeps the writes inside the array. `n = 0`, an empty heap,
  is included: the loop stops at once and writes `heap[1]` back to itself.
* `pop_spec`: the use in the merge loop (`huffman.c:101-102`): the last entry is moved to the root
  and the heap is shortened by one (`heap[1] = heap[nHeap]; nHeap--; DOWNHEAP(1)`). A heap of `n`
  entries then gives a heap of `n - 1` entries holding the same nodes except one copy of the
  node that was at the root.

The loop is copied as `step` (`downHeap_eq` checks with `rfl` that the copy is the oracle's loop)
and argued with `Loops.forIn_loop_rel`, the measure `n + 1 - zz` (the hole moves to a child, so it
moves down). The invariant `Inv` says that with the sifted value `tmp` written into the hole
`zz`, every pair `(i, i / 2)` of `1 .. n` is in order except the two pairs under the hole, and the
parent of the hole is at most each child of the hole. When the loop stops, no child of the hole
has a key below `tmp`'s (`Exit`), which repairs the two pairs under the hole.
-/

namespace Bzip2.Proofs.Huffman.Heap.Down

open Bzip2.Proofs.Huffman.Heap.Defs Bzip2.Proofs.Huffman.Loops
open private downHeap from Bzip2.Oracle.Compress.Huffman

/-- One pass of the loop of `downHeap` (`huffman.c:48-57`) on the state `(heap, zz)`, with `tmp`
the value being sifted down: stop when `zz` has no child, or when the key of `tmp` is strictly
below that of the smaller child (`huffman.c:54`); otherwise move the smaller child up into `zz`
and go on from the child's position. -/
def step (weight : Array Nat) (nHeap tmp : Nat) (_ : Unit) (s : Array Nat × Nat) :
    Id (ForInStep (Array Nat × Nat)) := do
  let heap := s.fst
  let zz := s.snd
  let mut yy := zz * 2
  if yy > nHeap then return ForInStep.done (heap, zz)
  if yy < nHeap && weight[heap[yy + 1]!]! < weight[heap[yy]!]! then yy := yy + 1
  if weight[tmp]! < weight[heap[yy]!]! then return ForInStep.done (heap, zz)
  return ForInStep.yield (heap.set! zz heap[yy]!, yy)

/-- `downHeap` is the loop `step` followed by putting `tmp` where the loop stopped. -/
theorem downHeap_eq (heap weight : Array Nat) (n z : Nat) :
    downHeap heap weight n z =
      (forIn Lean.Loop.mk (heap, z) (step weight n heap[z]!)).fst.set!
        (forIn Lean.Loop.mk (heap, z) (step weight n heap[z]!)).snd heap[z]! := by
  unfold downHeap step
  rfl

/-- The child of `zz` with the smaller key, the right one only if strictly smaller
(`huffman.c:51-53`). -/
def minChild (heap weight : Array Nat) (n zz : Nat) : Nat :=
  if zz * 2 < n ∧ weight[heap[zz * 2 + 1]!]! < weight[heap[zz * 2]!]! then zz * 2 + 1
  else zz * 2

theorem step_eq (weight : Array Nat) (n tmp : Nat) (s : Array Nat × Nat) :
    step weight n tmp () s =
      if s.2 * 2 > n then ForInStep.done s
      else if weight[tmp]! < weight[s.1[minChild s.1 weight n s.2]!]! then ForInStep.done s
      else ForInStep.yield (s.1.set! s.2 s.1[minChild s.1 weight n s.2]!,
        minChild s.1 weight n s.2) := by
  unfold step minChild
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : s.2 * 2 > n
  · simp only [h1, ↓reduceIte]
    rfl
  · by_cases h2 : s.2 * 2 < n ∧ weight[s.1[s.2 * 2 + 1]!]! < weight[s.1[s.2 * 2]!]!
    · by_cases h3 : weight[tmp]! < weight[s.1[s.2 * 2 + 1]!]!
      · simp only [h1, h2, h3, and_self, ↓reduceIte]
        rfl
      · simp only [h1, h2, h3, and_self, ↓reduceIte]
        rfl
    · by_cases h3 : weight[tmp]! < weight[s.1[s.2 * 2]!]!
      · simp only [h1, h2, h3, ↓reduceIte]
        rfl
      · simp only [h1, h2, h3, ↓reduceIte]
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
def Inv (heap₀ weight : Array Nat) (n tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  1 ≤ zz ∧ H.size = heap₀.size ∧ H[0]! = heap₀[0]! ∧
  (∀ x, cnt (H.set! zz tmp) n x = cnt heap₀ n x) ∧
  (∀ i, 2 ≤ i → i ≤ n → i / 2 ≠ zz →
    key (H.set! zz tmp) weight (i / 2) ≤ key (H.set! zz tmp) weight i) ∧
  (2 ≤ zz → ∀ c, c / 2 = zz → c ≤ n →
    key (H.set! zz tmp) weight (zz / 2) ≤ key (H.set! zz tmp) weight c)

/-- The loop has stopped at `zz`: no child of `zz` has a key below that of `tmp`. -/
def Exit (weight : Array Nat) (n tmp : Nat) (H : Array Nat) (zz : Nat) : Prop :=
  ∀ c, c / 2 = zz → c ≤ n → weight[tmp]! ≤ weight[H[c]!]!

theorem inv_init (heap₀ weight : Array Nat) (n : Nat) (hn : n < heap₀.size)
    (hord : ∀ i, 4 ≤ i → i ≤ n → key heap₀ weight (i / 2) ≤ key heap₀ weight i) :
    Inv heap₀ weight n heap₀[1]! heap₀ 1 := by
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
theorem inv_step (heap₀ weight : Array Nat) (n tmp : Nat) (hn : n < heap₀.size)
    (H : Array Nat) (zz y : Nat) (hI : Inv heap₀ weight n tmp H zz)
    (hy1 : y / 2 = zz) (hy2 : y ≤ n)
    (hmin : ∀ c, c / 2 = zz → c ≤ n → weight[H[y]!]! ≤ weight[H[c]!]!)
    (hle : weight[H[y]!]! ≤ weight[tmp]!) :
    Inv heap₀ weight n tmp (H.set! zz H[y]!) y := by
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
theorem loop_spec (heap₀ weight : Array Nat) (n : Nat) (hn : n < heap₀.size)
    (hord : ∀ i, 4 ≤ i → i ≤ n → key heap₀ weight (i / 2) ≤ key heap₀ weight i) :
    Inv heap₀ weight n heap₀[1]! (forIn Lean.Loop.mk (heap₀, 1) (step weight n heap₀[1]!)).1
        (forIn Lean.Loop.mk (heap₀, 1) (step weight n heap₀[1]!)).2 ∧
      Exit weight n heap₀[1]! (forIn Lean.Loop.mk (heap₀, 1) (step weight n heap₀[1]!)).1
        (forIn Lean.Loop.mk (heap₀, 1) (step weight n heap₀[1]!)).2 := by
  refine forIn_loop_rel (fun s => Inv heap₀ weight n heap₀[1]! s.1 s.2)
    (fun _ r => Inv heap₀ weight n heap₀[1]! r.1 r.2 ∧ Exit weight n heap₀[1]! r.1 r.2)
    (fun s => n + 1 - s.2) (step weight n heap₀[1]!) ?_ ?_ (heap₀, 1)
    (inv_init heap₀ weight n hn hord)
  · intro b v hb hf
    rw [step_eq] at hf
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
    rw [step_eq] at hf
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
        · exact inv_step heap₀ weight n heap₀[1]! hn b.1 b.2 (minChild b.1 weight n b.2) hb hm1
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
  obtain ⟨⟨hz1, hsz, h0, hcnt, hinv1, _⟩, hE⟩ := loop_spec heap weight n hn hord
  rw [downHeap_eq]
  generalize forIn Lean.Loop.mk (heap, 1) (step weight n heap[1]!) = r at hsz h0 hcnt hinv1 hE hz1 ⊢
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

end Bzip2.Proofs.Huffman.Heap.Down
