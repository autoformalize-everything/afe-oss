import Bzip2.Proofs.Bwt.CountingSort
import Bzip2.Proofs.Bwt.Prefixes
import Bzip2.Proofs.Compress.Fallback.Arrays
import Bzip2.Proofs.Rle.Split

/-!
# The fallback sort's radix pass

`fallbackSort` (`blocksort.c:212-329`) starts by sorting the rotations by their first byte
(`blocksort.c:231-245`). It counts the bytes (`blocksort.c:232`), adds the counts up
(`blocksort.c:234`), puts every start index `i`, from `0` up, at the last free place of the bucket
of its byte (`blocksort.c:236-241`), and marks the places where a bucket starts
(`blocksort.c:243-245`). For the byte values above every byte of the block that place is
`nblock`, which is no place of the block: C sets the bit there (it is also set as a sentinel,
`blocksort.c:253-257`), and the oracle marks nothing.

This module proves what the oracle's copy of that pass (`FallbackSort.sort`) leaves: the rotation
map `p` is a permutation of the start indices ordered by their first byte, and the heads mark the
places where the byte differs from the one before (`radix_spec`).

* `histogram`, `prefixSums`, `placeLoop` and `headsOf` are the four loops of the pass as
  functions of their own, and `radix` is the pass; `Bzip2.Proofs.Compress.Fallback.Sort` shows by
  `rfl` that the oracle's code is these functions one after the other.
* `countLt block c` and `countLe block c` count the bytes of the block below `c` and up to `c`,
  and `countEq block c k` the first `k` bytes that are `c`. The loops are specified by them
  (`histogram_spec`, `prefixSums_spec`, `placeLoop_spec`, `headsOf_spec`): after the prefix sums
  `count[c]` is `countLe block c`, and the placement loop leaves `count[c] = countLt block c`,
  the first place of the bucket of the byte `c`.
* `slot block i` is the place the entry `i` goes to: the last place of the bucket of its byte,
  less one for each earlier entry with that byte. It is injective and monotone in the byte
  (`slot_injective`, `slot_lt_slot_of_lt`), and the placement loop writes `i` there
  (`placeLoop_spec`).
* `Good w h p heads` is what the rest of the sort keeps true: `p` is a permutation ordered by the
  first `h` bytes of the rotations, and `heads` marks where the prefix changes. `radix_spec`
  gives `Good` for `h = 1`.
-/

namespace Bzip2.Proofs.Compress.Fallback.Radix

open Bzip2.Proofs.Compress.Fallback.Arrays
open Bzip2.Proofs.Bwt.CountingSort
open Bzip2.Proofs.Bwt.Prefixes

/-- The byte of the block at `i`, as a number. -/
def keyOf (block : ByteArray) (i : Nat) : Nat := (block.get! i).toNat

theorem keyOf_lt (block : ByteArray) (i : Nat) : keyOf block i < 256 := by
  unfold keyOf
  exact (block.get! i).toNat_lt

/-- The number of bytes of the block that are `c` or less. -/
def countLe (block : ByteArray) (c : Nat) : Nat :=
  (List.range block.size).countP fun i => decide (keyOf block i ≤ c)

/-- The number of bytes of the block that are below `c`. -/
def countLt (block : ByteArray) (c : Nat) : Nat :=
  (List.range block.size).countP fun i => decide (keyOf block i < c)

/-- The number of the first `k` bytes of the block that are `c`. -/
def countEq (block : ByteArray) (c k : Nat) : Nat :=
  (List.range k).countP fun i => decide (keyOf block i = c)

/-- The place of the entry `i` after the radix pass: the last free place of the bucket of its
byte, counting down from the end of the bucket as the entries before `i` take places. -/
def slot (block : ByteArray) (i : Nat) : Nat :=
  countLe block (keyOf block i) - 1 - countEq block (keyOf block i) i

theorem countLe_eq (block : ByteArray) (c : Nat) :
    countLe block c = countLt block c + countEq block c block.size := by
  unfold countLe countLt countEq
  exact (countP_lt_add_countP_eq (keyOf block) c (List.range block.size)).symm

theorem countLt_succ (block : ByteArray) (c : Nat) :
    countLt block (c + 1) = countLe block c := by
  unfold countLt countLe
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  omega

theorem countLe_le_size (block : ByteArray) (c : Nat) : countLe block c ≤ block.size := by
  unfold countLe
  simpa using List.countP_le_length (l := List.range block.size)
    (p := fun i => decide (keyOf block i ≤ c))

theorem countEq_succ (block : ByteArray) (c i : Nat) :
    countEq block c (i + 1) = countEq block c i + if keyOf block i = c then 1 else 0 := by
  unfold countEq
  rw [List.range_succ, List.countP_append]
  by_cases h : keyOf block i = c <;> simp [h]

theorem countEq_mono (block : ByteArray) (c : Nat) {i j : Nat} (h : i ≤ j) :
    countEq block c i ≤ countEq block c j :=
  countP_range_mono _ h

theorem countEq_le (block : ByteArray) (c i : Nat) (hi : i < block.size)
    (hc : keyOf block i = c) : countEq block c i + 1 ≤ countEq block c block.size := by
  have h1 := countEq_succ block c i
  have h2 := countEq_mono block c (show i + 1 ≤ block.size by omega)
  rw [h1, Bzip2.Proofs.Huffman.Loops.ite_of_true hc] at h2
  exact h2

theorem countLe_le_countLt (block : ByteArray) {c c' : Nat} (h : c < c') :
    countLe block c ≤ countLt block c' := by
  unfold countLe countLt
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem countLt_mono (block : ByteArray) {c c' : Nat} (h : c ≤ c') :
    countLt block c ≤ countLt block c' := by
  unfold countLt
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  omega

theorem countLt_zero (block : ByteArray) : countLt block 0 = 0 := by
  unfold countLt
  simp

/-- The place of the entry `i` is inside the bucket of its byte. -/
theorem slot_bounds (block : ByteArray) (i : Nat) (hi : i < block.size) :
    countLt block (keyOf block i) ≤ slot block i ∧
      slot block i < countLe block (keyOf block i) := by
  have h1 := countEq_le block (keyOf block i) i hi rfl
  have h2 := countLe_eq block (keyOf block i)
  unfold slot
  omega

/-- The entries of a smaller byte go to earlier places. -/
theorem slot_lt_slot_of_lt (block : ByteArray) (i x : Nat) (hi : i < block.size)
    (hx : x < block.size) (h : keyOf block i < keyOf block x) : slot block i < slot block x := by
  have h1 := (slot_bounds block i hi).2
  have h2 := (slot_bounds block x hx).1
  have h3 := countLe_le_countLt block h
  omega

/-- Of two entries of one byte, the later goes to the earlier place. -/
theorem slot_lt_slot_of_eq (block : ByteArray) (i x : Nat) (hix : i < x) (hx : x < block.size)
    (h : keyOf block i = keyOf block x) : slot block x < slot block i := by
  have h1 := countEq_succ block (keyOf block i) i
  have h2 := countEq_mono block (keyOf block i) (show i + 1 ≤ x by omega)
  rw [Bzip2.Proofs.Huffman.Loops.ite_of_true rfl] at h1
  have h4 := countEq_le block (keyOf block i) x hx h.symm
  have h5 := countLe_eq block (keyOf block i)
  unfold slot
  rw [← h]
  omega

theorem slot_lt (block : ByteArray) (i : Nat) (hi : i < block.size) : slot block i < block.size :=
  Nat.lt_of_lt_of_le (slot_bounds block i hi).2 (countLe_le_size _ _)

theorem slot_injective (block : ByteArray) (i x : Nat) (hi : i < block.size)
    (hx : x < block.size) (h : slot block i = slot block x) : i = x := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hk : keyOf block i = keyOf block x
    · exact absurd h (Nat.ne_of_gt (slot_lt_slot_of_eq block i x hlt hx hk))
    · rcases Nat.lt_or_gt_of_ne hk with hk | hk
      · exact absurd h (Nat.ne_of_lt (slot_lt_slot_of_lt block i x hi hx hk))
      · exact absurd h (Nat.ne_of_gt (slot_lt_slot_of_lt block x i hx hi hk))
  · by_cases hk : keyOf block i = keyOf block x
    · exact absurd h (Nat.ne_of_lt (slot_lt_slot_of_eq block x i hlt hi hk.symm))
    · rcases Nat.lt_or_gt_of_ne hk with hk | hk
      · exact absurd h (Nat.ne_of_lt (slot_lt_slot_of_lt block i x hi hx hk))
      · exact absurd h (Nat.ne_of_gt (slot_lt_slot_of_lt block x i hx hi hk))

theorem keyOf_eq (block : ByteArray) (k : Nat) (hk : k < block.data.toList.length) :
    keyOf block k = (block.data.toList[k]'hk).toNat := by
  obtain ⟨bs⟩ := block
  have hk' : k < bs.size := by simpa using hk
  simp [keyOf, ByteArray.get!, getElem!_pos bs k hk']

/-! ### The loops of the pass -/

/-- The count of the bytes of the block (`blocksort.c:232`): `count[c]` for `c < 256`. -/
def histogram (block : ByteArray) : Array Nat := Id.run do
  let mut count := Array.replicate 257 0
  for b in block do
    count := count.modify b.toNat (· + 1)
  return count

theorem histogram_spec (block : ByteArray) :
    (histogram block).size = 257 ∧ ∀ c, (histogram block)[c]! = countEq block c block.size := by
  unfold histogram
  simp only [Id.run]
  rw [Bzip2.Proofs.Rle.Split.forIn_eq]
  have key := forIn_list_inv (β := Array Nat) block.data.toList
    (fun b count => pure (ForInStep.yield (count.modify b.toNat (· + 1))))
    (fun k count => count.size = 257 ∧ ∀ c, count[c]! = countEq block c k) ?_
    (Array.replicate 257 0) ?_
  · rw [Bzip2.Proofs.Rle.Split.length_data] at key
    exact key
  · intro k count hk ⟨hsz, hc⟩
    have hlt : block.data.toList[k].toNat < 256 := by
      have := (block.data.toList[k]).toNat_lt
      omega
    refine ⟨count.modify block.data.toList[k].toNat (· + 1), rfl, by simpa using hsz, ?_⟩
    intro c
    have hk' : keyOf block k = block.data.toList[k].toNat := keyOf_eq block k hk
    generalize block.data.toList[k].toNat = v at hk' hlt ⊢
    rw [getElem!_modify count _ c _ (by omega), countEq_succ, hk', hc]
    by_cases hc' : v = c
    · subst hc'
      simp
    · simp [hc', hc c]
  · refine ⟨by simp, fun c => ?_⟩
    rw [Bzip2.Proofs.Huffman.Loops.getElem!_replicate]
    split_ifs <;> simp [countEq]

/-- The prefix sums of the counts (`blocksort.c:234`). -/
def prefixSums (count : Array Nat) : Array Nat :=
  Id.run (forIn (m := Id) [1:257] count fun i count =>
    pure (ForInStep.yield (count.set! i (count[i]! + count[i - 1]!))))

theorem prefixSums_spec (block : ByteArray) (count : Array Nat) (hsz : count.size = 257)
    (hc : ∀ c, count[c]! = countEq block c block.size) :
    (prefixSums count).size = 257 ∧
      ∀ c, c < 257 → (prefixSums count)[c]! = countLe block c := by
  unfold prefixSums
  simp only [Id.run]
  have key := forIn_range_from_inv (fun i count => pure (ForInStep.yield
      (count.set! i (count[i]! + count[i - 1]!))))
    (fun i0 s => s.size = 257 ∧ (∀ c, c < i0 → s[c]! = countLe block c) ∧
      ∀ c, i0 ≤ c → s[c]! = countEq block c block.size) 1 257 (by omega) ?_ count ?_
  · exact ⟨key.1, key.2.1⟩
  · intro i0 s hi1 hi2 ⟨h1, h2, h3⟩
    refine ⟨s.set! i0 (s[i0]! + s[i0 - 1]!), rfl, by simpa using h1, ?_, ?_⟩
    · intro c hc'
      rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!]
      by_cases hci : i0 = c
      · subst hci
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨rfl, by omega⟩, h3 _ (Nat.le_refl _),
          h2 (i0 - 1) (by omega)]
        have := countLe_eq block i0
        have := countLt_succ block (i0 - 1)
        rw [show i0 - 1 + 1 = i0 by omega] at this
        omega
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
        exact h2 c (by omega)
    · intro c hc'
      rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!,
        Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega)]
      exact h3 c (by omega)
  · refine ⟨hsz, fun c hc' => ?_, fun c _ => hc c⟩
    have : c = 0 := by omega
    subst this
    rw [hc 0]
    have := countLe_eq block 0
    rw [countLt_zero] at this
    omega

/-- One step of the placement loop (`blocksort.c:236-241`): the entry `i` goes to the free place
before those of its byte that are taken, which the counter of the byte `count[b]` marks. -/
def placeStep (block : ByteArray) (i : Nat) (s : Array Nat × Array Nat) :
    Array Nat × Array Nat :=
  (s.1.set! (keyOf block i) (s.1[keyOf block i]! - 1),
    s.2.set! (s.1[keyOf block i]! - 1) i)

/-- The placement loop (`blocksort.c:236-241`): the counters and the rotation map after every
entry of the block is placed. -/
def placeLoop (block : ByteArray) (count : Array Nat) : Array Nat × Array Nat :=
  Id.run (forIn (m := Id) [0:block.size] (count, Array.replicate block.size 0) fun i s =>
    pure (ForInStep.yield (placeStep block i s)))

theorem placeLoop_spec (block : ByteArray) (count : Array Nat) (hsz : count.size = 257)
    (hc : ∀ c, c < 257 → count[c]! = countLe block c) :
    (placeLoop block count).1.size = 257 ∧ (placeLoop block count).2.size = block.size ∧
      (∀ c, c < 256 → (placeLoop block count).1[c]! = countLt block c) ∧
      ∀ x, x < block.size → (placeLoop block count).2[slot block x]! = x := by
  unfold placeLoop
  simp only [Id.run]
  have key := forIn_range_inv (fun i s => pure (ForInStep.yield (placeStep block i s)))
    (fun i0 s => s.1.size = 257 ∧ s.2.size = block.size ∧
      (∀ c, c < 256 → s.1[c]! + countEq block c i0 = countLe block c) ∧
      ∀ x, x < i0 → s.2[slot block x]! = x) block.size ?_
    (count, Array.replicate block.size 0) ?_
  · obtain ⟨h1, h2, h3, h4⟩ := key
    refine ⟨h1, h2, fun c hc' => ?_, h4⟩
    have := h3 c hc'
    have := countLe_eq block c
    omega
  · intro i0 s hi0 ⟨h1, h2, h3, h4⟩
    have hb := keyOf_lt block i0
    have he := countEq_le block (keyOf block i0) i0 hi0 rfl
    have hle := countLe_eq block (keyOf block i0)
    have hcb := h3 (keyOf block i0) hb
    have hj : s.1[keyOf block i0]! - 1 = slot block i0 := by
      unfold slot
      omega
    refine ⟨placeStep block i0 s, rfl, ?_, ?_, ?_, ?_⟩
    · simp [placeStep, h1]
    · simp [placeStep, h2]
    · intro c hc'
      unfold placeStep
      dsimp only
      rw [countEq_succ, getElem!_set!]
      by_cases hcb' : keyOf block i0 = c
      · subst hcb'
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨rfl, by omega⟩,
          Bzip2.Proofs.Huffman.Loops.ite_of_true rfl]
        omega
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (by omega),
          Bzip2.Proofs.Huffman.Loops.ite_of_false hcb']
        have := h3 c hc'
        omega
    · intro x hx
      unfold placeStep
      dsimp only
      rw [hj, getElem!_set!]
      by_cases hxi : x = i0
      · subst hxi
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨rfl, by rw [h2]; exact slot_lt block x hi0⟩]
      · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun h => hxi
          (slot_injective block i0 x hi0 (by omega) h.1).symm)]
        exact h4 x (by omega)
  · refine ⟨by simpa using hsz, by simp, fun c hc' => ?_, fun x hx => absurd hx (by omega)⟩
    simp only [countEq, List.range_zero, List.countP_nil, Nat.add_zero]
    exact hc c (by omega)

/-- One step of the loop that marks where the buckets start (`blocksort.c:243-245`): the place
`count[i]` of the bucket of the byte `i` is marked, unless it is `n`. -/
def headsStep (n : Nat) (count : Array Nat) (i : Nat) (heads : Array Bool) :
    Id (ForInStep (Array Bool)) :=
  if count[i]! < n then pure (ForInStep.yield (heads.set! count[i]! true))
  else pure (ForInStep.yield heads)

/-- The heads after the loop that marks where the buckets start (`blocksort.c:243-245`). -/
def headsOf (n : Nat) (count : Array Nat) : Array Bool :=
  Id.run (forIn (m := Id) [0:256] (Array.replicate n false) (headsStep n count))

theorem headsOf_spec (n : Nat) (count : Array Nat) :
    (headsOf n count).size = n ∧ ∀ x, (headsOf n count)[x]! = true ↔
      (x < n ∧ ∃ c, c < 256 ∧ count[c]! = x) := by
  unfold headsOf
  simp only [Id.run]
  have key := forIn_range_inv (headsStep n count)
    (fun i0 heads => heads.size = n ∧ ∀ x, heads[x]! = true ↔
      (x < n ∧ ∃ c, c < i0 ∧ count[c]! = x)) 256 ?_ (Array.replicate n false) ?_
  · exact key
  · intro i0 heads hi0 ⟨h1, h2⟩
    by_cases hn : count[i0]! < n
    · refine ⟨heads.set! count[i0]! true, ?_, by simpa using h1, fun x => ?_⟩
      · unfold headsStep
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_true hn]
        rfl
      · rw [Bzip2.Proofs.Huffman.Loops.getElem!_set!]
        by_cases hx : count[i0]! = x
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_true ⟨hx, by omega⟩]
          exact ⟨fun _ => ⟨by omega, i0, by omega, hx⟩, fun _ => rfl⟩
        · rw [Bzip2.Proofs.Huffman.Loops.ite_of_false (fun h => hx h.1), h2 x]
          constructor
          · rintro ⟨hxn, c, hc', hcx⟩
            exact ⟨hxn, c, by omega, hcx⟩
          · rintro ⟨hxn, c, hc', hcx⟩
            refine ⟨hxn, c, ?_, hcx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
            · exact h
            · subst h
              exact absurd hcx hx
    · refine ⟨heads, ?_, h1, fun x => ?_⟩
      · unfold headsStep
        rw [Bzip2.Proofs.Huffman.Loops.ite_of_false hn]
        rfl
      · rw [h2 x]
        constructor
        · rintro ⟨hxn, c, hc', hcx⟩
          exact ⟨hxn, c, by omega, hcx⟩
        · rintro ⟨hxn, c, hc', hcx⟩
          refine ⟨hxn, c, ?_, hcx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | h
          · exact h
          · subst h
            omega
  · refine ⟨by simp, fun x => ?_⟩
    rw [Bzip2.Proofs.Huffman.Loops.getElem!_replicate]
    split_ifs <;> simp

/-- The radix pass (`blocksort.c:231-245`): the rotation map and the heads of the buckets. -/
def radix (block : ByteArray) : Array Nat × Array Bool :=
  let placed := placeLoop block (prefixSums (histogram block))
  (placed.2, headsOf block.size placed.1)

/-! ### What the pass leaves -/

/-- The state of the fallback sort once the rotations are ordered by their first `h` bytes
(`pre w h`): `p` lists the start indices in that order, and `heads` marks place `0` and the places
whose prefix differs from the one before. -/
structure Good (w : ByteArray) (h : Nat) (p : Array Nat) (heads : Array Bool) : Prop where
  /-- The rotation map has an entry for every rotation. -/
  size_p : p.size = w.size
  /-- The heads have a mark for every place. -/
  size_heads : heads.size = w.size
  /-- The rotation map lists every start index once. -/
  perm : IsPerm w.size (fun r => p[r]!)
  /-- The prefixes of the rotations do not decrease along the rotation map. -/
  sorted : Sorted (fun r => pre w h p[r]!) w.size
  /-- A place is marked when it is the first or its prefix differs from that of the place
  before. -/
  heads_iff : ∀ x, x < w.size → (heads[x]! = true ↔ IsStart (fun r => pre w h p[r]!) x)

theorem singleton_le_singleton {a b : Nat} : [a] ≤ [b] ↔ a ≤ b := by
  rw [← not_lt, ← not_lt, List.cons_lt_cons_iff]
  simp

theorem pre_one (w : ByteArray) (x : Nat) (hx : x < w.size) : pre w 1 x = [(w.get! x).toNat] := by
  simp [pre, Nat.mod_eq_of_lt hx]

/-- The rotation map `P` that has every entry `x` at the place `slot block x`, with the counters
`C` that start the buckets, is what the radix pass leaves. -/
theorem good_of_place (block : ByteArray) (C P : Array Nat)
    (hC : ∀ c, c < 256 → C[c]! = countLt block c) (hPsz : P.size = block.size)
    (hP : ∀ x, x < block.size → P[slot block x]! = x) :
    Good block 1 P (headsOf block.size C) := by
  obtain ⟨hs1, hs2⟩ := headsOf_spec block.size C
  have hslot : IsPerm block.size (slot block) :=
    ⟨fun r hr => slot_lt block r hr, fun r s hr hs h => slot_injective block r s hr hs h⟩
  have hpre : ∀ x, x < block.size → pre block 1 x = [keyOf block x] := pre_one block
  refine ⟨hPsz, hs1, ⟨fun r hr => ?_, fun r s hr hs h => ?_⟩, fun r s hrs hs => ?_,
    fun x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hslot.surj r hr
    show P[slot block x]! < block.size
    rw [hP x hx]
    exact hx
  · obtain ⟨x, hx, rfl⟩ := hslot.surj r hr
    obtain ⟨y, hy, rfl⟩ := hslot.surj s hs
    simp only at h
    rw [hP x hx, hP y hy] at h
    rw [h]
  · obtain ⟨x, hx, rfl⟩ := hslot.surj r (by omega)
    obtain ⟨y, hy, rfl⟩ := hslot.surj s hs
    simp only
    rw [hP x hx, hP y hy, hpre x hx, hpre y hy]
    by_contra hlt
    have hlt' : keyOf block y < keyOf block x := by
      rw [← not_le]
      intro hle
      exact hlt (singleton_le_singleton.2 hle)
    have := slot_lt_slot_of_lt block y x hy hx hlt'
    omega
  · obtain ⟨a, ha, rfl⟩ := hslot.surj x hx
    rw [hs2]
    show _ ↔ slot block a = 0 ∨ pre block 1 P[slot block a - 1]! ≠ pre block 1 P[slot block a]!
    constructor
    · rintro ⟨-, c, hc, hcx⟩
      rw [hC c hc] at hcx
      by_cases h0 : slot block a = 0
      · exact Or.inl h0
      · right
        obtain ⟨b, hb, hbx⟩ := hslot.surj (slot block a - 1) (by omega)
        intro hkey
        have hbx' : slot block b = slot block a - 1 := hbx
        rw [← hbx', hP b hb, hP a ha, hpre b hb, hpre a ha] at hkey
        have hba : keyOf block b = keyOf block a := by simpa [keyOf] using hkey
        have h1 := (slot_bounds block b hb).1
        have h2 := (slot_bounds block a ha).2
        rw [hba] at h1
        by_cases hcv : c ≤ keyOf block a
        · have := countLt_mono block hcv
          omega
        · have := countLt_mono block (show keyOf block a + 1 ≤ c by omega)
          have := countLt_succ block (keyOf block a)
          omega
    · intro hstart
      refine ⟨hx, ?_⟩
      rcases hstart with h0 | hne
      · refine ⟨0, by omega, ?_⟩
        rw [hC 0 (by omega), countLt_zero, h0]
      · obtain ⟨b, hb, hbx⟩ := hslot.surj (slot block a - 1) (by omega)
        have hbx' : slot block b = slot block a - 1 := hbx
        rw [← hbx', hP b hb, hP a ha, hpre b hb, hpre a ha] at hne
        have hba : keyOf block b ≠ keyOf block a := by simpa [keyOf] using hne
        have hlt : keyOf block b < keyOf block a := by
          by_contra hge
          have := slot_lt_slot_of_lt block a b ha hb (by omega)
          omega
        refine ⟨keyOf block a, keyOf_lt block a, ?_⟩
        rw [hC _ (keyOf_lt block a)]
        have h1 := (slot_bounds block a ha).1
        have h2 := (slot_bounds block b hb).2
        have h3 := countLt_succ block (keyOf block b)
        have h4 := countLt_mono block (show keyOf block b + 1 ≤ keyOf block a by omega)
        omega

/-- The radix pass leaves the rotations ordered by their first byte, with the heads at the
starts of the buckets. -/
theorem radix_spec (block : ByteArray) :
    Good block 1 (radix block).1 (radix block).2 := by
  obtain ⟨hh1, hh2⟩ := histogram_spec block
  obtain ⟨hp1, hp2⟩ := prefixSums_spec block _ hh1 hh2
  obtain ⟨hl1, hl2, hl3, hl4⟩ := placeLoop_spec block _ hp1 hp2
  exact good_of_place block _ _ hl3 hl2 hl4

end Bzip2.Proofs.Compress.Fallback.Radix
