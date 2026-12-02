import Bzip2.Proofs.Bwt.CountingSort
import Bzip2.Proofs.Compress.Fallback.Arrays
import Bzip2.Proofs.Compress.Fallback.Marks
import Bzip2.Proofs.Compress.MainSort.Basic
import Bzip2.Proofs.Compress.MainSort.Buckets
import Bzip2.Proofs.Huffman.Loops

/-!
# The main sort's radix pass

The main sort (`mainSort`, `blocksort.c:751-1011`) starts by sorting the rotations of the block on
their first two bytes, with a counting sort. It counts the rotations of each two-byte bucket
`block[i] * 256 + block[i + 1]` (`blocksort.c:772-792`; the byte after the last is the first, which
C gets by starting `j` at `block[0] << 8`), adds the counts up so that `ftab[b]` is the end of the
bucket `b` (`blocksort.c:803`), and places every rotation, from the last one down, at the last
free place of its bucket (`blocksort.c:805-830`). So `ftab[b]` ends as the first place of the
bucket `b` (`blocksort.c:832-836`), and the rotation map `ptr` lists the rotations in the order
of their buckets, those of one bucket by their index. The sort also copies the first 34 bytes of
the block after its end (`blocksort.c:795-798`, with `BZ_N_OVERSHOOT = 2 + 12 + 18 + 2 = 34`,
`bzlib_private.h:186-189`), which `gt` reads.

This module proves that the oracle's copy of these loops (`Model.hist`, `Model.prefixSums`,
`Model.place`, `Model.extend`, of `Bzip2.Proofs.Compress.MainSort.Model`) does that:

* `radix_spec`: for a nonempty block `Model.counts` is `Counts` and `Model.radixed` is `KeySorted`
  (`Basic.RadixSpec`);
* `ext_extend`: for a block of 34 bytes or more `Model.extend` is `Ext`.

The loops are specified by the counts `countEq w b k` (the first `k` rotations in the bucket `b`),
`countLt w b` and `countLe w b` (the rotations in a bucket below `b`, and up to `b`), as in
`Bzip2.Proofs.Compress.Fallback.Radix` for the one-byte sort: `hist_spec` says that the first loop
leaves `countEq w b w.size` at `b`, `prefixSums_spec` that the second leaves `countLe w b`, and
`place_spec` that the third leaves `countLt w b`, having put every rotation `x` at the place
`pos (key2 w) w.size x` of `Bzip2.Proofs.Bwt.CountingSort`: the rotations of smaller buckets, then
the earlier ones of its own bucket. That is a stable counting sort, so the order is a permutation
(`keySorted_of_place`).
-/

namespace Bzip2.Proofs.Compress.MainSort.Radix

open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Bwt.CountingSort
  (IsPerm countP_lt_add_countP_eq countP_range_succ pos pos_injective pos_lt pos_lt_pos_of_lt
    pos_surjective)
open Bzip2.Proofs.Compress.Fallback.Arrays (forIn_range_from_inv forIn_range_inv)
open Bzip2.Proofs.Compress.Fallback.Marks (toList_perm_range)
open Bzip2.Proofs.Huffman.Loops
  (getElem!_modify getElem!_replicate getElem!_set! ite_of_false ite_of_true)

/-! ### Counting rotations by bucket -/

/-- The number of the first `k` rotations whose bucket is `b`. -/
def countEq (w : ByteArray) (b k : Nat) : Nat :=
  (List.range k).countP fun x => decide (key2 w x = b)

/-- The number of rotations whose bucket is below `b`. -/
def countLt (w : ByteArray) (b : Nat) : Nat :=
  (List.range w.size).countP fun x => decide (key2 w x < b)

/-- The number of rotations whose bucket is `b` or below. -/
def countLe (w : ByteArray) (b : Nat) : Nat :=
  (List.range w.size).countP fun x => decide (key2 w x ≤ b)

theorem countLe_eq (w : ByteArray) (b : Nat) :
    countLe w b = countLt w b + countEq w b w.size :=
  (countP_lt_add_countP_eq (key2 w) b (List.range w.size)).symm

theorem countLt_succ (w : ByteArray) (b : Nat) : countLt w (b + 1) = countLe w b := by
  unfold countLt countLe
  apply List.countP_congr
  intro x _
  simp only [decide_eq_true_eq]
  omega

theorem countLt_zero (w : ByteArray) : countLt w 0 = 0 := by
  unfold countLt
  exact List.countP_eq_zero.2 fun x _ => by simp

theorem countEq_zero (w : ByteArray) (b : Nat) : countEq w b 0 = 0 := by
  simp [countEq]

theorem countEq_succ (w : ByteArray) (b k : Nat) :
    countEq w b (k + 1) = countEq w b k + if key2 w k = b then 1 else 0 := by
  unfold countEq
  rw [countP_range_succ]
  by_cases h : key2 w k = b <;> simp [h]

/-- The place of the rotation `x` in the sort is the number of rotations in smaller buckets and
the earlier ones in its own. -/
theorem pos_eq (w : ByteArray) (x : Nat) :
    pos (key2 w) w.size x = countLt w (key2 w x) + countEq w (key2 w x) x := rfl

/-- The bucket of the rotation `i`, as the oracle's loops compute it from the bytes
(`blocksort.c:772-792`). -/
theorem key2_eq (w : ByteArray) {i : Nat} (hi : i < w.size) :
    key2 w i = (w.get! i).toNat * 256 + (w.get! ((i + 1) % w.size)).toNat := by
  unfold key2 byte
  rw [Nat.mod_eq_of_lt hi]

/-! ### The count of the buckets -/

/-- The first loop (`blocksort.c:772-792`) counts the rotations of every bucket. -/
theorem hist_spec (w : ByteArray) (hw : 0 < w.size) :
    (Model.hist w w.size (Array.replicate 65537 0)).size = 65537 ∧
      ∀ b, (Model.hist w w.size (Array.replicate 65537 0))[b]! = countEq w b w.size := by
  unfold Model.hist
  refine forIn_range_inv (β := Array Nat) _
    (fun k count => count.size = 65537 ∧ ∀ b, count[b]! = countEq w b k) w.size ?_
    (Array.replicate 65537 0) ?_
  · intro k count hk ⟨hsz, hc⟩
    refine ⟨count.modify ((w.get! k).toNat * 256 + (w.get! ((k + 1) % w.size)).toNat) (· + 1),
      rfl, ?_⟩
    rw [← key2_eq w hk]
    have hlt : key2 w k < count.size := by
      have := Buckets.key2_lt w hw k
      omega
    refine ⟨by simpa using hsz, fun b => ?_⟩
    rw [getElem!_modify, countEq_succ, hc b]
    by_cases hb : key2 w k = b
    · subst hb
      rw [ite_of_true ⟨rfl, hlt⟩, ite_of_true rfl]
    · rw [ite_of_false (fun h => hb h.1), ite_of_false hb]
      rfl
  · refine ⟨by simp, fun b => ?_⟩
    rw [getElem!_replicate, countEq_zero]
    split_ifs <;> rfl

/-- The second loop (`blocksort.c:803`) adds the counts up: `count[b]` is the number of rotations
in the buckets up to `b`. -/
theorem prefixSums_spec (w : ByteArray) (count : Array Nat) (hsz : count.size = 65537)
    (hc : ∀ b, count[b]! = countEq w b w.size) :
    (Model.prefixSums count).size = 65537 ∧
      ∀ b, b ≤ 65536 → (Model.prefixSums count)[b]! = countLe w b := by
  unfold Model.prefixSums
  have key := forIn_range_from_inv (β := Array Nat)
    (fun i count => pure (ForInStep.yield (count.set! i (count[i]! + count[i - 1]!))))
    (fun i0 s => s.size = 65537 ∧ (∀ b, b < i0 → s[b]! = countLe w b) ∧
      ∀ b, i0 ≤ b → s[b]! = countEq w b w.size) 1 65537 (by omega) ?_ count ?_
  · exact ⟨key.1, fun b hb => key.2.1 b (by omega)⟩
  · intro i0 s hi1 hi2 ⟨h1, h2, h3⟩
    refine ⟨s.set! i0 (s[i0]! + s[i0 - 1]!), rfl, by simpa using h1, fun b hb => ?_,
      fun b hb => ?_⟩
    · rw [getElem!_set!]
      by_cases hbi : i0 = b
      · subst hbi
        rw [ite_of_true ⟨rfl, by omega⟩, h3 _ (Nat.le_refl _), h2 (i0 - 1) (by omega)]
        have h5 := countLe_eq w i0
        have h6 := countLt_succ w (i0 - 1)
        rw [show i0 - 1 + 1 = i0 by omega] at h6
        omega
      · rw [ite_of_false (fun h => hbi h.1)]
        exact h2 b (by omega)
    · rw [getElem!_set!, ite_of_false (fun h => by omega)]
      exact h3 b (by omega)
  · refine ⟨hsz, fun b hb => ?_, fun b _ => hc b⟩
    have hb0 : b = 0 := by omega
    subst hb0
    rw [hc 0, countLe_eq, countLt_zero]
    omega

/-! ### The placement -/

/-- What the placement loop (`blocksort.c:805-830`) has done once it has placed the last `t`
rotations: the counts have the sizes of the table (`count[b]` is the first free place of the
bucket `b`, counting down from its end: the rotations in smaller buckets and the ones in `b`
that are still to be placed), the rotation map has the size of the block, and each rotation
`x` that was placed is at its place `pos (key2 w) w.size x` in the sort. -/
def PlaceInv (w : ByteArray) (t : Nat) (s : Array Nat × Array Nat) : Prop :=
  s.1.size = 65537 ∧ s.2.size = w.size ∧
    (∀ b, b ≤ 65536 → s.1[b]! = countLt w b + countEq w b (w.size - t)) ∧
    ∀ x, w.size - t ≤ x → x < w.size → s.2[pos (key2 w) w.size x]! = x

/-- One iteration of the placement loop: the rotation `i`, which is the last but `t` of the
rotations, takes the place `count[key2 w i] - 1`, which is `pos (key2 w) w.size i`. -/
theorem place_step (w : ByteArray) (hw : 0 < w.size) {t i : Nat} (hi : i < w.size)
    (ht : w.size - t = i + 1) (s : Array Nat × Array Nat) (hI : PlaceInv w t s) :
    PlaceInv w (t + 1) (s.1.set! (key2 w i) (s.1[key2 w i]! - 1),
      s.2.set! (s.1[key2 w i]! - 1) i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  have hk := Buckets.key2_lt w hw i
  have hcnt := h3 (key2 w i) (by omega)
  rw [ht, countEq_succ, ite_of_true rfl] at hcnt
  have hJ : s.1[key2 w i]! - 1 = pos (key2 w) w.size i := by
    rw [pos_eq]
    omega
  have hpos : pos (key2 w) w.size i < s.2.size := by
    rw [h2]
    exact pos_lt (key2 w) w.size i hi
  rw [hJ]
  refine ⟨by simpa using h1, by simpa using h2, fun b hb => ?_, fun x hx hxn => ?_⟩
  · rw [getElem!_set!]
    have hb' := h3 b hb
    rw [ht, countEq_succ] at hb'
    have hsub : w.size - (t + 1) = i := by omega
    rw [hsub]
    by_cases hbi : key2 w i = b
    · subst hbi
      rw [ite_of_true ⟨rfl, by omega⟩, pos_eq]
    · rw [ite_of_false (fun h => hbi h.1)]
      rw [ite_of_false hbi] at hb'
      omega
  · rw [getElem!_set!]
    by_cases hxi : x = i
    · subst hxi
      rw [ite_of_true ⟨rfl, hpos⟩]
    · rw [ite_of_false (fun h => hxi (pos_injective (key2 w) w.size i x hi hxn h.1).symm)]
      exact h4 x (by omega) hxn

/-- The third loop (`blocksort.c:805-830`) leaves `count[b]` the number of rotations in the
buckets below `b`, the first place of the bucket, and every rotation `x` at its place
`pos (key2 w) w.size x`. -/
theorem place_spec (w : ByteArray) (hw : 0 < w.size) (count p : Array Nat)
    (hsz : count.size = 65537) (hp : p.size = w.size)
    (hc : ∀ b, b ≤ 65536 → count[b]! = countLe w b) :
    PlaceInv w w.size (Model.place w w.size count p) := by
  unfold Model.place
  refine forIn_range_inv _ (PlaceInv w) w.size ?_ (count, p) ?_
  · intro off s hoff hI
    have hi : w.size - 1 - off < w.size := by omega
    refine ⟨_, rfl, ?_⟩
    rw [← key2_eq w hi]
    exact place_step w hw hi (by omega) s hI
  · refine ⟨hsz, hp, fun b hb => ?_, fun x hx hxn => by omega⟩
    rw [hc b hb, countLe_eq, Nat.sub_zero]

/-- A rotation map that holds every rotation `x` at its place `pos (key2 w) w.size x` of the
stable counting sort is `KeySorted`. -/
theorem keySorted_of_place (w : ByteArray) (p : Array Nat) (hp : p.size = w.size)
    (h : ∀ x, x < w.size → p[pos (key2 w) w.size x]! = x) : KeySorted w p := by
  have hperm : IsPerm w.size (fun r => p[r]!) := by
    refine ⟨fun r hr => ?_, fun r s hr hs hrs => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := pos_surjective (key2 w) w.size r hr
      simpa only [h i hi] using hi
    · obtain ⟨i, hi, rfl⟩ := pos_surjective (key2 w) w.size r hr
      obtain ⟨j, hj, rfl⟩ := pos_surjective (key2 w) w.size s hs
      simp only [h i hi, h j hj] at hrs
      rw [hrs]
  refine ⟨hp, toList_perm_range hp hperm, fun r s hrs hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := pos_surjective (key2 w) w.size r (by omega)
  obtain ⟨j, hj, rfl⟩ := pos_surjective (key2 w) w.size s hs
  rw [h i hi, h j hj]
  by_contra hlt
  have := pos_lt_pos_of_lt (key2 w) w.size j i hj (by omega)
  omega

/-- The radix pass leaves `Counts` and `KeySorted` (`blocksort.c:769-830`), for every nonempty
block. -/
theorem radix_spec : RadixSpec := by
  intro w hw
  have hh := hist_spec w hw
  have hs := prefixSums_spec w _ hh.1 hh.2
  have hpl := place_spec w hw _ (Array.replicate w.size 0) hs.1 (by simp) hs.2
  obtain ⟨h1, h2, h3, h4⟩ := hpl
  unfold Model.counts Model.radixed
  refine ⟨⟨h1, fun b hb => ?_⟩, keySorted_of_place w _ h2 fun x hx => h4 x (by omega) hx⟩
  rw [h3 b hb, Nat.sub_self, countEq_zero]
  rfl

/-! ### The copy after the end of the block -/

/-- A byte of a block after `push`: the new byte at the old size, the old ones before. -/
theorem get!_push (b : ByteArray) (x : UInt8) (k : Nat) :
    (b.push x).get! k = if k = b.size then x else b.get! k := by
  obtain ⟨bs⟩ := b
  simp only [ByteArray.push, ByteArray.get!, ByteArray.size]
  by_cases hk : k < bs.size
  · rw [ite_of_false (by omega), getElem!_pos (bs.push x) k (by simp; omega),
      getElem!_pos bs k hk]
    exact Array.getElem_push_lt hk
  · by_cases hk2 : k = bs.size
    · subst hk2
      rw [ite_of_true rfl, getElem!_pos (bs.push x) bs.size (by simp)]
      exact Array.getElem_push_eq
    · rw [ite_of_false hk2, getElem!_neg (bs.push x) k (by simp; omega), getElem!_neg bs k hk]

/-- The block with its first 34 bytes copied after the end (`blocksort.c:795-798`) is `Ext`,
for a block of 34 bytes or more. -/
theorem ext_extend (w : ByteArray) (h : 34 ≤ w.size) : Ext w (Model.extend w) := by
  unfold Model.extend Ext
  refine forIn_range_inv (β := ByteArray) _
    (fun i block => block.size = w.size + i ∧
      ∀ k, k < w.size + i → block.get! k = w.get! (k % w.size)) 34 ?_ w ?_
  · intro i block hi ⟨hsz, hget⟩
    refine ⟨block.push (w.get! i), rfl, ?_, fun k hk => ?_⟩
    · rw [ByteArray.size_push, hsz]
      rfl
    · rw [get!_push]
      by_cases hk' : k = block.size
      · rw [ite_of_true hk', hk', hsz, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [ite_of_false hk']
        exact hget k (by omega)
  · refine ⟨rfl, fun k hk => ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]

end Bzip2.Proofs.Compress.MainSort.Radix
