import Bzip2.Oracle.Compress.ExactBwt
import Bzip2.Proofs.Bwt

/-!
# The stream writer's transform: the exact BWT

`Stream.writeBlock` takes a block's last column and its `origPtr` from `ExactBwt.bwt`, which
follows `BZ2_blockSort` (`blocksort.c:1031-1089`) and the read of its result in
`generateMTFValues` (`compress.c:166-167`): the column is the last column of the sorted rotations,
and the pointer is the row where C's own sort (`fallbackSort` or `mainSort`,
`blocksort.c:1044-1081`) put rotation 0 (`blocksort.c:1083-1088`).

* `bwt_fst`: the column is the one `Compress.Bwt.bwt` computes, hence (`Bwt.bwt_eq_spec`) the
  specification's `Spec.Bwt.bwt` of the block.
* `bwt_snd_of_aperiodic`: on a block that is its own root (`Compress.Bwt.rootSize block` is the
  block's size, the block is not a repetition of a shorter one) `ExactBwt.bwt` returns
  `Compress.Bwt.bwt`'s pointer; with `Bwt.bwt_eq_spec` this is `pointsAtBlock_of_aperiodic`:
  the pointer points at the block (`PointsAtBlock`).
* `mem_of_mem_bwt`: every byte of the last column is a byte of the block.
* `order`, `bwt_snd_of_periodic`, `SortsRotations`, `pointsAtBlock_of_sorts`: on a periodic block
  the pointer is `ExactBwt.bwt`'s `findIdx?` over the order (`order`) that C's sorts leave in
  `ptr`, and it points at the block when that order lists the rotations in order
  (`SortsRotations`).
* `FallbackSortSorts`, `MainSortSorts`, `sortsRotations_order`, `sortsRotations_order_of_lt`: the
  statements that the two sorts sort the rotations, which give `SortsRotations` of `order` for a
  block of at most 900000 bytes (of a block of fewer than 10000 bytes, which `BZ2_blockSort`
  gives to the fallback sort alone, `blocksort.c:1044-1045`, from `FallbackSortSorts` alone).

What is proved elsewhere and what is not: `FallbackSortSorts`, that the copy of C's fallback sort
(`FallbackSort.sort`) returns the rotations in order, is `Bzip2.Proofs.Compress.Fallback.Sort
.fallbackSortSorts`. `MainSortSorts`, the same for the copy of the main sort (`MainSort.sort?`),
is not proved. The end result (`Bzip2.Proofs.Compress.valid`) takes it as a hypothesis. The main
sort cannot be assumed to give way to the fallback sort on a repetition: running the oracle,
`MainSort.sort?` returns an order for a byte repeated 10000 times and for `a b^5000 a b^5000`,
periodic blocks of 10000 bytes or more.

`MainSortSorts` is about blocks of at most 900000 bytes, which is all a block can have
(`Bzip2.Proofs.Rle.SplitFacts.size_le_of_mem_split`: at most `100000 * level`; C's limit is
`nblockMAX = 100000 * blockSize100k - 19`, `bzlib.c:194`). Without the bound it could not be
proved: the oracle's Shell sort looks for the first gap not below the number of places it sorts,
in the table that ends with 2391484 (`blocksort.c:479-482`), with a `while` loop that does not
end for more places than that, and a loop that does not end has no value that can be reasoned
about. A block of `(a b)` repeated more than 2391484 times hands the Shell sort a range that big
(`blocksort.c:649-651`).
-/

namespace Bzip2.Proofs.Compress.Exact

open Bzip2.Oracle.Compress

/-- The last column `ExactBwt.bwt` returns is `Compress.Bwt.bwt`'s. -/
theorem bwt_fst (block : ByteArray) : (ExactBwt.bwt block).1 = (Bwt.bwt block).1 := by
  unfold ExactBwt.bwt
  simp only [Id.run]
  split <;> rfl

/-- On a block that is its own root `ExactBwt.bwt` returns `Compress.Bwt.bwt`'s pointer: the
rotations of such a block are all distinct, so rotation 0 has only the row `Bwt.bwt` finds, where
C's sort looks for it (`blocksort.c:1083-1088`) without any tie to break. -/
theorem bwt_snd_of_aperiodic (block : ByteArray) (h : Bwt.rootSize block = block.size) :
    (ExactBwt.bwt block).2 = (Bwt.bwt block).2 := by
  unfold ExactBwt.bwt
  simp only [Id.run, h, beq_self_eq_true, Bool.or_true, ↓reduceIte]
  rfl

/-- The pointer `ExactBwt.bwt` returns points at the block in the specification's sorted
rotations: the row of the block among its rotations. -/
def PointsAtBlock (block : ByteArray) : Prop :=
  Spec.Bwt.IsOrigPtr block.data.toList (ExactBwt.bwt block).2

/-- A nonempty block that is its own root has its pointer at the block. -/
theorem pointsAtBlock_of_aperiodic (block : ByteArray) (hn : 0 < block.size)
    (h : Bwt.rootSize block = block.size) : PointsAtBlock block := by
  unfold PointsAtBlock
  rw [bwt_snd_of_aperiodic block h]
  exact (Bzip2.Proofs.Bwt.bwt_eq_spec block).2 hn

/-- The order of the rotations' starts that C's sorts leave for the block, which `ExactBwt.bwt`
searches for rotation 0 (`blocksort.c:1044-1081`, `blocksort.c:1083-1088`): `FallbackSort.sort`
for fewer than 10000 bytes, otherwise `MainSort.sort?`, or `FallbackSort.sort` again if the main
sort runs out of its work budget. -/
def order (block : ByteArray) : Array Nat :=
  if block.size < 10000 then FallbackSort.sort block else
    match MainSort.sort? block with
    | some sorted => sorted
    | none => FallbackSort.sort block

/-- On a nonempty block that is a repetition of a shorter one, `ExactBwt.bwt` returns the row of
rotation 0 in `order`, or `Compress.Bwt.bwt`'s pointer if `order` does not hold it. -/
theorem bwt_snd_of_periodic (block : ByteArray) (hn : block.size ≠ 0)
    (h : Bwt.rootSize block ≠ block.size) :
    (ExactBwt.bwt block).2 = ((order block).findIdx? (· == 0)).getD (Bwt.bwt block).2 := by
  unfold ExactBwt.bwt order
  have hn' : (block.size == 0) = false := by simpa using hn
  have h' : (Bwt.rootSize block == block.size) = false := by simpa using h
  simp only [Id.run, hn', h', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- `order` lists the start of each rotation of `block` once, in the order of the rotations
(`Spec.Bwt.le`): what a sort of the rotations returns. -/
def SortsRotations (block : ByteArray) (order : Array Nat) : Prop :=
  order.toList.Perm (List.range block.size) ∧
    (order.toList.map (Spec.Bwt.rotation block.data.toList)).Pairwise Spec.Bwt.le

/-- If `order` sorts the rotations, the pointer `ExactBwt.bwt` returns points at the block: the
sorted rotations are the one list of the rotations in order (`Bwt.Rotations.eq_sortedRotations`),
so the row of start 0 holds rotation 0, which is the block. -/
theorem pointsAtBlock_of_sorts (block : ByteArray) (hn : 0 < block.size)
    (h : SortsRotations block (order block)) : PointsAtBlock block := by
  by_cases hr : Bwt.rootSize block = block.size
  · exact pointsAtBlock_of_aperiodic block hn hr
  unfold PointsAtBlock
  rw [bwt_snd_of_periodic block (by omega) hr]
  rcases hf : (order block).findIdx? (· == 0) with _ | i
  · exact (Bzip2.Proofs.Bwt.bwt_eq_spec block).2 hn
  · obtain ⟨hi, h0, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    have hz : (order block)[i] = 0 := by simpa using h0
    have hlen : (order block).size = block.size := by
      have := h.1.length_eq
      simpa using this
    refine ⟨by simpa using (hlen ▸ hi), ?_⟩
    have hperm : ((order block).toList.map (Spec.Bwt.rotation block.data.toList)).Perm
        ((List.range block.data.toList.length).map (Spec.Bwt.rotation block.data.toList)) := by
      simpa using h.1.map (Spec.Bwt.rotation block.data.toList)
    rw [Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _ hperm h.2]
    have h1 : (order block)[i]? = some 0 := by rw [Array.getElem?_eq_getElem hi, hz]
    simp [Spec.Bwt.rotation, h1]

/-- `FallbackSort.sort` sorts the rotations of every nonempty block. -/
def FallbackSortSorts : Prop :=
  ∀ block : ByteArray, 0 < block.size → SortsRotations block (FallbackSort.sort block)

/-- `MainSort.sort?` sorts the rotations of every block it returns an order for, among the blocks
of 10000 to 900000 bytes: `BZ2_blockSort` calls `mainSort` only for blocks of 10000 bytes or more
(`blocksort.c:1044`, `blocksort.c:1068`), and the fallback sort when `mainSort` runs out of its
budget (`blocksort.c:1075-1080`); no block has more than 900000 bytes. -/
def MainSortSorts : Prop :=
  ∀ (block : ByteArray) (o : Array Nat), 10000 ≤ block.size → block.size ≤ 900000 →
    MainSort.sort? block = some o → SortsRotations block o

/-- For a block of fewer than 10000 bytes, `order` is the fallback sort's (`blocksort.c:1044-1045`),
so `FallbackSortSorts` is all it takes. -/
theorem sortsRotations_order_of_lt (hF : FallbackSortSorts) (block : ByteArray)
    (hn : 0 < block.size) (hs : block.size < 10000) : SortsRotations block (order block) := by
  unfold order
  simp only [hs, ↓reduceIte]
  exact hF block hn

/-- If both sorts sort the rotations, so does `order`, for a block of at most 900000 bytes. -/
theorem sortsRotations_order (hF : FallbackSortSorts) (hM : MainSortSorts) (block : ByteArray)
    (hn : 0 < block.size) (hmax : block.size ≤ 900000) : SortsRotations block (order block) := by
  unfold order
  by_cases hs : block.size < 10000
  · simp only [hs, ↓reduceIte]
    exact hF block hn
  · simp only [hs, ↓reduceIte]
    rcases hm : MainSort.sort? block with _ | o
    · exact hF block hn
    · exact hM block o (by omega) hmax hm

/-- Every byte of the specification's last column is a byte of the block: the column is the
last byte of rotations of the block. -/
theorem mem_of_mem_bwt (block : List UInt8) (x : UInt8) (hx : x ∈ Spec.Bwt.bwt block) :
    x ∈ block := by
  unfold Spec.Bwt.bwt at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  have hr' := (Bzip2.Proofs.Bwt.Rotations.sortedRotations_perm block).mem_iff.1 hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr'
  have hne : block ≠ [] := by
    intro h
    subst h
    simp at hi
  have hrot : (Spec.Bwt.rotation block i) ≠ [] := by
    intro h
    apply hne
    have : (block.rotate i).length = 0 := by simpa [Spec.Bwt.rotation] using congrArg List.length h
    simpa using this
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hrot, Option.getD_some]
  exact (List.rotate_perm block i).mem_iff.1 (List.getLast_mem hrot)

end Bzip2.Proofs.Compress.Exact
