import Bzip2.Oracle.Compress.ExactBwt
import Bzip2.Proofs.Bwt

/-!
# The stream writer's transform: the exact BWT

`Stream.writeBlock` takes a block's last column and its `origPtr` from `ExactBwt.bwt`, which
follows `BZ2_blockSort` (`blocksort.c:1031-1089`): the column is the sorted rotations' last
column, and the pointer is the row where C's own sort (`fallbackSort` or `mainSort`,
`blocksort.c:1044-1081`) put rotation 0 (`blocksort.c:1083-1088`).

* `bwt_fst`: the column is the one `Compress.Bwt.bwt` computes, hence (`Bwt.bwt_eq_spec`) the
  specification's `Spec.Bwt.bwt` of the block.
* `bwt_snd_of_aperiodic`: on a block that is its own root (`Compress.Bwt.rootSize block` is the
  block's size, the block is not a repetition of a shorter one) `ExactBwt.bwt` returns
  `Compress.Bwt.bwt`'s pointer; with `Bwt.bwt_eq_spec` this is `pointsAtBlock_of_aperiodic`:
  the pointer points at the block (`PointsAtBlock`).
* `mem_of_mem_bwt`: every byte of the last column is a byte of the block.

What is not proved here: on a periodic block the pointer is `ExactBwt.bwt`'s `findIdx?` over the
order its copies of the C sorts return (`FallbackSort.sort`, `MainSort.sort?`), and that
`PointsAtBlock` holds for it needs those two sorts to sort the rotations. That is a
hypothesis of the end result (`Bzip2.Proofs.Compress.valid`), to be discharged by proving
those sorts correct.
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
