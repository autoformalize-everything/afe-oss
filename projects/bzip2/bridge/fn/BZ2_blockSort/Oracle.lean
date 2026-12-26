import fn.BZ2_blockSort.Aperiodic
import Bzip2.Proofs.StreamInvariance.Sort

/-!
# The order in `ptr`, against the Oracle's `ExactBwt.bwt`

`BZ2_blockSort` leaves in `ptr` the order `orderW wf w`: the fallback sort's for a block below 10000
bytes or after a spent budget, and else the main sort's. `ExactBwt.bwt w wf` returns the last column
and a pointer. For any order `p` that sorts the rotations of `w` (`SortsRotations`):
* `last_column`: the byte before the rotation of row `i` is the Oracle's last column at `i`;
* `row_isOrigPtr`: the first row `t` of 0 in `p` is a valid `origPtr` in the sense of the Spec.

`row_eq_oracle`: for `p = orderW wf w`, `t` is the Oracle's pointer. On a block that repeats a
shorter one the Oracle searches the same order. On any other block it returns `Bwt.bwt`'s pointer,
a valid `origPtr`, and only one row is valid (`isOrigPtr_unique`).
-/

namespace Bzip2.Bridge.Fn.BZ2_blockSort

open Bzip2.Oracle.Compress
open Bzip2.Proofs.Compress.Exact (SortsRotations)
open Bzip2.Proofs.StreamInvariance.Sort (orderW sortsRotations_orderW bwt_snd_of_aperiodicW
  bwt_snd_of_periodicW)
open Bzip2.Spec.Bwt (rotation sortedRotations IsOrigPtr)

variable {w : ByteArray} {wf : Nat} {p : Array Nat} {t : Nat}

theorem sorted_eq (h : SortsRotations w p) :
    sortedRotations w.data.toList = p.toList.map (rotation w.data.toList) :=
  Bzip2.Proofs.Bwt.Rotations.eq_sortedRotations _ _
    (by simpa using h.1.map (rotation w.data.toList)) h.2

theorem bwt_fst (w : ByteArray) (wf : Nat) : (ExactBwt.bwt w wf).1 = (Bwt.bwt w).1 := by
  unfold ExactBwt.bwt
  simp only [Id.run]
  split <;> rfl

/-- The last byte of a rotation is the one before its start. -/
theorem rotation_last (b : List UInt8) (v : Nat) (hv : v < b.length) :
    (rotation b v).getLastD 0 = b[(v + b.length - 1) % b.length]'(Nat.mod_lt _ (by omega)) := by
  have hne : rotation b v ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [rotation] at this
    subst this; simp at hv
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne, Option.getD_some,
    List.getLast_eq_getElem]
  simp only [rotation, List.getElem_rotate, List.length_rotate]
  congr 2
  omega

/-- **The last column.** `block[(ptr[i] + nblock - 1) % nblock]` is the Oracle's last column at
`i`. -/
theorem last_column (h : SortsRotations w p) (i : Nat) (hi : i < w.size) :
    ∃ hp : i < p.size, (ExactBwt.bwt w wf).1.data.toList[i]? =
      some (w.data.toList[(p[i] + w.size - 1) % w.size]'(by
        simpa using Nat.mod_lt _ (by omega))) := by
  have hl : p.size = w.size := by simpa using h.1.length_eq
  have hlt : p[i] < w.size := List.mem_range.1
    (h.1.mem_iff.1 (Array.mem_toList_iff.2 (Array.getElem_mem (by omega))))
  refine ⟨by omega, ?_⟩
  rw [bwt_fst, (Bzip2.Proofs.Bwt.bwt_eq_spec w).1, Bzip2.Spec.Bwt.bwt, sorted_eq h]
  have hp : i < p.size := by omega
  simp only [List.map_map, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_eq_getElem hp, Option.map_some, Function.comp]
  rw [rotation_last _ _ (by simpa using hlt)]
  simp

/-- **`origPtr` is valid**: the row of 0 is the block's row in the Spec's sorted rotations. -/
theorem row_isOrigPtr (h : SortsRotations w p) (ht : p.findIdx? (· == 0) = some t) :
    IsOrigPtr w.data.toList t := by
  obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 ht
  have hl : p.size = w.size := by simpa using h.1.length_eq
  have h0 : p[t] = 0 := by simpa using h2
  refine ⟨by simpa using hl ▸ h1, ?_⟩
  rw [sorted_eq h]
  simp [Array.getElem?_eq_getElem h1, h0, rotation]

/-- **The first row of 0 is the Oracle's pointer.** -/
theorem row_eq_oracle (hn : 0 < w.size) (hn' : w.size ≤ 900000)
    (ht : (orderW wf w).findIdx? (· == 0) = some t) : (ExactBwt.bwt w wf).2 = t := by
  by_cases hr : Bwt.rootSize w = w.size
  · rw [bwt_snd_of_aperiodicW wf w hr]
    exact isOrigPtr_unique w hr ((Bzip2.Proofs.Bwt.bwt_eq_spec w).2 hn)
      (row_isOrigPtr (sortsRotations_orderW wf w hn hn') ht)
  · rw [bwt_snd_of_periodicW wf w (by omega) hr, ht]
    rfl

/-- An order of the rotations holds 0 in some row. -/
theorem zero_row (hw : 0 < w.size) (hp : SortsRotations w p) :
    ∃ t, p.findIdx? (· == 0) = some t ∧ ∃ h : t < p.size, p[t] = 0 ∧
      ∀ j (hj : j < t), p[j]'(by omega) ≠ 0 := by
  have h0 : 0 ∈ p := by
    rw [← Array.mem_toList_iff, hp.1.mem_iff]; exact List.mem_range.2 hw
  rcases hf : p.findIdx? (· == 0) with _ | t
  · rw [Array.findIdx?_eq_none_iff] at hf
    exact absurd (hf 0 h0) (by simp)
  · obtain ⟨h, h1, h2⟩ := Array.findIdx?_eq_some_iff_getElem.1 hf
    exact ⟨t, rfl, h, by simpa using h1, fun j hj => by simpa using h2 j hj⟩

end Bzip2.Bridge.Fn.BZ2_blockSort
