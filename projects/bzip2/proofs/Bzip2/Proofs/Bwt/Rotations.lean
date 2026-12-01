import Bzip2.Spec.Bwt
import Mathlib.Data.List.Rotate

/-!
# The sorted rotations of a block

Facts about the spec's forward transform: the order `Spec.Bwt.le` on byte strings
(lexicographic, unsigned bytes) is total, transitive and antisymmetric, so the
insertion sort in `Spec.Bwt.sortedRotations` gives the one sorted arrangement of the rotations
(`eq_sortedRotations`): any list of the rotations in that order is it. Every row is a rotation,
so it is as long as the block, and the last column `Spec.Bwt.bwt` has one byte per row.

Choices: the relation's properties are instances (`Std.Total`, `IsTrans`, `Std.Antisymm`), the
form Mathlib's sorting lemmas take them in.
-/

namespace Bzip2.Proofs.Bwt.Rotations

open Bzip2 Bzip2.Spec.Bwt

theorem le_iff (x y : List UInt8) : le x y ↔ key x ≤ key y := Iff.rfl

theorem le_total (x y : List UInt8) : le x y ∨ le y x := List.le_total (key x) (key y)

theorem le_trans {x y z : List UInt8} (h₁ : le x y) (h₂ : le y z) : le x z :=
  List.le_trans (l₂ := key y) h₁ h₂

theorem key_injective : Function.Injective key := by
  intro x y h
  exact List.map_injective_iff.2 (fun a b h => UInt8.toNat_inj.1 h) h

theorem le_antisymm {x y : List UInt8} (h₁ : le x y) (h₂ : le y x) : x = y :=
  key_injective (Std.le_antisymm (α := List ℕ) h₁ h₂)

theorem le_refl (x : List UInt8) : le x x := List.le_refl (key x)

/-- A string is below another that starts with a larger byte. -/
theorem le_cons_of_lt (a a' : UInt8) (x y : List UInt8) (h : a < a') :
    le (a :: x) (a' :: y) := by
  have hk : key (a :: x) < key (a' :: y) :=
    List.cons_lt_cons_of_lt (UInt8.lt_iff_toNat_lt.1 h)
  exact List.le_of_lt hk

/-- Dropping the last byte of two strings of one length keeps their order. -/
theorem le_dropLast (x y : List UInt8) (hlen : x.length = y.length) (hxy : le x y) :
    le x.dropLast y.dropLast := by
  rcases List.eq_nil_or_concat x with hx | ⟨x', c, rfl⟩
  · subst hx
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst hy
    exact le_refl _
  rcases List.eq_nil_or_concat y with hy | ⟨y', d, rfl⟩
  · subst hy
    simp at hlen
  have hl : (key x').length = (key y').length := by simpa [key] using hlen
  have h : key x' ++ [c.toNat] ≤ key y' ++ [d.toNat] := by simpa [le, key] using hxy
  rw [List.append_le_append_iff_of_length_eq hl] at h
  simp only [List.concat_eq_append, List.dropLast_concat]
  rcases h with h | ⟨h, -⟩
  · exact List.le_of_lt h
  · change key x' ≤ key y'
    rw [h]
    exact List.le_refl _

/-- Putting one byte in front of two strings keeps their order. -/
theorem le_cons (a : UInt8) (x y : List UInt8) (h : le x y) : le (a :: x) (a :: y) := by
  change key (a :: x) ≤ key (a :: y)
  simp only [key, List.map_cons]
  exact (List.cons_le_cons_iff).2 (Or.inr ⟨rfl, h⟩)

instance : Std.Total Spec.Bwt.le := ⟨le_total⟩
instance : IsTrans (List UInt8) Spec.Bwt.le := ⟨fun _ _ _ => le_trans⟩
instance : Std.Antisymm Spec.Bwt.le := ⟨fun _ _ => le_antisymm⟩

/-- The rows are the rotations, rearranged. -/
theorem sortedRotations_perm (b : List UInt8) :
    (sortedRotations b).Perm ((List.range b.length).map (rotation b)) :=
  List.perm_insertionSort _ _

/-- The rows are in order. -/
theorem sortedRotations_pairwise (b : List UInt8) : (sortedRotations b).Pairwise le :=
  List.pairwise_insertionSort le _

/-- Any list of the rotations in order is the sorted rotations. -/
theorem eq_sortedRotations (b : List UInt8) (l : List (List UInt8))
    (hp : l.Perm ((List.range b.length).map (rotation b))) (hs : l.Pairwise le) :
    sortedRotations b = l :=
  List.Perm.eq_of_pairwise' (sortedRotations_pairwise b) hs
    ((sortedRotations_perm b).trans hp.symm)

theorem length_sortedRotations (b : List UInt8) : (sortedRotations b).length = b.length := by
  simp [sortedRotations]

theorem length_of_mem_sortedRotations (b r : List UInt8) (h : r ∈ sortedRotations b) :
    r.length = b.length := by
  rw [(sortedRotations_perm b).mem_iff] at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp [rotation]

/-- The last column has one byte per row. -/
theorem length_bwt (b : List UInt8) : (bwt b).length = b.length := by
  simp [bwt, length_sortedRotations]

/-- Byte `r` of the last column is the last byte of row `r`. -/
theorem bwt_getD (b : List UInt8) (r : Nat) (hr : r < b.length) :
    (bwt b).getD r 0 = ((sortedRotations b).getD r []).getLastD 0 := by
  simp [bwt, List.getD_eq_getElem?_getD, hr, length_sortedRotations]

/-- Row `r` of the sorted rotations, as a list access that cannot fail. -/
theorem getD_sortedRotations (b : List UInt8) (r : Nat) (hr : r < b.length) :
    (sortedRotations b).getD r [] =
      (sortedRotations b)[r]'(by rw [length_sortedRotations]; exact hr) := by
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_sortedRotations]; exact hr :
      r < (sortedRotations b).length)]

/-- Every row is as long as the block. -/
theorem length_getD_sortedRotations (b : List UInt8) (r : Nat) (hr : r < b.length) :
    ((sortedRotations b).getD r []).length = b.length := by
  rw [getD_sortedRotations b r hr]
  exact length_of_mem_sortedRotations b _ (List.getElem_mem _)

/-- A pointer to the original rotation passes the decoder's range check. -/
theorem validInput_of_isOrigPtr (b : List UInt8) (p : Nat) (hp : IsOrigPtr b p) :
    ValidInput (bwt b) p := by
  simpa only [ValidInput, length_bwt] using hp.1

/-- Every nonempty block occurs among its sorted rotations, at a valid original row. -/
theorem exists_origPtr (b : List UInt8) (hb : 0 < b.length) : ∃ p, IsOrigPtr b p := by
  have hm : b ∈ sortedRotations b := by
    rw [(sortedRotations_perm b).mem_iff, List.mem_map]
    exact ⟨0, List.mem_range.mpr hb, by simp [rotation]⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hm
  obtain ⟨hbound, _⟩ := List.getElem?_eq_some_iff.mp hp
  refine ⟨p, ?_, hp⟩
  simpa [length_sortedRotations] using hbound

end Bzip2.Proofs.Bwt.Rotations
