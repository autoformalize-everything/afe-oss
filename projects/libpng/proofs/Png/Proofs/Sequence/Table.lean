import Png.Decoder.Sequence
import Png.Spec.Chunk
import Png.Spec.Sequence

/-!
# Agreement on the chunk placement tables

For the static-image rules of `png-3.md §5.6` (Table 7), the decoder dispatches critical chunks
separately and treats APNG chunks as unknown (`png-3.md §13.1`). The remaining decoder rows
match the spec's names, placement constraints and multiplicities. The eXIf exception models
the progressive reader in the default build, whose dispatch row has no before-IDAT constraint
(`pngrutil.c:3066`).
-/

namespace Png.Proofs.Sequence.Table

open Png.Decoder.Sequence (Placement placement placementRow isApng)
open Png.Spec.Sequence (Row Place row? placements name)
open Png.Spec.Chunk (IDAT IEND)

/-- A spec ancillary row expressed with the decoder's flags. The `needsPlte` flag captures
the hIST requirement that a PLTE be present (`png-3.md §11.3.4.2`). -/
def toPlacement (r : Row) : Placement :=
  { type := r.type
    multiple := if r.multiple then .yes else .no
    beforePlte := r.place == .beforePlte
    beforeIdat := r.place == .beforeIdat || r.place == .beforePlte || r.place == .afterPlte
    afterPlte := r.place == .afterPlte
    needsPlte := r.type == name "hIST"
    afterIdat := false }

private theorem placements_agree :
    placement.toList.filter (fun p => !isApng p.type) =
      (placements.drop 4).map toPlacement := by
  cbv

theorem row?_eq_ancillary {t : List UInt8} (hh : t ≠ name "IHDR") (hp : t ≠ name "PLTE")
    (hd : t ≠ IDAT) (he : t ≠ IEND) :
    row? t = (placements.drop 4).find? (fun r => r.type == t) := by
  have h : placements =
      [placements[0], placements[1], placements[2], placements[3]] ++ placements.drop 4 := rfl
  unfold row?
  conv_lhs => rw [h]
  simp only [List.cons_append, List.nil_append, List.find?_cons]
  have hh' : (name "IHDR" == t) = false := by simpa using Ne.symm hh
  have hp' : (name "PLTE" == t) = false := by simpa using Ne.symm hp
  have hd' : (IDAT == t) = false := by simpa using Ne.symm hd
  have he' : (IEND == t) = false := by simpa using Ne.symm he
  simp only [show placements[0].type = name "IHDR" from rfl,
    show placements[1].type = name "PLTE" from rfl, show placements[2].type = IDAT by cbv,
    show placements[3].type = IEND by cbv, hh', hp', hd', he']

theorem row?_map_toPlacement {t : List UInt8} (hh : t ≠ name "IHDR") (hp : t ≠ name "PLTE")
    (hd : t ≠ IDAT) (he : t ≠ IEND) :
    (row? t).map toPlacement = if isApng t then none else (placementRow t).map Prod.snd := by
  rw [row?_eq_ancillary hh hp hd he]
  change ((placements.drop 4).find? ((fun p : Placement => p.type == t) ∘ toPlacement)).map
    toPlacement = _
  rw [← List.find?_map, ← placements_agree, List.find?_filter]
  have test (p : Placement) : (!isApng p.type && p.type == t) = (!isApng t && p.type == t) := by
    by_cases h : p.type = t
    · rw [h]
    · have hf : (p.type == t) = false := by simpa using h
      simp only [hf, Bool.and_false]
  change (placement.toList.find? (fun p => !isApng p.type && p.type == t)) = _
  simp only [test]
  cases isApng t
  · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    rw [Array.find?_toList, Array.find?_eq_bind_findIdx?_getElem?]
    unfold placementRow
    cases placement.findIdx? (fun p => p.type == t) with
    | none => rfl
    | some i => cases hp : placement[i]? <;> simp [hp]
  · simp

theorem placementRow_some {t : List UInt8} {i : Nat} {p : Placement}
    (h : placementRow t = some (i, p)) :
    placement[i]? = some p ∧ p.type = t := by
  unfold placementRow at h
  split at h
  · next j hj =>
    cases hg : placement[j]? with
    | none => simp [hg] at h
    | some a =>
      simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ht := Array.of_findIdx?_eq_some hj
      exact ⟨hg, by simpa [hg] using ht⟩
  · contradiction

theorem placement_index_lt {i : Nat} {p : Placement} (h : placement[i]? = some p) :
    i < 64 := by
  obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp h
  exact Nat.lt_trans hi (by decide)

theorem placement_type_eq {i j : Nat} {p r : Placement}
    (hi : placement[i]? = some p) (hj : placement[j]? = some r) :
    p.type = r.type ↔ i = j := by
  have hn : (placement.toList.map Placement.type).Nodup := by decide +kernel
  have hmi : (placement.toList.map Placement.type)[i]? = some p.type := by
    simp [List.getElem?_map, Array.getElem?_toList, hi]
  have hmj : (placement.toList.map Placement.type)[j]? = some r.type := by
    simp [List.getElem?_map, Array.getElem?_toList, hj]
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hmi
  simpa only [hmi, hmj, Option.some.injEq] using (hn.getElem?_inj (j := j) hlt)

theorem placement_type_ne_plte {i : Nat} {p : Placement} (h : placement[i]? = some p) :
    p.type ≠ name "PLTE" := by
  have hall : placement.toList.all (fun r => r.type != name "PLTE") = true := by
    decide +kernel
  have hm : p ∈ placement.toList := by
    exact List.mem_of_getElem? (by simpa only [Array.getElem?_toList] using h)
  exact bne_iff_ne.mp (List.all_eq_true.mp hall p hm)

end Png.Proofs.Sequence.Table
