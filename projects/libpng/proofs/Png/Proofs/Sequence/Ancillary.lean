import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Palette
import Png.Decoder.Sequence
import Png.Spec.Palette
import Png.Spec.Quirks
import Png.Spec.Sequence
import Png.Proofs.Chunk
import Png.Proofs.Header
import Png.Proofs.Sequence.State
import Png.Proofs.Sequence.Table

/-!
# Agreement on known ancillary chunks

For each static-image ancillary row, both steps enforce the same placement and multiplicity
rules (`png-3.md §5.6`). The comparison uses the progressive reader's check order in the
default build, where placement and multiplicity can cause a chunk to be skipped before its CRC
is read (`pngrutil.c:3147-3161`, `pngrutil.c:3212-3215`). With duplicate recovery enabled, an
invalid tRNS can remain in the models' output for later decoding while leaving its slot open.
-/

namespace Png.Proofs.Sequence.Ancillary

open Png.Spec (Quirks)
open Png.Spec.Sequence (Row name row?)
open Png.Proofs.Sequence.State
open Png.Proofs.Sequence.Table (toPlacement placementRow_some)
open Png.Decoder.Sequence (placement readAncillary keepRow trnsType bkgdType exifType)
open Png.Proofs.Header (toSpec dispositionToSpec)

local notation "DState" => Png.Decoder.Sequence.State
local notation "SState" => Png.Spec.Sequence.State

private theorem row_facts {t : List UInt8} {r : Row} (hr : row? t = some r) :
    r.type = t ∧ r.lateInLibpng = (t == name "eXIf") ∧
      (r.lateInLibpng = true → r.place = .beforeIdat) ∧
      (isTrnsBkgd t = true → r.place = .afterPlte) := by
  have ht : r.type = t := beq_iff_eq.mp (List.find?_some (p := fun a : Row => a.type == t) hr)
  refine ⟨ht, ?_⟩
  rw [← ht]
  have hall : Spec.Sequence.placements.all (fun a =>
      (a.lateInLibpng == (a.type == name "eXIf")) &&
      (!a.lateInLibpng || a.place == .beforeIdat) &&
      (!isTrnsBkgd a.type || a.place == .afterPlte)) = true := by decide +kernel
  have h := List.all_eq_true.mp hall r (List.mem_of_find?_eq_some hr)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, fun hlate => h.1.2.resolve_left (by simp [hlate]),
    fun hspecial => h.2.resolve_left (by simp [hspecial])⟩

private theorem misplaced_eq (q : Quirks) {d : DState} {s : SState}
    (hm : Matches q d s) (h : Png.Decoder.Header.Header) {t : List UInt8} {r : Row}
    (hr : row? t = some r) :
    let p := toPlacement r
    (((p.beforePlte && d.palette.isSome) || (p.beforeIdat && d.hasIdat) ||
      (p.afterPlte && (p.needsPlte || h.colorType == 3) && d.palette.isNone) ||
      (p.afterIdat && !d.hasIdat)) && !(q.allowMisplacedAncillary && t == exifType)) =
      Spec.Sequence.misplaced q s (toSpec h) r := by
  obtain ⟨_, hlate, hplace, _⟩ := row_facts hr
  have he : exifType = name "eXIf" := by cbv
  rw [he, ← hlate]
  unfold Spec.Sequence.misplaced
  rw [hm.hasPlte, ← hm.hasIdat]
  change _ = (match (if q.allowMisplacedAncillary && r.lateInLibpng then _ else r.place) with
    | .first | .last | .idat => false
    | .beforeIdat => d.hasIdat
    | .beforePlte => d.hasIdat || d.palette.isSome
    | .afterPlte => d.hasIdat ||
        ((r.type == name "hIST" || h.colorType == 3) && !d.palette.isSome)
    | .anywhere => false)
  rw [Option.not_isSome]
  cases hl : r.lateInLibpng
  · cases hp : r.place <;> simp +decide [toPlacement, hp, beq_eq_decide, Bool.or_comm]
  · have hp := hplace hl
    cases q.allowMisplacedAncillary <;> simp +decide [toPlacement, hp, beq_eq_decide]

private theorem repeat_check (allow multiple seen accepted : Bool)
    (hs : accepted = true → seen = true) (drop keep : Spec.Sequence.Step) :
    (if !multiple && seen then
      if !allow then none else if accepted then drop else keep
    else keep) =
    (if ((if allow then accepted else seen) && !multiple) then
      if allow then drop else none
    else keep) := by
  cases allow <;> cases multiple <;> cases seen <;> cases accepted <;> simp_all

private theorem ancillary_record (q : Quirks) {d : DState} {s : SState}
    (hm : Matches q d s) (h : Decoder.Header.Header) (hh : d.header = some h)
    (c : Decoder.Chunk.Chunk) {i : Nat} {r : Row} (hr : row? c.type = some r)
    (hi : placement[i]? = some (toPlacement r)) (hmp : Spec.Sequence.misplaced q s (toSpec h) r =
      false) :
    let ok := if r.type == name "tRNS" then
      match Spec.Palette.trns q (toSpec h) (s.palette.getD []) c.data with
      | .keep _ => true
      | _ => false
    else if r.type == name "bKGD" then Spec.Palette.bkgd q (toSpec h) c.data
    else true
    StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) c
      (if c.type == trnsType then
        let ok := match Decoder.Palette.trns q h (d.palette.getD []) c.data with
          | .keep _ => true
          | _ => false
        some ({ keepRow d i (ok || !q.allowDuplicateAncillary) with
          sawTrnsBkgd := true, acceptedTrnsBkgd := d.acceptedTrnsBkgd || ok }, true)
      else if c.type == bkgdType then
        let ok := Decoder.Palette.bkgd q h c.data
        some ({ keepRow d i (ok || !q.allowDuplicateAncillary) with
          sawTrnsBkgd := true, acceptedTrnsBkgd := d.acceptedTrnsBkgd || ok }, ok)
      else some (keepRow d i true, true))
      (some ({ s with seen := r.type :: s.seen,
                      accepted := if ok then r.type :: s.accepted else s.accepted },
        if r.type == name "bKGD" && !ok then none else some (Chunk.toSpec c))) := by
  obtain ⟨ht, _, _, hspecial⟩ := row_facts hr
  have hb (hb : blocked d = true) : isTrnsBkgd c.type = false := by
    by_contra hn
    have hs := hspecial (Bool.eq_true_of_not_eq_false hn)
    have ⟨hc, hp⟩ : h.colorType = 3 ∧ d.palette.isNone = true := by
      simpa [blocked, hh] using hb
    have hlate : r.lateInLibpng = false := by
      cases hl : r.lateInLibpng
      · rfl
      · exact (by simpa [hl, hs] using (row_facts hr).2.2.1 : False).elim
    have hpn : d.palette = none := Option.isNone_iff_eq_none.mp hp
    simp [Spec.Sequence.misplaced, hs, hlate, hm.hasPlte, toSpec, hc, hpn] at hmp
  have hrec (ok : Bool) := hm.record hi ok (by simpa only [toPlacement, ht] using hb)
  have htr : trnsType = name "tRNS" := by cbv
  have hbg : bkgdType = name "bKGD" := by cbv
  simp only [ht, htr, hbg] at hrec ⊢
  by_cases ht' : (c.type == name "tRNS") = true
  · have hb' : (c.type == name "bKGD") = false := by
      rw [beq_iff_eq.mp ht']
      decide +kernel
    have hc : Spec.Palette.trns q (toSpec h) (s.palette.getD []) c.data =
        dispositionToSpec (Decoder.Palette.trns q h (d.palette.getD []) c.data) := by
      rw [← hm.palette, Png.Proofs.Header.decoder_trns_eq_spec]
    rw [hc]
    cases Decoder.Palette.trns q h (d.palette.getD []) c.data <;>
      simp only [ht', hb', ↓reduceIte, dispositionToSpec, Bool.false_and, Bool.false_eq_true,
        StepMatches, and_true] <;>
      first
      | simpa [record, toPlacement, ht, isTrnsBkgd, ht', hb'] using hrec true
      | simpa [record, toPlacement, ht, isTrnsBkgd, ht', hb'] using hrec false
  · have ht'' := Bool.eq_false_of_not_eq_true ht'
    by_cases hb' : (c.type == name "bKGD") = true
    · rw [← Png.Proofs.Header.decoder_bkgd_eq_spec]
      cases Decoder.Palette.bkgd q h c.data <;>
        simp only [ht'', hb', ↓reduceIte, Bool.false_eq_true, Bool.true_and,
          Bool.not_false, Bool.not_true, StepMatches, and_true]
      · simpa [record, toPlacement, ht, isTrnsBkgd, ht'', hb'] using hrec false
      · simpa [record, toPlacement, ht, isTrnsBkgd, ht'', hb'] using hrec true
    · have hb'' := Bool.eq_false_of_not_eq_true hb'
      simp only [ht'', hb'', Bool.false_eq_true, ↓reduceIte, Bool.false_and, StepMatches,
        and_true]
      simpa [record, toPlacement, ht, isTrnsBkgd, ht'', hb'', keepRow] using hrec true

theorem read_ancillary_matches {q : Quirks} {d : DState} {s : SState}
    (hm : Matches q d s) {h : Decoder.Header.Header} (hh : d.header = some h)
    (c : Decoder.Chunk.Chunk) {i : Nat} {r : Row} (hr : row? c.type = some r)
    (hi : placement[i]? = some (toPlacement r)) :
    StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) c
      (readAncillary q d h c i (toPlacement r))
      (Spec.Sequence.ancillaryStep q s (toSpec h) (Chunk.toSpec c)) := by
  have hsub : s.accepted.contains r.type = true → s.seen.contains r.type = true := by
    simpa only [List.contains_iff_mem] using
      (fun h : r.type ∈ s.accepted => hm.accepted_subset h)
  have hrow := hm.row_seen i (toPlacement r) hi
  change rowBit d.seen i = _ at hrow
  have hrecord := ancillary_record q hm h hh c hr hi
  have hdrop := drop_matches (q := q) (c := c)
    (R := fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) ⟨hm, rfl⟩
  unfold readAncillary Spec.Sequence.ancillaryStep
  simp only [Chunk.toSpec, hr]
  rw [repeat_check _ _ _ _ hsub, misplaced_eq q hm h hr]
  have hrep :
      (rowBit d.seen i &&
        (match (toPlacement r).multiple with
          | .no => true | .yes => false | .afterIdat => !d.hasIdat)) =
      ((if q.allowDuplicateAncillary then s.accepted.contains r.type
        else s.seen.contains r.type) && !r.multiple) := by
    rw [hrow]
    have hmultiplicity :
        (match (toPlacement r).multiple with
          | .no => true | .yes => false | .afterIdat => !d.hasIdat) = !r.multiple := by
      cases hrm : r.multiple <;> simp [toPlacement, hrm]
    rw [hmultiplicity]
    cases q.allowDuplicateAncillary <;> rfl
  rw [show ((d.seen >>> i.toUInt64) &&& 1 == 1) = rowBit d.seen i from rfl]
  erw [hrep]
  by_cases hcrc : c.crcOk = true
  · simp only [Chunk.toSpec, hcrc] at hrecord hdrop
    simp only [hcrc, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hmis : Spec.Sequence.misplaced q s (toSpec h) r = true
    · simp only [hmis, ↓reduceIte]
      split <;> trivial
    · simp only [hmis, Bool.false_eq_true, ↓reduceIte]
      by_cases hrepeat : ((if q.allowDuplicateAncillary then s.accepted.contains r.type
          else s.seen.contains r.type) && !r.multiple) = true
      · simp only [hrepeat, ↓reduceIte]
        split <;> trivial
      · simp only [hrepeat, Bool.false_eq_true, ↓reduceIte]
        exact hrecord (Bool.eq_false_of_not_eq_true hmis)
  · have hcf := Bool.eq_false_of_not_eq_true hcrc
    by_cases hq : q.ignoreAncillaryCrc = true
    · simp only [hcf, hq, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Decoder.Sequence.dropChunk, Spec.Sequence.dropChunk]
      split_ifs <;> trivial
    · have hqf := Bool.eq_false_of_not_eq_true hq
      simp only [hcf, hqf, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        Spec.Sequence.dropChunk]
      split_ifs <;> trivial

end Png.Proofs.Sequence.Ancillary
