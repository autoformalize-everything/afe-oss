import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Sequence
import Png.Spec.Chunk
import Png.Spec.Quirks
import Png.Spec.Sequence
import Png.Oracle.Dispatch
import Png.Proofs.Chunk
import Png.Proofs.Header
import Png.Proofs.Sequence.Table
import Png.Proofs.Sequence.State
import Png.Proofs.Sequence.Critical
import Png.Proofs.Sequence.Ancillary

/-!
# Agreement of the decoder and spec on PNG chunk order

The one-pass decoder and the spec agree for every `Quirks` on the chunk ordering, multiplicity and
CRC rules modelled from `png-3.md §5.6` (Table 7), `png-3.md §11.2` and `png-3.md §13.1`.
The comparison uses `CheckOrder.libpng`, modelled on the progressive reader with the default
`pnglibconf.h` configuration. Its dispatcher checks placement and duplicates before the CRC
of a skipped ancillary chunk (`pngrutil.c:3147-3161`, `pngrutil.c:3212-3215`). A non-IDAT chunk
ends the IDAT run even when the chunk is ignored (`pngpread.c:232-238`).

The proof relates the states after each chunk and uses the existing conversion of decoder
chunks and headers. The decoder's reversed accumulator becomes a prefix of the spec's output.
IEND is checked separately because it terminates both loops and requires an empty suffix.
-/

namespace Png.Proofs.Sequence

open Png.Spec (Quirks)
open Png.Spec.Chunk (IDAT IEND)
open Png.Spec.Sequence (name row? isAncillary)
open Png.Decoder.Sequence (ihdrType plteType isApng isCritical placementRow)
open Png.Decoder.Chunk (Chunk idatType iendType)
open Png.Proofs.Sequence.State
open Png.Proofs.Sequence.Table (toPlacement row?_map_toPlacement placementRow_some)
open Png.Proofs.Sequence.Critical (plte_matches idat_matches)
open Png.Proofs.Sequence.Ancillary (read_ancillary_matches)

local notation "DState" => Png.Decoder.Sequence.State
local notation "SState" => Png.Spec.Sequence.State
local notation "C" => Png.Proofs.Chunk.toSpec
local notation "H" => Png.Proofs.Header.toSpec

private theorem ihdr_type : ihdrType = name "IHDR" := by cbv
private theorem plte_type : plteType = name "PLTE" := by cbv
private theorem idat_type : idatType = IDAT := rfl
private theorem iend_type : iendType = IEND := rfl

private theorem not_critical_eq_ancillary (t : List UInt8) : (!isCritical t) = isAncillary t := by
  cases t <;> rfl

private theorem known_critical_ne {t : List UInt8} (ha : isAncillary t = true) :
    t ≠ name "IHDR" ∧ t ≠ name "PLTE" ∧ t ≠ IDAT ∧ t ≠ IEND := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (intro h; subst t; have hab : false = true := (by decide +kernel : false = _).trans ha
     exact Bool.noConfusion hab)

private theorem unknown_test {t : List UInt8} (hh : t ≠ name "IHDR") (hp : t ≠ name "PLTE")
    (hd : t ≠ IDAT) (he : t ≠ IEND) :
    (isApng t || (placementRow t).isNone) = (row? t).isNone := by
  have h := congrArg Option.isNone (row?_map_toPlacement hh hp hd he)
  simp only [Option.isNone_map] at h
  cases ha : isApng t <;> simpa [ha] using h.symm

private theorem unknown_crc (q : Quirks) (ct : Option Nat) (c : Chunk)
    (hh : c.type ≠ name "IHDR") (hp : c.type ≠ name "PLTE")
    (hd : c.type ≠ IDAT) (he : c.type ≠ IEND) :
    Spec.Sequence.crcRule q ct (C c) =
      if c.crcOk then some true
      else if isAncillary c.type && q.ignoreAncillaryCrc then some false else none := by
  simp [Spec.Sequence.crcRule, Chunk.toSpec, hh, hp, hd, he]

/-- The decoder's IDAT flag update after a successful step. -/
private def finishStep (c : Chunk) (r : Decoder.Sequence.Step) : Decoder.Sequence.Step :=
  match r with
  | some (st', k) =>
    some (if c.type != idatType && st'.hasIdat then { st' with afterIdat := true } else st', k)
  | none => none

private theorem close_matches {q : Quirks} {c : Chunk} {d : Decoder.Sequence.Step}
    {s : Spec.Sequence.Step} {phase : Spec.Sequence.Phase}
    (hm : StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = phase) c d s)
    (hp : phase ≠ .run) (hc : (c.type != idatType) = true) :
    StepMatches (Related q) c (finishStep c d) s := by
  cases d with
  | none => cases s <;> exact hm
  | some p =>
    cases s with
    | none => exact hm.elim
    | some r =>
      obtain ⟨d', keep⟩ := p
      obtain ⟨s', out⟩ := r
      obtain ⟨⟨hm, hphase⟩, hout⟩ := hm
      simp only [finishStep, hc, Bool.true_and, StepMatches]
      exact ⟨hm.close (fun h => hp (hphase.symm.trans h)), hout⟩

private theorem finish_idat (c : Chunk) (hc : c.type = IDAT) (r : Decoder.Sequence.Step) :
    finishStep c r = r := by
  cases r <;> simp [finishStep, hc, idat_type]

private theorem before_header_matches {q : Quirks} {d : DState} {s : SState}
    (hm : Matches q d s) (hh : d.header = none) (c : Chunk) :
    StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) c
      (if c.type == ihdrType then
        if !c.crcOk then none
        else match Decoder.Header.parse c.data with
          | none => none
          | some h => some ({ d with header := some h }, true)
      else if q.allowUnknownBeforeIhdr && !isCritical c.type &&
          (isApng c.type || (placementRow c.type).isNone) then Decoder.Sequence.readUnknown q d c
      else none)
      (Spec.Sequence.step .libpng q s (C c)) := by
  unfold Spec.Sequence.step
  simp only [hm.header_none hh, Chunk.toSpec, ihdr_type, beq_iff_eq, not_critical_eq_ancillary]
  by_cases ht : c.type = name "IHDR"
  · simp only [ht, ↓reduceIte, ← Png.Proofs.Header.decoder_parse_eq_spec]
    cases hc : c.crcOk <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    · trivial
    · cases Decoder.Header.parse c.data with
      | none => trivial
      | some h => exact ⟨⟨hm.keep_header hh h, rfl⟩, by simp [Chunk.toSpec, ht, hc]⟩
  · simp only [ht, ↓reduceIte]
    by_cases ha : isAncillary c.type = true
    · obtain ⟨hh', hp, hd, he⟩ := known_critical_ne ha
      rw [unknown_test hh' hp hd he]
      have hcrc := unknown_crc q none c hh' hp hd he
      simp only [Chunk.toSpec, ha, Bool.true_and] at hcrc
      rw [hcrc]
      simp only [ha, Bool.and_true,
        Bool.and_comm q.allowUnknownBeforeIhdr (row? c.type).isNone]
      split
      · by_cases hc : c.crcOk = true
        · simp [Decoder.Sequence.readUnknown, hc, StepMatches, Chunk.toSpec, hm]
        · have hcf := Bool.eq_false_of_not_eq_true hc
          cases hq : q.ignoreAncillaryCrc <;>
            simp [Decoder.Sequence.readUnknown, Decoder.Sequence.dropChunk, hcf, hq, StepMatches,
              hm]
      · trivial
    · have haf := Bool.eq_false_of_not_eq_true ha
      simp [haf, StepMatches]

private theorem after_header_ancillary_matches {q : Quirks} {d : DState} {s : SState}
    (hm : Matches q d s) {h : Decoder.Header.Header} (hh : d.header = some h)
    (c : Chunk) (hn : c.type ≠ name "IHDR") (hp : c.type ≠ name "PLTE")
    (hd : c.type ≠ IDAT) (he : c.type ≠ IEND) :
    let next := if s.phase == .run then { s with phase := .after } else s
    StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = next.phase) c
      (if isApng c.type then Decoder.Sequence.readUnknown q d c
      else match placementRow c.type with
        | some (i, p) => Decoder.Sequence.readAncillary q d h c i p
        | none => if isCritical c.type then none else Decoder.Sequence.readUnknown q d c)
      (Spec.Sequence.stepWithHeader .libpng q s (H h) (C c)) := by
  dsimp only
  have hm' := hm.advance
  have hlook := row?_map_toPlacement hn hp hd he
  have hcrc := unknown_crc q (some h.colorType) c hn hp hd he
  have hd' : (c.type != IDAT) = true := bne_iff_ne.mpr hd
  have eb (t : List UInt8) (ht : c.type ≠ t) : (c.type == t) = false :=
    beq_eq_false_iff_ne.mpr ht
  have reduce_step :
      Spec.Sequence.stepWithHeader .libpng q s (H h) (C c) =
        let next := if s.phase == .run then { s with phase := .after } else s
        match (if (row? c.type).isNone then Spec.Sequence.crcRule q (some h.colorType) (C c)
          else some true) with
        | none => none
        | some false => some (next, none)
        | some true =>
          if (row? c.type).isNone && !isAncillary c.type then none
          else Spec.Sequence.ancillaryStep q next (H h) (C c) := by
    simp only [Spec.Sequence.stepWithHeader, Chunk.toSpec, Spec.Sequence.CheckOrder.libpng,
      hd', Bool.true_and, eb _ hd, eb _ he, eb _ hn, Bool.false_or, hd, he, hn, hp, ↓reduceIte]
    rfl
  rw [reduce_step]
  dsimp only
  by_cases hrn : row? c.type = none
  · have ha := unknown_test hn hp hd he
    simp only [hrn, Option.isNone_none] at ha
    have hu :
        (if isApng c.type then Decoder.Sequence.readUnknown q d c
          else match placementRow c.type with
            | some (i, p) => Decoder.Sequence.readAncillary q d h c i p
            | none => if isCritical c.type then none else Decoder.Sequence.readUnknown q d c) =
        (if isCritical c.type then none else Decoder.Sequence.readUnknown q d c) := by
      by_cases hb : isApng c.type = true
      · have hanc : isAncillary c.type = true := by
          unfold isApng at hb
          simp only [Bool.or_eq_true, beq_iff_eq] at hb
          rcases hb with (h | h) | h <;> rw [h] <;> decide +kernel
        have hnc : isCritical c.type = false := by
          simpa [hanc] using not_critical_eq_ancillary c.type
        simp [hb, hnc]
      · have hbn := Bool.eq_false_of_not_eq_true hb
        have hnone : placementRow c.type = none := by simpa [hbn] using ha
        simp [hbn, hnone]
    simp only [hrn, Option.isNone_none, ↓reduceIte, Bool.true_and, hu, hcrc]
    unfold Spec.Sequence.ancillaryStep
    simp only [Chunk.toSpec, hrn]
    cases hc : isCritical c.type
    · have hanc : isAncillary c.type = true := by
        simpa [hc] using (not_critical_eq_ancillary c.type).symm
      by_cases hok : c.crcOk = true
      · simp [hanc, hok, Decoder.Sequence.readUnknown, StepMatches, Chunk.toSpec]
        simpa only [beq_iff_eq] using hm'
      · have hbad := Bool.eq_false_of_not_eq_true hok
        cases hq : q.ignoreAncillaryCrc <;>
          simp [hanc, hbad, hq, Decoder.Sequence.readUnknown, Decoder.Sequence.dropChunk,
            StepMatches]
        simpa only [beq_iff_eq] using hm'
    · have hanc : isAncillary c.type = false := by
        simpa [hc] using (not_critical_eq_ancillary c.type).symm
      cases c.crcOk <;> simp [hanc, StepMatches]
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hrn
    have ha : isApng c.type = false := by
      by_contra hn
      have htrue := Bool.eq_true_of_not_eq_false hn
      simp [hr, htrue] at hlook
    simp only [hr, ha, Option.map_some, Bool.false_eq_true, ↓reduceIte] at hlook
    cases hl : placementRow c.type with
    | none => simp [hl] at hlook
    | some p =>
      obtain ⟨i, p⟩ := p
      simp only [hl, Option.map_some, Option.some.injEq] at hlook
      subst p
      have hi := (placementRow_some hl).1
      simp only [ha, Bool.false_eq_true, ↓reduceIte, hr, Option.isNone_some, Bool.false_and]
      exact read_ancillary_matches hm' hh c hr hi

private theorem step_matches {q : Quirks} {d : DState} {s : SState}
    (hm : Related q d s) (c : Chunk) (he : c.type ≠ IEND) :
    StepMatches (Related q) c (Decoder.Sequence.step q d c) (Spec.Sequence.step .libpng q s (C c))
    := by
  unfold Decoder.Sequence.step
  change StepMatches (Related q) c (finishStep c _) _
  cases hh : d.header with
  | none =>
    have hd : d.hasIdat = false := (hm.1.blocked (by simp [blocked, hh])).1
    have hphase : s.phase ≠ .run := by
      intro h
      have h' := hm.1.hasIdat
      rw [hd, h] at h'
      exact Bool.noConfusion h'
    by_cases ht : c.type = IDAT
    · have hnone := hm.1.header_none hh
      simp [Spec.Sequence.step, Chunk.toSpec, hnone, ihdr_type, ht,
        show IDAT ≠ name "IHDR" by decide +kernel,
        show isCritical IDAT = true by decide, show isAncillary IDAT = false by decide,
        StepMatches, finishStep]
    · have ht' : (c.type != idatType) = true := bne_iff_ne.mpr (idat_type ▸ ht)
      exact close_matches (before_header_matches hm.1 hh c) hphase ht'
  | some h =>
    have hh' := hm.1.header_some hh
    simp only [Spec.Sequence.step, hh', ihdr_type, beq_iff_eq]
    by_cases hn : c.type = name "IHDR"
    · simp only [hn, ↓reduceIte]
      have hnIDAT : name "IHDR" ≠ IDAT := by decide +kernel
      have hnIEND : name "IHDR" ≠ IEND := by decide +kernel
      cases hc : c.crcOk <;>
        simp [hn, hnIDAT, hnIEND, Spec.Sequence.stepWithHeader, Spec.Sequence.crcRule, Chunk.toSpec,
          hc, StepMatches, finishStep]
    · simp only [hn, ↓reduceIte, idat_type]
      by_cases hd : c.type = IDAT
      · simp only [hd, ↓reduceIte, finish_idat _ hd]
        exact idat_matches hm hh c hd
      · have hd' : (c.type != IDAT) = true := bne_iff_ne.mpr hd
        have hd'' : (c.type != idatType) = true := bne_iff_ne.mpr (idat_type ▸ hd)
        simp only [hd, ↓reduceIte, plte_type]
        let next := if s.phase == .run then { s with phase := .after } else s
        have hphase : next.phase ≠ .run := by
          cases hp : s.phase <;> simp [next, hp, beq_iff_eq]
        by_cases hp : c.type = name "PLTE"
        · have hstep := close_matches (plte_matches hm.1.advance hh c) hphase hd''
          simp only [hp, ↓reduceIte]
          have heq : Spec.Sequence.stepWithHeader .libpng q s (H h) (C c) =
              Spec.Sequence.plteStep .libpng q next (H h) (C c) := by
            have hnone : (row? c.type).isNone = false := by
              rw [hp]
              decide +kernel
            have hb (t : List UInt8) (ht : c.type ≠ t) : (c.type == t) = false :=
              beq_eq_false_iff_ne.mpr ht
            simp only [Spec.Sequence.stepWithHeader, Spec.Sequence.CheckOrder.libpng, Chunk.toSpec,
              hd', Bool.true_and, hb _ hd, hb _ he, hb _ hn, Bool.false_or, hnone,
              Bool.false_eq_true, ↓reduceIte, hd, he, hn, next]
            simp only [hp, ↓reduceIte]
          rw [heq]
          exact hstep
        · simp only [hp, ↓reduceIte]
          exact close_matches (after_header_ancillary_matches hm.1 hh c hn hp hd he) hphase hd''

private theorem iend_step {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    (c : Chunk) (hc : c.type = IEND) :
    (Spec.Sequence.step .libpng q s (C c)).map Prod.snd =
      if d.header.isSome && d.hasIdat && (c.crcOk || q.ignoreIendCrc) &&
          (c.data.isEmpty || q.ignoreIendData) then some (some (C c)) else none := by
  have hn : IEND ≠ name "IHDR" := by decide +kernel
  have hd : IEND ≠ IDAT := by decide
  cases hh : d.header
  · simp [Spec.Sequence.step, hm.header_none hh, Chunk.toSpec, hc, hn,
      show (row? IEND).isNone = false by decide +kernel]
  · simp only [Spec.Sequence.step, hm.header_some hh, Spec.Sequence.stepWithHeader,
      Chunk.toSpec, hc, Spec.Sequence.crcRule, hn, hd, Spec.Sequence.CheckOrder.libpng,
      beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.false_or, or_self, ↓reduceIte,
      Option.isSome_some, Bool.true_and]
    have ha := hm.hasIdat
    cases hs : s.phase <;> cases c.crcOk <;> cases q.ignoreIendCrc <;>
      simp_all [beq_iff_eq, Bool.or_eq_true] <;> grind

private theorem effectiveAux_eq_spec (q : Quirks) (cs : List Chunk)
    (d : DState) (s : SState) (acc : List Chunk) (hm : Related q d s) :
    (Decoder.Sequence.effectiveAux q d acc cs).map (List.map C) =
      (Spec.Sequence.go .libpng q s (cs.map C)).map (acc.reverse.map C ++ ·) := by
  induction cs generalizing d s acc with
  | nil => rfl
  | cons c rest ih =>
    simp only [Decoder.Sequence.effectiveAux, List.map_cons, Spec.Sequence.go, iend_type,
      beq_iff_eq, show (C c).type = c.type from rfl]
    by_cases he : c.type = IEND
    · simp only [he, ↓reduceIte]
      have hend := iend_step hm.1 c he
      cases hs : Spec.Sequence.step .libpng q s (C c) with
      | none =>
        simp only [hs, Option.map_none] at hend
        split <;> simp_all
      | some p =>
        obtain ⟨s', out⟩ := p
        simp only [hs, Option.map_some] at hend
        cases rest <;> simp_all [List.reverse_cons, List.map_append, List.isEmpty]
    · simp only [he, ↓reduceIte]
      have hstep := step_matches hm c he
      cases hds : Decoder.Sequence.step q d c <;>
        cases hss : Spec.Sequence.step .libpng q s (C c) <;>
        simp only [hds, hss, StepMatches, Option.map_none] at hstep ⊢
      rename_i dd ss
      obtain ⟨d', keep⟩ := dd
      obtain ⟨s', out⟩ := ss
      obtain ⟨hr, ho⟩ := hstep
      simp only [Option.map_map]
      change out = _ at ho
      rw [ih _ _ _ hr, ho]
      cases keep <;>
        simp [List.reverse_cons, List.map_append, List.append_assoc, Function.comp_def]

/-- The decoder and spec reject the same chunk lists and retain the same chunks in order under
every `Quirks`, with the checks of one chunk in libpng's order. -/
theorem decoder_effective_eq_spec (q : Quirks) (cs : List Chunk) :
    (Png.Decoder.Sequence.effective q cs).map (List.map Png.Proofs.Chunk.toSpec) =
      Png.Spec.Sequence.effective .libpng q (cs.map Png.Proofs.Chunk.toSpec) := by
  simpa only [Decoder.Sequence.effective, Spec.Sequence.effective, List.reverse_nil, List.map_nil,
    List.nil_append, Option.map_id_fun', id_eq] using
    effectiveAux_eq_spec q cs _ _ [] (init_related q)

end Png.Proofs.Sequence
