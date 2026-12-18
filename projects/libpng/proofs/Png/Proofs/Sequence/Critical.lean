import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Palette
import Png.Decoder.Sequence
import Png.Spec.Chunk
import Png.Spec.Header
import Png.Spec.Quirks
import Png.Spec.Sequence
import Png.Proofs.Chunk
import Png.Proofs.Header
import Png.Proofs.Sequence.State

/-!
# Agreement on PLTE and IDAT

The palette can be required, optional or forbidden depending on the colour type
(`png-3.md §11.2.2`). In the default build the progressive reader uses the PLTE handler's
length check before checking for earlier tRNS or bKGD (`pngrutil.c:1005-1024`).
A zero-length truecolour PLTE passes the size and divisibility checks and can be dropped as
misplaced after an accepted tRNS or bKGD (`pngrutil.c:1008-1024`, `pngrutil.c:1074-1083`).
If it reaches the setter, the handler passes zero entries (`pngrutil.c:1040-1041`,
`pngrutil.c:1060-1064`), and `png_set_PLTE` rejects the empty palette under default PNG settings
(`pngset.c:777-785`).

For IDAT, the decoder's two flags represent the spec's three phases of the consecutive run
(`png-3.md §11.2.3`, `pngpread.c:214-238`).
-/

namespace Png.Proofs.Sequence.Critical

open Png.Spec (Quirks)
open Png.Spec.Sequence (name)
open Png.Proofs.Sequence.State
open Png.Proofs.Header (toSpec dispositionToSpec)
open Png.Spec.Chunk (IDAT)

local notation "DState" => Png.Decoder.Sequence.State
local notation "SState" => Png.Spec.Sequence.State

private theorem empty_rgb_reject (q : Quirks) (h : Decoder.Header.Header) (data : List UInt8)
    (hrgb : (h.colorType == 2 || h.colorType == 6) = true) (he : data.isEmpty = true) :
    Decoder.Palette.plte q h data = .reject := by
  have hc : h.colorType = 2 ∨ h.colorType = 6 := by simpa using hrgb
  have hd : data = [] := List.isEmpty_iff.mp he
  rcases hc with hc | hc <;> simp [Decoder.Palette.plte, hc, hd]

private theorem keep_color (q : Quirks) (h : Decoder.Header.Header) (data : List UInt8)
    {pal : List Decoder.Palette.Rgb} (hp : Decoder.Palette.plte q h data = .keep pal) :
    h.colorType = 2 ∨ h.colorType = 3 ∨ h.colorType = 6 := by
  unfold Decoder.Palette.plte at hp
  dsimp only at hp
  split at hp
  · split at hp <;> contradiction
  · split at hp
    · contradiction
    · omega

theorem plte_matches {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    {h : Decoder.Header.Header} (hh : d.header = some h) (c : Decoder.Chunk.Chunk) :
    StepMatches (fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) c
      (Decoder.Sequence.readPlte q d h c)
      (Spec.Sequence.plteStep .libpng q s (toSpec h) (Chunk.toSpec c)) := by
  have hdrop := drop_matches (q := q) (c := c)
    (R := fun d' s' => Matches q d' s' ∧ s'.phase = s.phase) ⟨hm, rfl⟩
  have hkeep := hm.keep_palette
  have hlate :
      (if q.allowMisplacedAncillary then hasTrnsBkgd s.accepted else hasTrnsBkgd s.seen) =
      (if q.allowMisplacedAncillary then d.acceptedTrnsBkgd else d.sawTrnsBkgd) := by
    rw [hm.accepted, hm.saw]
  unfold Decoder.Sequence.readPlte Spec.Sequence.plteStep
  simp only [← Png.Proofs.Header.decoder_plte_eq_spec]
  simp only [Spec.Sequence.CheckOrder.libpng, hm.plte_seen, ← hm.hasIdat,
    show (toSpec h).colorType = h.colorType from rfl,
    show (Chunk.toSpec c).crcOk = c.crcOk from rfl,
    show (Chunk.toSpec c).data = c.data from rfl,
    Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
  simp only [hasTrnsBkgd] at hlate
  rw [hlate]
  by_cases hi : h.colorType = 3
  · have hnd : Decoder.Palette.plte q h c.data ≠ .drop := by
      simp [Decoder.Palette.plte, hi]
      split_ifs <;> simp
    simp only [hi, beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Bool.true_or]
    cases hp : d.palette with
    | some pal => trivial
    | none =>
      have hb : blocked d = true := by simp [blocked, hh, hi, hp]
      obtain ⟨hd, hs, ha⟩ := hm.blocked hb
      cases hdsp : Decoder.Palette.plte q h c.data with
      | drop => exact (hnd hdsp).elim
      | reject => simp [hd, hs, ha, dispositionToSpec, StepMatches]
      | keep pal =>
        simp only [hd, hs, ha, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ite_self, dispositionToSpec, Bool.and_true]
        split
        · trivial
        · exact ⟨⟨by simpa only [hd, hs, ha] using hkeep pal, rfl⟩, rfl⟩
  · have hif : (h.colorType == 3) = false := by simpa using hi
    simp only [hif, Bool.not_false, Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hp : d.palette with
    | some pal =>
      simp only [Option.isSome_some, ↓reduceIte]
      split <;> first | exact hdrop | trivial
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      split
      · split <;> first | exact hdrop | trivial
      · generalize hl : (if q.allowMisplacedAncillary then d.acceptedTrnsBkgd else d.sawTrnsBkgd) =
          late
        generalize hc : (h.colorType == 2 || h.colorType == 6) = rgb
        cases hdsp : Decoder.Palette.plte q h c.data with
        | keep pal =>
          have hrgb : rgb = true := hc ▸ (by
            rcases keep_color q h c.data hdsp with h2 | h3 | h6
            · simp [h2]
            · exact (hi h3).elim
            · simp [h6])
          simp only [hrgb, Bool.true_and, dispositionToSpec]
          cases late <;> simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          · split <;> first | trivial | exact ⟨⟨hkeep pal, rfl⟩, rfl⟩
          · cases c.data.isEmpty <;> simp only [Bool.and_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte] <;>
              split <;> first | exact hdrop | trivial
        | drop =>
          have hn : (rgb && late && c.data.isEmpty) = false := by
            by_contra hn
            have htrue := Bool.eq_true_of_not_eq_false hn
            simp only [Bool.and_eq_true] at htrue
            obtain ⟨⟨hr, _⟩, he⟩ := htrue
            have heq := empty_rgb_reject q h c.data (hc.trans hr) he
            rw [hdsp] at heq
            contradiction
          simp only [hn, Bool.false_eq_true, ↓reduceIte, dispositionToSpec]
          exact hdrop
        | reject =>
          cases rgb <;> cases late <;> cases c.data.isEmpty <;>
            simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.and_true,
              Bool.false_eq_true, ↓reduceIte, dispositionToSpec] <;>
            first | trivial | (split <;> trivial)

theorem idat_matches {q : Quirks} {d : DState} {s : SState} (hm : Related q d s)
    {h : Decoder.Header.Header} (hh : d.header = some h) (c : Decoder.Chunk.Chunk)
    (hc : c.type = IDAT) :
    StepMatches (Related q) c (Decoder.Sequence.readIdat q d c)
      (Spec.Sequence.stepWithHeader .libpng q s (toSpec h) (Chunk.toSpec c)) := by
  obtain ⟨hm, ha⟩ := hm
  have hread : Decoder.Sequence.readIdat q d c =
      if !c.crcOk then none
      else if d.afterIdat then (if q.ignoreLateIdat then some (d, false) else none)
      else if h.colorType == 3 && d.palette.isNone then none
      else some ({ d with hasIdat := true }, true) := by
    simp only [Decoder.Sequence.readIdat, hh]
  rw [hread]
  unfold Spec.Sequence.stepWithHeader Spec.Sequence.crcRule
  simp only [Chunk.toSpec, hc, Spec.Sequence.CheckOrder.libpng, beq_self_eq_true,
    bne_self_eq_false, Bool.false_and, Bool.false_or, Bool.true_or, Bool.false_eq_true,
    ↓reduceIte, or_true, toSpec]
  cases hcrc : c.crcOk <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · trivial
  cases hp : s.phase
  · have haf : d.afterIdat = false := ha.trans (by rw [hp]; rfl)
    rw [haf, show (h.colorType == 3 && s.palette.isNone) =
      (h.colorType == 3 && d.palette.isNone) by rw [← hm.palette]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    · next hb =>
      refine ⟨⟨?_, rfl⟩, by simp [Chunk.toSpec, hc, hcrc]⟩
      refine { hm with hasIdat := rfl, afterIdat_before := by simp, blocked := ?_ }
      intro hblock
      exact (hb (by simpa [blocked, hh] using hblock)).elim
  · have hd : d.hasIdat = true := hm.hasIdat.trans (by rw [hp]; rfl)
    have haf : d.afterIdat = false := ha.trans (by rw [hp]; rfl)
    have hn : (h.colorType == 3 && d.palette.isNone) = false := by
      by_contra hn
      have hb : blocked d = true := by
        simpa [blocked, hh] using Bool.eq_true_of_not_eq_false hn
      exact Bool.noConfusion (hd.symm.trans (hm.blocked hb).1)
    have hd' : { d with hasIdat := true, afterIdat := false } = d := by cases d; simp_all
    simp only [haf, hn, Bool.false_eq_true, ↓reduceIte]
    rw [hd']
    exact ⟨⟨hm, ha⟩, by simp [Chunk.toSpec, hc, hcrc]⟩
  · have haf : d.afterIdat = true := ha.trans (by rw [hp]; rfl)
    simp only [haf, ↓reduceIte]
    split <;> trivial

end Png.Proofs.Sequence.Critical
