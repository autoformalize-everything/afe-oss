import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Sequence
import Png.Spec.Palette
import Png.Spec.Quirks
import Png.Spec.Sequence
import Png.Proofs.Chunk
import Png.Proofs.Header
import Png.Proofs.Sequence.Table

/-!
# State correspondence for chunk ordering

The ordering state for `png-3.md §5.6` relates the decoder's row bits to the spec's two lists
of names. Placement, multiplicity and a valid CRC suffice to mark most known ancillary rows.
With duplicate recovery enabled, marking tRNS and bKGD also requires their modelled payload
checks to pass.
PLTE is handled separately, and membership in both lists indicates an accepted palette.
An indexed image without a palette has yet to accept IDAT or see tRNS or bKGD past placement.

In the default build, the progressive reader's dispatcher records a chunk only when its handler
reports a result of at least `handled_saved` (`pngrutil.c:3204-3222`). For example, an empty gAMA
with a valid CRC takes the slot in Lean. Libpng skips the chunk at its four-byte length check
and leaves the slot open for a later valid gAMA (`pngrutil.c:3060`, `pngrutil.c:3163-3164`,
`pngrutil.c:3204-3222`). The models check only payload length for indexed bKGD. Libpng also
rejects out-of-range palette indices before recording the chunk (`pngrutil.c:1824-1834`,
`pngrutil.c:3219-3222`).
-/

namespace Png.Proofs.Sequence.State

open Png.Decoder.Sequence (placement keepRow)
open Png.Spec (Quirks)
open Png.Spec.Sequence (name)
open Png.Proofs.Sequence.Table

local notation "DState" => Png.Decoder.Sequence.State
local notation "SState" => Png.Spec.Sequence.State

/-- The IDAT and palette-dependent ancillary checks are blocked by a missing prerequisite. -/
def blocked (d : DState) : Bool :=
  d.header.isNone || (d.header.map Png.Decoder.Header.Header.colorType == some 3 &&
    d.palette.isNone)

/-- The decoder's membership test for a table row. -/
def rowBit (w : UInt64) (i : Nat) : Bool :=
  (w >>> i.toUInt64) &&& 1 == 1

theorem rowBit_eq_testBit (w : UInt64) {i : Nat} (hi : i < 64) :
    rowBit w i = w.toNat.testBit i := by
  have hn : i.toUInt64.toNat % 64 = i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hi]
  apply Bool.eq_iff_iff.mpr
  simp only [rowBit, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
    hn, show (1 : UInt64).toNat = 1 by decide, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

theorem rowBit_insert (w : UInt64) {i j : Nat} (hi : i < 64) (hj : j < 64) :
    rowBit (w ||| (1 <<< i.toUInt64)) j = (rowBit w j || decide (i = j)) := by
  have hn : i.toUInt64.toNat % 64 = i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt hi]
  rw [rowBit_eq_testBit _ hj, rowBit_eq_testBit _ hj]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, hn, show (1 : UInt64).toNat = 1 by decide,
    Nat.testBit_lor, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- The spec's flags corresponding to a tRNS or bKGD chunk recorded in a list of names. -/
def hasTrnsBkgd (ns : List (List UInt8)) : Bool :=
  ns.contains (name "tRNS") || ns.contains (name "bKGD")

/-- A tRNS or bKGD type. -/
def isTrnsBkgd (t : List UInt8) : Bool :=
  t == name "tRNS" || t == name "bKGD"

theorem hasTrnsBkgd_cons (t : List UInt8) (ns : List (List UInt8)) :
    hasTrnsBkgd (t :: ns) = (hasTrnsBkgd ns || isTrnsBkgd t) := by
  simp only [hasTrnsBkgd, isTrnsBkgd, List.contains_cons]
  simp only [beq_eq_decide, eq_comm (a := t)]
  ac_rfl

/-- The correspondence used by the chunk handlers. It allows the spec to end the IDAT run
before the decoder sets its after-IDAT flag. -/
structure Matches (q : Quirks) (d : DState) (s : SState) : Prop where
  header : d.header.map Png.Proofs.Header.toSpec = s.header
  palette : d.palette = s.palette
  hasIdat : d.hasIdat = (s.phase != .before)
  afterIdat_before : d.hasIdat = false → d.afterIdat = false
  accepted_subset : s.accepted ⊆ s.seen
  plte_seen : s.seen.contains (name "PLTE") = d.palette.isSome
  plte_accepted : s.accepted.contains (name "PLTE") = d.palette.isSome
  row_seen : ∀ i p, placement[i]? = some p →
    rowBit d.seen i = (if q.allowDuplicateAncillary then s.accepted else s.seen).contains p.type
  saw : d.sawTrnsBkgd = hasTrnsBkgd s.seen
  accepted : d.acceptedTrnsBkgd = hasTrnsBkgd s.accepted
  blocked : blocked d = true →
    d.hasIdat = false ∧ d.sawTrnsBkgd = false ∧ d.acceptedTrnsBkgd = false

/-- State correspondence between iterations of the two loops. -/
def Related (q : Quirks) (d : DState) (s : SState) : Prop :=
  Matches q d s ∧ d.afterIdat = (s.phase == .after)

theorem init_related (q : Quirks) : Related q {} Spec.Sequence.State.init := by
  refine ⟨⟨rfl, rfl, rfl, fun _ => rfl, (fun _ h => h), rfl, rfl, ?_, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl⟩⟩, rfl⟩
  intro i p hp
  rw [rowBit_eq_testBit _ (placement_index_lt hp)]
  cases q.allowDuplicateAncillary <;> simp [Spec.Sequence.State.init]

theorem Matches.hasPlte {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s) :
    s.hasPlte q = d.palette.isSome := by
  unfold Spec.Sequence.State.hasPlte
  split <;> first | exact hm.plte_accepted | exact hm.plte_seen

theorem Matches.header_none {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    (hd : d.header = none) : s.header = none := by
  simpa [hd] using hm.header.symm

theorem Matches.header_some {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    {h : Png.Decoder.Header.Header} (hd : d.header = some h) :
    s.header = some (Png.Proofs.Header.toSpec h) := by
  simpa [hd] using hm.header.symm

theorem Matches.advance {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s) :
    Matches q d (if s.phase == .run then { s with phase := .after } else s) := by
  cases hs : s.phase <;> simp only [ show (Spec.Sequence.Phase.before == .run) = false from rfl,
    show (Spec.Sequence.Phase.run == .run) = true from rfl,
    show (Spec.Sequence.Phase.after == .run) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  · exact hm
  · exact { hm with hasIdat := hm.hasIdat.trans (by rw [hs]; rfl) }
  · exact hm

theorem Matches.close {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    (hs : s.phase ≠ .run) :
    Related q (if d.hasIdat then { d with afterIdat := true } else d) s := by
  rcases hp : s.phase with _ | _ | _
  · have hd : d.hasIdat = false := hm.hasIdat.trans (by rw [hp]; rfl)
    simp only [hd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hm, (hm.afterIdat_before hd).trans (by rw [hp]; rfl)⟩
  · exact (hs hp).elim
  · have hd : d.hasIdat = true := hm.hasIdat.trans (by rw [hp]; rfl)
    rw [ite_eq_left hd]
    refine ⟨?_, by rw [hp]; rfl⟩
    exact { hm with afterIdat_before := fun h => Bool.noConfusion (hd.symm.trans h) }

theorem Matches.keep_header {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    (hd : d.header = none) (h : Png.Decoder.Header.Header) :
    Matches q { d with header := some h } { s with header := some (Png.Proofs.Header.toSpec h) } :=
  { hm with header := rfl, blocked := fun _ => hm.blocked (by
      simp [State.blocked, hd]) }

theorem Matches.keep_palette {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    (pal : List Png.Spec.Palette.Rgb) :
    Matches q { d with palette := some pal }
      { s with
        palette := some pal
        seen := name "PLTE" :: s.seen
        accepted := name "PLTE" :: s.accepted } := by
  refine { hm with
    palette := rfl
    accepted_subset := List.cons_subset_cons _ hm.accepted_subset
    plte_seen := ?_
    plte_accepted := ?_
    row_seen := ?_
    saw := ?_
    accepted := ?_
    blocked := ?_ }
  · simp
  · simp
  · intro i p hp
    have hne : (p.type == name "PLTE") = false := by simpa using placement_type_ne_plte hp
    have hrow := hm.row_seen i p hp
    cases hq : q.allowDuplicateAncillary <;>
      simpa only [hq, ↓reduceIte, Bool.false_eq_true, List.contains_cons, hne,
        Bool.false_or] using hrow
  · rw [hasTrnsBkgd_cons, show isTrnsBkgd (name "PLTE") = false by decide +kernel, Bool.or_false]
    exact hm.saw
  · rw [hasTrnsBkgd_cons, show isTrnsBkgd (name "PLTE") = false by decide +kernel, Bool.or_false]
    exact hm.accepted
  · intro h
    apply hm.blocked
    change (d.header.isNone || _) = true
    simp only [State.blocked, Option.isNone_some, Bool.and_false, Bool.or_false] at h
    simp [h]

/-- The decoder's state update for an ancillary chunk that passed placement, repeat and CRC. -/
def record (q : Quirks) (d : DState) (i : Nat) (t : List UInt8) (ok : Bool) : DState :=
  { keepRow d i (ok || !q.allowDuplicateAncillary) with
    sawTrnsBkgd := d.sawTrnsBkgd || isTrnsBkgd t
    acceptedTrnsBkgd := d.acceptedTrnsBkgd || (isTrnsBkgd t && ok) }

theorem Matches.record {q : Quirks} {d : DState} {s : SState} (hm : Matches q d s)
    {i : Nat} {p : Png.Decoder.Sequence.Placement} (hp : placement[i]? = some p)
    (ok : Bool) (hb : State.blocked d = true → isTrnsBkgd p.type = false) :
    Matches q (State.record q d i p.type ok)
      { s with
        seen := p.type :: s.seen
        accepted := if ok then p.type :: s.accepted else s.accepted } := by
  have hne : (name "PLTE" == p.type) = false := by
    simpa using Ne.symm (placement_type_ne_plte hp)
  have keepRow_eq (flag : Bool) :
      keepRow d i flag =
        { d with seen := if flag then d.seen ||| (1 <<< i.toUInt64) else d.seen } := by
    cases flag <;> rfl
  rw [State.record, keepRow_eq]
  refine { hm with
    accepted_subset := ?_
    plte_seen := ?_
    plte_accepted := ?_
    row_seen := ?_
    saw := ?_
    accepted := ?_
    blocked := ?_ }
  · cases ok
    · exact fun _ h => List.mem_cons_of_mem _ (hm.accepted_subset h)
    · exact List.cons_subset_cons _ hm.accepted_subset
  · simpa only [List.contains_cons, hne, Bool.false_or] using hm.plte_seen
  · cases ok <;> simpa only [Bool.false_eq_true, ↓reduceIte, List.contains_cons, hne,
      Bool.false_or] using hm.plte_accepted
  · intro j r hr
    have hbit := rowBit_insert d.seen (placement_index_lt hp) (placement_index_lt hr)
    have hkey : (r.type == p.type) = decide (i = j) := by
      apply Bool.eq_iff_iff.mpr
      simpa [eq_comm (a := r.type)] using placement_type_eq hp hr
    have hrow := hm.row_seen j r hr
    cases hq : q.allowDuplicateAncillary <;> cases ok <;>
      simp only [hq, Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, List.contains_cons, hkey] at hrow ⊢ <;>
      simp only [hbit, hrow, Bool.or_comm]
  · simp only [hm.saw, hasTrnsBkgd_cons]
  · cases ok <;> simp [hm.accepted, hasTrnsBkgd_cons]
  · intro h
    change State.blocked d = true at h
    obtain ⟨hi, hs, ha⟩ := hm.blocked h
    simp [hi, hs, ha, hb h]

/-- Agreement on the disposition of one chunk and on the state after a successful step. -/
def StepMatches (R : DState → SState → Prop) (c : Png.Decoder.Chunk.Chunk)
    (d : Png.Decoder.Sequence.Step) (s : Png.Spec.Sequence.Step) : Prop :=
  match d, s with
  | none, none => True
  | some (d', keep), some (s', out) =>
    R d' s' ∧ out = (if keep then some (Png.Proofs.Chunk.toSpec c) else none)
  | _, _ => False

theorem drop_matches {q : Quirks} {d : DState} {s : SState} {c : Png.Decoder.Chunk.Chunk}
    {R : DState → SState → Prop} (hm : R d s) :
    StepMatches R c (Decoder.Sequence.dropChunk q d c)
      (Spec.Sequence.dropChunk q s (Chunk.toSpec c)) := by
  unfold Decoder.Sequence.dropChunk Spec.Sequence.dropChunk
  change StepMatches R c (if _ then none else some (d, false))
    (if !c.crcOk && !q.ignoreAncillaryCrc then none else some (s, none))
  split <;> first | exact True.intro | exact ⟨hm, rfl⟩

end Png.Proofs.Sequence.State
