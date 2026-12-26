import Bzip2.Proofs.Stdio.Bound
import Bzip2.Proofs.StreamInvariance.Roundtrip.Handle

/-!
# Stdio proofs: what a call of `handle_compress` uses up

The write loops of the stdio layer call `BZ2_bzCompress` until the input is used (`bzlib.c:1002`)
or the stream ends (`bzlib.c:1064`), with a buffer of `BZ_MAX_UNUSED` bytes each time. Both end
because every call that does not end the loop fills the buffer, and the output left to come is
bounded. This module states that bound as a potential that a call of `handle_compress`
(`bzlib.c:360-403`) never increases, counting the bytes it reports: while running, the bytes of
the closed block still to be copied out, 64 for each byte in the block being filled and 320 for
each byte of input not taken yet (`potRun`); while finishing, the bytes still to be copied out
and `Bound.zmax` while the last block is not closed (`potFin`). `handle_bound` is the result.

The closing of a full block is paid for by its bytes: it has at least 99981 of them
(`bzlib.c:194`), and one byte of input adds at most 5 to the block (`bzlib.c:224-246`).
-/

namespace Bzip2.Proofs.Stdio.Potential

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Split
  Bzip2.Proofs.Rle.SplitFacts Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.StreamInvariance.BlockBits Bzip2.Proofs.StreamInvariance.Roundtrip.Inv
  Bzip2.Proofs.StreamInvariance.Roundtrip.Ops
  Bzip2.Proofs.StreamInvariance.Roundtrip.CopyInput
  Bzip2.Proofs.StreamInvariance.Roundtrip.Handle Bzip2.Proofs.Stdio.Bound

/-- The sizes a compressor keeps to between calls: at most 32 bits held back and at most
`zmax` bytes of a closed block. -/
def Bnd (s : State) : Prop := (view s.bits).length ≤ 32 ∧ s.zbits.size ≤ zmax

/-- The bytes of the closed block still to be copied out. -/
def pending (s : State) : Nat := s.zbits.size - s.stateOutPos

/-- The bytes in the block being filled; none while a closed block is copied out. -/
def fill (s : State) : Nat := if s.outputting then 0 else s.rl.block.size

/-- The potential while running, with `rest` bytes of input not taken. -/
def potRun (s : State) (rest : Nat) : Nat := pending s + 64 * fill s + 320 * rest

/-- The potential while finishing: the last closing is still to come unless a block is being
copied out with no run pending. -/
def potFin (s : State) : Nat :=
  pending s + if s.outputting && s.rlEmpty then 0 else zmax

/-- The stream has not put out all of its last block. -/
def Unfinished (s : State) : Prop :=
  ¬ (s.outputting = true ∧ s.rlEmpty = true ∧ s.zbits.size ≤ s.stateOutPos)

/-- What the loop of `handle_compress` keeps, in a call of mode `m0` with room for `availOut`
bytes, started with the potential `bound`. -/
structure Ext (m0 : Mode) (input : ByteArray) (availOut bound : Nat) (x : LS) : Prop where
  /-- The sizes. -/
  bnd : Bnd x.1
  /-- The bytes copied out fit in the room. -/
  room : x.2.2.1.size ≤ availOut
  /-- While running: the potential, and a call that took or copied a byte made progress. -/
  run : m0 = .running →
    potRun x.1 (input.size - x.2.1) + x.2.2.1.size ≤ bound ∧
      (x.2.2.2 = true ∨ (x.2.1 = 0 ∧ x.2.2.1.size = 0))
  /-- While finishing: the potential; until it makes progress, the stream is not finished. -/
  fin : m0 = .finishing →
    potFin x.1 + x.2.2.1.size ≤ bound ∧
      (x.2.2.2 = true ∨ (x.2.2.1.size = 0 ∧ Unfinished x.1))

/-- Where the loop stops: at the end of the input or with the room used up while running, with
the room used up or the stream finished while finishing. -/
def Exit (m0 : Mode) (input : ByteArray) (availOut : Nat) (x : LS) : Prop :=
  (m0 = .running → x.2.1 = input.size ∨ x.2.2.1.size = availOut) ∧
    (m0 = .finishing →
      x.2.2.1.size = availOut ∨ (¬ Unfinished x.1 ∧ x.1.availInExpect = 0))

/-- What a pass of the loop leaves. -/
def Post (m0 : Mode) (input : ByteArray) (availOut bound : Nat) : ForInStep LS → Prop
  | .done y => Ext m0 input availOut bound y ∧ Exit m0 input availOut y
  | .yield y => Ext m0 input availOut bound y

/-- One byte taken into the block adds at most 5 bytes to it (`bzlib.c:260-284`). -/
theorem size_addChar (r : Blocks.State) (b : UInt8) :
    (Blocks.addCharToBlock r b).block.size ≤ r.block.size + 5 := by
  unfold Blocks.addCharToBlock
  split
  · exact Nat.le_add_right _ _
  · dsimp only
    cases hc : r.ch with
    | none =>
      rw [addPairToBlock_none r hc]
      omega
    | some c =>
      have h := congrArg List.length (addPairToBlock_block r c hc)
      rw [List.length_append, length_data, length_data] at h
      have := length_pair_le c r.len
      omega

/-- `copy_input_until_stop` adds at most 5 bytes to the block for each byte it takes. -/
theorem size_copyInput (s : State) (input : ByteArray) (pos : Nat) :
    (s.copyInput input pos).2.rl.block.size ≤
      s.rl.block.size + 5 * (s.copyInput input pos).1 := by
  have key : ∀ d (t : State) (i : Nat), stopOf s input pos - i = d →
      let r := forIn (m := Id) Lean.Loop.mk (t, i) (copyBody s input pos)
      i ≤ r.2 ∧ r.1.rl.block.size ≤ t.rl.block.size + 5 * (r.2 - i) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro t i hd
      dsimp only
      rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
      have hb : copyBody s input pos () (t, i) =
          if (decide (i < stopOf s input pos) &&
              decide (t.rl.block.size < Blocks.nblockMax s.level)) = true then
            ForInStep.yield ({ t with rl := Blocks.addCharToBlock t.rl input[i]! }, i + 1)
          else .done (t, i) := rfl
      rw [hb]
      by_cases hc : (decide (i < stopOf s input pos) &&
          decide (t.rl.block.size < Blocks.nblockMax s.level)) = true
      · rw [ite_eq_left hc]
        have hlt : i < stopOf s input pos := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1
        have hstep := ih (stopOf s input pos - (i + 1)) (by omega)
          { t with rl := Blocks.addCharToBlock t.rl input[i]! } (i + 1) rfl
        have hsz := size_addChar t.rl input[i]!
        dsimp only at hstep ⊢
        exact ⟨by omega, by omega⟩
      · rw [ite_eq_right hc]
        exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩
  have h := key _ s pos rfl
  rw [copyInput_eq]
  dsimp only at h
  split <;> exact h.2

/-- The arithmetic the closing of a full block rests on. -/
theorem zmax_le_full {lv n : Nat} (hl : 1 ≤ lv) (h : Blocks.nblockMax lv ≤ n) :
    zmax ≤ 64 * n := by
  unfold Blocks.nblockMax at h
  unfold zmax
  omega

/-- A closing keeps the sizes. -/
theorem bnd_compressBlock {wf lv : Nat} {s : State} (hl : 1 ≤ lv ∧ lv ≤ 9) (hlv : s.level = lv)
    (hwf : s.workFactor = wf) (hbits : WF s.bits) (hb : Bnd s)
    (hgood : 0 < s.rl.block.size → GoodW wf lv s.rl.toBlock) (isLast : Bool) :
    Bnd (s.compressBlock isLast) := by
  have h := closeBlock_bound (blockNo := s.blockNo) (combined := s.combinedCRC) hl hbits hb.1
    hgood isLast
  subst hlv hwf
  exact ⟨h.2, h.1⟩

/-- A last closing puts out at least the end-of-stream magic (`compress.c:659-661`). -/
theorem pos_compressBlock_last {wf lv : Nat} {s : State} (hl : 1 ≤ lv ∧ lv ≤ 9)
    (hlv : s.level = lv) (hwf : s.workFactor = wf) (hbits : WF s.bits)
    (hgood : 0 < s.rl.block.size → GoodW wf lv s.rl.toBlock) :
    0 < (s.compressBlock true).zbits.size := by
  have h := Bzip2.Proofs.StreamInvariance.Closing.closeBlock_spec lv wf s.blockNo hl
    s.combinedCRC s.bits hbits s.rl true hgood
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, pad, -, h⟩ := h rfl
  subst hlv hwf
  change 0 < (Stream.Compress.Block.closeBlock s.level s.workFactor s.blockNo s.combinedCRC
    s.bits s.rl true).zbits.size
  generalize Stream.Compress.Block.closeBlock s.level s.workFactor s.blockNo s.combinedCRC
    s.bits s.rl true = c at h ⊢
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hz : c.zbits.data.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_data]
    exact h0
  have hlen := congrArg List.length h
  have ht : Bzip2.Proofs.Compress.StreamBits.trailerMagic.length = 48 := by decide
  rw [hz] at hlen
  simp only [Spec.Format.bits, List.flatMap_nil, List.length_nil,
    Bzip2.Proofs.StreamInvariance.Closing.appended, ↓reduceIte, List.length_append, ht] at hlen
  omega

/-- After input was taken into the block. -/
theorem afterCopy_ext {wf lv : Nat} {m0 : Mode} {input : ByteArray} {availOut bound : Nat}
    (hm0 : m0 = .running ∨ m0 = .finishing) (hfin : m0 = .finishing → input.size = 0)
    {s : State} {used : Nat} {out : ByteArray} {progress : Bool} {bs : List Blocks.Block}
    {P O : List UInt8} (h : SInv wf lv s bs P O false) (hout : s.outputting = false)
    (hmode : s.mode = m0) (haie : m0 ≠ .running → s.availInExpect = input.size - used)
    (hb : Bnd s) (hroom : out.size ≤ availOut)
    (hrun : m0 = .running →
      64 * s.rl.block.size + 320 * (input.size - used) + out.size ≤ bound ∧
        (progress = true ∨ (used = 0 ∧ out.size = 0)))
    (hfinB : m0 = .finishing → zmax + out.size ≤ bound ∧ (progress = true ∨ out.size = 0)) :
    Post m0 input availOut bound (afterCopy input s used out progress) := by
  have hcur : cur s = s.rl := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  have hwfb : WF s.bits := (h.bitsLive rfl).1
  have hpos0 : s.stateOutPos = 0 := (h.drained hout).1
  unfold afterCopy
  by_cases ha : (s.mode != .running && s.availInExpect == 0) = true
  · rw [ite_eq_left ha]
    simp only [Bool.and_eq_true, mode_bne, beq_iff_eq] at ha
    have hf : m0 = .finishing := by
      rcases hm0 with h0 | h0
      · exact absurd (hmode.trans h0) ha.1
      · exact h0
    obtain ⟨hz, hp⟩ := hfinB hf
    have hgood : 0 < s.flushRL.rl.block.size → GoodW wf lv s.flushRL.rl.toBlock := by
      intro hpos
      have h' := (rInv_flushed lv bs s.rl P hrle).2 hpos
      exact goodW_of_blockOk wf lv h.levelOk _ h'.1 h'.2
    have hlast : (s.mode == .finishing) = true := by
      rw [hmode, hf]
      rfl
    have hbnd := bnd_compressBlock (s := s.flushRL) h.levelOk h.level h.workFactor hwfb hb hgood
      (s.mode == .finishing)
    have hzpos := pos_compressBlock_last (s := s.flushRL) h.levelOk h.level h.workFactor hwfb
      hgood
    rw [← hlast] at hzpos
    refine ⟨hbnd, hroom, fun h0 => absurd (hf.symm.trans h0) (by decide), fun _ => ⟨?_, ?_⟩⟩
    · have he : (s.flushRL.compressBlock (s.mode == .finishing)).outputting = true ∧
          (s.flushRL.compressBlock (s.mode == .finishing)).rlEmpty = true := ⟨rfl, rfl⟩
      have hz' := hbnd.2
      simp only [potFin, pending, he.1, he.2, Bool.and_self, ↓reduceIte]
      omega
    · rcases hp with hp | hp
      · exact Or.inl hp
      · refine Or.inr ⟨hp, fun hc => ?_⟩
        have : (s.flushRL.compressBlock (s.mode == .finishing)).stateOutPos = 0 := hpos0
        have := hc.2.2
        dsimp only at *
        omega
  rw [ite_eq_right ha]
  have hr : m0 = .running := by
    rcases hm0 with h0 | h0
    · exact h0
    · refine absurd ?_ ha
      have h1 := hfin h0
      have h2 := haie (by rw [h0]; decide)
      rw [hmode, h0, h2, h1, Nat.zero_sub]
      rfl
  obtain ⟨hpot, hp⟩ := hrun hr
  have hnf : m0 = .finishing → False := fun h0 => absurd (hr.symm.trans h0) (by decide)
  have hsame : Ext m0 input availOut bound (s, used, out, progress) := by
    refine ⟨hb, hroom, fun _ => ⟨?_, hp⟩, fun h0 => (hnf h0).elim⟩
    have hz : s.zbits.size = 0 := (h.drained hout).2
    simp only [potRun, pending, fill, hout, hz, Bool.false_eq_true, ↓reduceIte]
    omega
  by_cases hfull : Blocks.nblockMax s.level ≤ s.rl.block.size
  · rw [ite_eq_left hfull]
    have hfull' : Blocks.nblockMax lv ≤ s.rl.block.size := by rwa [h.level] at hfull
    have hmax : 0 < Blocks.nblockMax lv := by
      have := h.levelOk
      unfold Blocks.nblockMax
      omega
    have hgood : 0 < s.rl.block.size → GoodW wf lv s.rl.toBlock := by
      intro _
      obtain ⟨hinv, hfacts, -⟩ := hrle
      have hinv' := inv_close _ _ _ hinv
      have hfacts' := facts_close _ hmax _ _ hfull' hfacts
      have hmem : s.rl.toBlock ∈ (bs.toArray.push s.rl.toBlock).toList := by simp
      exact goodW_of_blockOk wf lv h.levelOk _ (hfacts'.1 _ hmem) (hinv'.2.1 _ hmem)
    have hbnd := bnd_compressBlock (s := s) h.levelOk h.level h.workFactor hwfb hb hgood false
    refine ⟨hbnd, hroom, fun _ => ⟨?_, hp⟩, fun h0 => (hnf h0).elim⟩
    have hz := hbnd.2
    have hz' := zmax_le_full h.levelOk.1 hfull'
    have he : (s.compressBlock false).outputting = true := rfl
    simp only [potRun, pending, fill, he, ↓reduceIte]
    omega
  · rw [ite_eq_right hfull]
    by_cases hu : (used == input.size) = true
    · rw [ite_eq_left hu]
      exact ⟨hsame, fun _ => Or.inl (by simpa using hu), fun h0 => (hnf h0).elim⟩
    · rw [ite_eq_right hu]
      exact hsame

/-- Taking input into the block. -/
theorem inputPhase_ext {wf lv : Nat} {m0 : Mode} {input : ByteArray} {availOut bound : Nat}
    (hm0 : m0 = .running ∨ m0 = .finishing) (hfin : m0 = .finishing → input.size = 0)
    {s : State} {used : Nat} {out : ByteArray} {progress : Bool} {bs : List Blocks.Block}
    {P O : List UInt8} (h : SInv wf lv s bs P O false) (hout : s.outputting = false)
    (hused : used ≤ input.size) (hmode : s.mode = m0)
    (haie : m0 ≠ .running → s.availInExpect = input.size - used)
    (hb : Bnd s) (hroom : out.size ≤ availOut)
    (hrun : m0 = .running →
      64 * s.rl.block.size + 320 * (input.size - used) + out.size ≤ bound ∧
        (progress = true ∨ (used = 0 ∧ out.size = 0)))
    (hfinB : m0 = .finishing → zmax + out.size ≤ bound ∧ (progress = true ∨ out.size = 0)) :
    Post m0 input availOut bound (inputPhase input used s out progress) := by
  obtain ⟨rl, heq, hle, hr, -, hzero⟩ := copyInput_spec h hout input used hused
    (fun hm => haie (by rw [← hmode]; exact hm))
  have hsize := size_copyInput s input used
  generalize hk : (s.copyInput input used).1 = k at heq hle hr hzero hsize
  have hci : s.copyInput input used = (k, { s with rl := rl, availInExpect :=
      if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect }) :=
    Prod.ext hk heq
  rw [heq] at hsize
  dsimp only at hsize
  have h' := sInv_setRl h hout rl _ hr
    (if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect)
  have haie' : m0 ≠ .running → (if (s.mode != .running) = true then s.availInExpect - k
      else s.availInExpect) = input.size - (used + k) := by
    intro hm
    rw [ite_eq_left ((mode_bne _ _).2 (by rw [hmode]; exact hm)), haie hm]
    omega
  have key : ∀ p : Bool, (p = true ∨ (k = 0 ∧ p = progress)) →
      Post m0 input availOut bound (afterCopy input { s with rl := rl, availInExpect :=
        if (s.mode != .running) = true then s.availInExpect - k else s.availInExpect }
        (used + k) out p) := by
    intro p hp
    refine afterCopy_ext hm0 hfin h' hout hmode haie' hb hroom (fun h0 => ?_) (fun h0 => ?_)
    · obtain ⟨h1, h2⟩ := hrun h0
      refine ⟨by dsimp only; omega, ?_⟩
      rcases hp with hp | ⟨rfl, rfl⟩
      · exact Or.inl hp
      · simpa using h2
    · obtain ⟨h1, h2⟩ := hfinB h0
      refine ⟨h1, ?_⟩
      rcases hp with hp | ⟨-, rfl⟩
      · exact Or.inl hp
      · exact h2
  unfold inputPhase
  rw [ite_eq_left (by simp [hout]), hci]
  dsimp only
  split
  · exact key true (Or.inl rfl)
  · exact key progress (Or.inr ⟨by omega, rfl⟩)

/-- After copying out. -/
theorem afterOut_ext {wf lv : Nat} {m0 : Mode} {input : ByteArray} {availOut bound : Nat}
    (hm0 : m0 = .running ∨ m0 = .finishing) (hfin : m0 = .finishing → input.size = 0)
    {x : LS} {bs : List Blocks.Block} {P O : List UInt8} {fin : Bool}
    (h : SInv wf lv x.1 bs P O fin) (hout : x.1.outputting = true) (hused : x.2.1 ≤ input.size)
    (hmode : x.1.mode = m0) (haie : m0 ≠ .running → x.1.availInExpect = input.size - x.2.1)
    (hx : Ext m0 input availOut bound x)
    (hfull : x.1.stateOutPos < x.1.zbits.size → x.2.2.1.size = availOut) :
    Post m0 input availOut bound (afterOut input x.2.1 x.1 x.2.2.1 x.2.2.2) := by
  obtain ⟨s, used, out, progress⟩ := x
  dsimp only at h hout hused hmode haie hfull ⊢
  unfold afterOut
  by_cases h1 : s.stateOutPos < s.zbits.size
  · rw [ite_eq_left h1]
    exact ⟨hx, fun _ => Or.inr (hfull h1), fun _ => Or.inl (hfull h1)⟩
  rw [ite_eq_right h1]
  by_cases h2 : (s.mode == .finishing && s.availInExpect == 0 && s.rlEmpty) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have h3 : s.mode = .finishing := (Bzip2.Proofs.StreamInvariance.Roundtrip.Inv.mode_beq _ _).1
      h2.1.1
    refine ⟨hx, fun h0 => absurd (hmode.symm.trans (h3.trans rfl)) (h0 ▸ by decide),
      fun _ => Or.inr ⟨fun hu => hu ⟨hout, h2.2, ?_⟩, h2.1.2⟩⟩
    dsimp only
    omega
  rw [ite_eq_right h2]
  have hnflush : ¬ (s.prepareNewBlock.mode == .flushing &&
      s.prepareNewBlock.availInExpect == 0 && s.prepareNewBlock.rlEmpty) = true := by
    intro hc
    simp only [Bool.and_eq_true] at hc
    have h3 : s.mode = .flushing := (Bzip2.Proofs.StreamInvariance.Roundtrip.Inv.mode_beq _ _).1
      hc.1.1
    rcases hm0 with h0 | h0 <;> exact absurd (h3.symm.trans (hmode.trans h0)) (by decide)
  rw [ite_eq_right hnflush]
  have hrl : m0 = .finishing → s.rlEmpty = false := by
    intro h0
    have ha : s.availInExpect = 0 := by
      rw [haie (by rw [h0]; decide), hfin h0, Nat.zero_sub]
    have hm : s.mode = .finishing := hmode.trans h0
    cases hr : s.rlEmpty with
    | false => rfl
    | true =>
      refine absurd ?_ h2
      rw [hm, ha, hr]
      rfl
  have hfinF : fin = false := by
    cases fin with
    | false => rfl
    | true =>
      obtain ⟨-, -, ha, hr, hm, -⟩ := h.bitsFin rfl
      rcases hm0 with h0 | h0
      · rw [hmode.trans h0] at hm
        exact absurd hm (by decide)
      · rw [hrl h0] at hr
        cases hr
  subst hfinF
  have h' := sInv_prepare h hout (by omega)
  have hb' : Bnd s.prepareNewBlock := ⟨hx.bnd.1, by
    change ByteArray.empty.size ≤ zmax
    exact Nat.zero_le _⟩
  refine inputPhase_ext hm0 hfin h' rfl hused hmode haie hb' hx.room (fun h0 => ?_)
    (fun h0 => ?_)
  · obtain ⟨hpot, hp⟩ := hx.run h0
    refine ⟨?_, hp⟩
    have hz : s.prepareNewBlock.rl.block.size = 0 := rfl
    dsimp only at hpot
    unfold potRun at hpot
    omega
  · obtain ⟨hpot, hp⟩ := hx.fin h0
    refine ⟨?_, hp.imp_right And.left⟩
    dsimp only at hpot
    unfold potFin at hpot
    rw [hrl h0, Bool.and_false] at hpot
    simp only [Bool.false_eq_true, ↓reduceIte] at hpot
    omega

/-- One pass of the loop of `handle_compress`. -/
theorem hcBody_ext {wf lv : Nat} {m0 : Mode} {input : ByteArray} {availOut bound : Nat}
    (hm0 : m0 = .running ∨ m0 = .finishing) (hfin : m0 = .finishing → input.size = 0)
    {P0 O0 : List UInt8} {x : LS} (hl : LInv wf lv input P0 O0 m0 x)
    (hx : Ext m0 input availOut bound x) :
    Post m0 input availOut bound (hcBody input availOut () x) := by
  obtain ⟨⟨bs, fin, h⟩, hused, hmode, haie, -⟩ := hl
  unfold hcBody
  by_cases hout : x.1.outputting = true
  · rw [ite_eq_left hout]
    have hrm := hx.room
    by_cases hn : 0 < min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos)
    · rw [ite_eq_left hn]
      have h' := sInv_copyOut h (min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos))
        (Nat.min_le_right _ _)
      rw [List.append_assoc, ← Array.toList_append, ← ByteArray.data_append] at h'
      have hsz : (x.2.2.1 ++ x.1.zbits.extract x.1.stateOutPos (x.1.stateOutPos +
          min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos))).size =
          x.2.2.1.size + min (availOut - x.2.2.1.size) (x.1.zbits.size - x.1.stateOutPos) := by
        rw [ByteArray.size_append, ByteArray.size_extract]
        omega
      refine afterOut_ext hm0 hfin (x := (_, x.2.1, _, true)) h' hout hused hmode haie ?_ ?_
      · refine ⟨hx.bnd, by dsimp only; omega, fun h0 => ⟨?_, Or.inl rfl⟩,
          fun h0 => ⟨?_, Or.inl rfl⟩⟩
        · have := (hx.run h0).1
          unfold potRun pending fill at this ⊢
          dsimp only
          omega
        · have := (hx.fin h0).1
          unfold potFin pending State.rlEmpty at this ⊢
          dsimp only
          omega
      · intro hlt
        dsimp only at hlt ⊢
        omega
    · rw [ite_eq_right hn]
      exact afterOut_ext hm0 hfin h hout hused hmode haie hx (fun _ => by omega)
  · rw [ite_eq_right hout]
    have hout' : x.1.outputting = false := by simpa using hout
    have hf := fin_false h hout'
    subst hf
    have hz : x.1.zbits.size = 0 := (h.drained hout').2
    refine inputPhase_ext hm0 hfin h hout' hused hmode haie hx.bnd hx.room (fun h0 => ?_)
      (fun h0 => ?_)
    · obtain ⟨hpot, hp⟩ := hx.run h0
      refine ⟨?_, hp⟩
      unfold potRun pending fill at hpot
      rw [hout'] at hpot
      simp only [Bool.false_eq_true, ↓reduceIte] at hpot
      omega
    · obtain ⟨hpot, hp⟩ := hx.fin h0
      refine ⟨?_, hp.imp_right And.left⟩
      unfold potFin at hpot
      rw [hout', Bool.false_and] at hpot
      simp only [Bool.false_eq_true, ↓reduceIte] at hpot
      omega

/-- The loop of `handle_compress` ends with `Ext` and `Exit`. -/
theorem loop_ext {wf lv : Nat} {m0 : Mode} {input : ByteArray} {availOut bound : Nat}
    (hm0 : m0 = .running ∨ m0 = .finishing) (hfin : m0 = .finishing → input.size = 0)
    {P0 O0 : List UInt8} :
    ∀ n (x : LS), measure input x = n → LInv wf lv input P0 O0 m0 x →
      Ext m0 input availOut bound x →
      Ext m0 input availOut bound (forIn (m := Id) Lean.Loop.mk x (hcBody input availOut)) ∧
        Exit m0 input availOut (forIn (m := Id) Lean.Loop.mk x (hcBody input availOut)) := by
  have hidle : m0 ≠ .idle := by rcases hm0 with h | h <;> rw [h] <;> decide
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hl hx
    have hp := hcBody_ext hm0 hfin hl hx
    rw [Bzip2.Proofs.Rle.MtfEncode.loop_unfold]
    rcases hcBody_spec hidle availOut x hl with ⟨y, hy, -, -⟩ | ⟨y, hy, hl', hm⟩
    · rw [hy] at hp ⊢
      exact hp
    · rw [hy] at hp ⊢
      exact ih _ (by omega) y rfl hl' hp

/-- A call of `handle_compress` while running or finishing (with no input) from a state of the
compressor's invariant: `Ext` and `Exit` of what it leaves, for the potential it started
with. -/
theorem handle_bound {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (hm : s.mode = .running ∨ s.mode = .finishing)
    (input : ByteArray) (availOut : Nat) (hfin : s.mode = .finishing → input.size = 0)
    (haie : s.mode ≠ .running → s.availInExpect = input.size)
    (hnf : s.outputting = false → s.rl.block.size < Blocks.nblockMax lv)
    (hb : Bnd s) (hu : s.mode = .finishing → Unfinished s) (bound : Nat)
    (hrun : s.mode = .running → potRun s input.size ≤ bound)
    (hfinB : s.mode = .finishing → potFin s ≤ bound) :
    let r := s.handleCompress input availOut
    Ext s.mode input availOut bound (r.2.2.2, r.2.1, r.2.2.1, r.1) ∧
      Exit s.mode input availOut (r.2.2.2, r.2.1, r.2.2.1, r.1) := by
  have hl : LInv wf lv input P O s.mode (s, 0, ByteArray.empty, false) :=
    ⟨⟨bs, fin, by simpa using h⟩, Nat.zero_le _, rfl, fun h => by simpa using haie h, hnf⟩
  have hx : Ext s.mode input availOut bound (s, 0, ByteArray.empty, false) :=
    ⟨hb, Nat.zero_le _, fun h0 => ⟨by simpa using hrun h0, Or.inr ⟨rfl, rfl⟩⟩,
      fun h0 => ⟨by simpa using hfinB h0, Or.inr ⟨rfl, hu h0⟩⟩⟩
  have := loop_ext hm hfin _ _ rfl hl hx
  dsimp only
  rw [handleCompress_eq]
  exact this

end Bzip2.Proofs.Stdio.Potential
