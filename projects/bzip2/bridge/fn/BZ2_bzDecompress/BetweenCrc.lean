import fn.BZ2_bzDecompress.BetweenState
import fn.BZ2_bzDecompress.Crc

/-!
# `BZ2_bzDecompress`: from a finished block back to the parser

`Handle.nextBlock` is the step back to the parser, on the memory alone. `Handle.blockCrc`: in
the output stage, with `s->verbosity < 2`, the lifted blocks of the block's
CRC check (`bzlib.c:825-836`, from `bb46`, `blockCrc_run`) compare what the Oracle compares
(`oracle/Bzip2/Oracle/Stream/Decompress.lean:106-111`). On a mismatch they reach the return of
`BZ_DATA_ERROR`, with what `BZ2_bzDecompressEnd` reads intact; on a match they reach `bb92` in a
memory that holds the Oracle's state at `blkhdr1`, with the combined CRC updated.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompress

open Bzip2.Bridge
open Bzip2.Oracle
open Bzip2.Oracle.Stream.Decompress
open Bzip2.Oracle.Stream.Decompress.Machine
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (putBytes)
open Bzip2.Bridge.Fn.BZ2_decompress (Layout Ghost Locals PState Inv At Reg Frame Bytes Disj cap
  pcCode IntBytes Related enc32_length encodePtr_length)

/-- A frame inside `s->state` and `calculatedBlockCRC`, `calculatedCombinedCRC` keeps what
`Base` says. -/
theorem Base.crcFrame {L : Layout} {g g' : Ghost} {p : PState} {m m' : Mem}
    {W : Nat → Nat → Prop} (h : Base L g p m) (verbosity : g'.verbosity = g.verbosity)
    (F : Frame W m m')
    (hW : ∀ b k, W b k → b = L.db ∧
      (L.d + 8 ≤ k ∧ k < L.d + 12 ∨ L.d + 3184 ≤ k ∧ k < L.d + 3192)) : Base L g' p m' := by
  have ds := h.ds
  unfold Disj at ds
  have keepD : ∀ o bs, At m L.db o bs →
      (o + bs.length ≤ L.d + 8 ∨ L.d + 12 ≤ o ∧ o + bs.length ≤ L.d + 3184 ∨ L.d + 3192 ≤ o) →
      At m' L.db o bs := fun o bs ha h0 => F.at_ ha fun k k1 k2 w => by
    have := (hW _ _ w).2
    omega
  have keepS : ∀ o bs, At m L.sb o bs → L.s ≤ o → o + bs.length ≤ L.s + 80 →
      At m' L.sb o bs := fun o bs ha h0 h1 => F.at_ ha fun k k1 k2 w => by
    obtain ⟨e, c⟩ := hW _ _ w
    omega
  have keep4 : ∀ o (v : BitVec 32), At m L.db o (encode 32 v) →
      (o + 4 ≤ L.d + 8 ∨ L.d + 12 ≤ o ∧ o + 4 ≤ L.d + 3184 ∨ L.d + 3192 ≤ o) →
      At m' L.db o (encode 32 v) := fun o v ha h0 => keepD o _ ha (by rw [enc32_length]; exact h0)
  have keepP : ∀ o q, At m L.db o (encodePtr q) →
      (o + 8 ≤ L.d + 8 ∨ L.d + 12 ≤ o ∧ o + 8 ≤ L.d + 3184 ∨ L.d + 3192 ≤ o) →
      At m' L.db o (encodePtr q) := fun o q ha h0 =>
    keepD o _ ha (by rw [encodePtr_length]; exact h0)
  have keepS4 : ∀ o (v : BitVec 32), At m L.sb o (encode 32 v) → L.s ≤ o → o + 4 ≤ L.s + 80 →
      At m' L.sb o (encode 32 v) := fun o v ha h0 h1 =>
    keepS o _ ha h0 (by rw [enc32_length]; exact h1)
  obtain ⟨lo, hi, h1, h2⟩ := h.totalIn
  obtain ⟨lo', hi', h3, h4⟩ := h.totalOut
  have arr : ∀ b o n, WorkArray L m b o n → WorkArray L m' b o n := fun b o n a =>
    ⟨F.reg a.reg, a.d, a.s⟩
  exact
    { dreg := F.reg h.dreg
      sreg := F.reg h.sreg
      dalign := h.dalign
      salign := h.salign
      ds := h.ds
      strm := keepP _ _ h.strm (by omega)
      slot := keepS _ _ h.slot (by omega) (by rw [encodePtr_length]; omega)
      tt := keepP _ _ h.tt (by omega)
      ll16 := keepP _ _ h.ll16 (by omega)
      ll4 := keepP _ _ h.ll4 (by omega)
      blocks := h.blocks.preserves F.obj
      talign := h.talign
      verbosity := verbosity ▸ keep4 _ _ h.verbosity (by omega)
      small := keepD _ _ h.small (by rw [List.length_singleton]; omega)
      totalIn := ⟨lo, hi, keepS4 _ _ h1 (by omega) (by omega),
        keepS4 _ _ h2 (by omega) (by omega)⟩
      totalOut := ⟨lo', hi', keepS4 _ _ h3 (by omega) (by omega),
        keepS4 _ _ h4 (by omega) (by omega)⟩
      ttArr := fun e => arr _ _ _ (h.ttArr e)
      llArr := fun e => arr _ _ _ (h.llArr e)
      ll4Arr := fun e => arr _ _ _ (h.ll4Arr e)
      llApart := h.llApart
      heapD := h.heapD
      heapS := h.heapS
      context := F.growing.usable h.context }

/-- **The next block** (`bzlib.c:836`, `Decompress.lean:112-116`): from the output stage, a memory
that differs from `m` in `s->state` and the two calculated CRCs only, with the combined CRC of
this block and `BZ_X_BLKHDR_1` (14) in them, holds the state at `blkhdr1`. This is what the CRC
check leaves, whatever `s->verbosity` is. -/
theorem Handle.nextBlock {L : Layout} {g : Ghost} {s : OState} {m m' : Mem}
    {W : Nat → Nat → Prop} (h : Handle L g s m) (stage : s.stage = .output) (F : Frame W m m')
    (hW : ∀ b k, W b k → b = L.db ∧
      (L.d + 8 ≤ k ∧ k < L.d + 12 ∨ L.d + 3184 ≤ k ∧ k < L.d + 3192))
    (combined : At m' L.db (L.d + 3188)
      (encode 32 (Crc.combine s.combinedCrc (Crc.finalise s.out.crc)).toBitVec))
    (state : At m' L.db (L.d + 8) (encode 32 (14 : BitVec 32))) :
    Handle L
      { g with combinedCRC := (Crc.combine s.combinedCrc (Crc.finalise s.out.crc)).toBitVec }
      { s with
        stage := .parsing,
        combinedCrc := Crc.combine s.combinedCrc (Crc.finalise s.out.crc),
        parser := { s.parser with pc := .blkhdr1 } } m' := by
  have h := h.output stage
  obtain ⟨x, r⟩ := h.resume
  have B : Base L
      { g with combinedCRC := (Crc.combine s.combinedCrc (Crc.finalise s.out.crc)).toBitVec }
      s.parser m' := h.base.crcFrame rfl F hW
  have keep : ∀ o bs, At m L.db o bs → L.d + 32 ≤ o →
      (o + bs.length ≤ L.d + 60 ∨ L.d + 3192 ≤ o ∧ o + bs.length ≤ L.d + 64144) →
      At m' L.db o bs := fun o bs ha h0 h1 => F.at_ ha fun k k1 k2 w => by
    have := (hW _ _ w).2
    omega
  have ll4 : s.parser.hasLl4 = true → IntBytes m' L.lb L.l ((1 + cap s.parser) / 2) := fun e =>
    (r.ll4Bits e).frame F.growing fun k k1 k2 w => by
      obtain ⟨eb, c⟩ := hW _ _ w
      have d := (h.base.ll4Arr e).d
      unfold Disj at d
      replace k2 : k < L.l + (1 + cap s.parser) / 2 := k2
      omega
  have r' := r.keep_blkhdr1
    (g' := { g with
      combinedCRC := (Crc.combine s.combinedCrc (Crc.finalise s.out.crc)).toBitVec })
    rfl keep combined ll4
  refine Handle.of_parsing ?_ rfl
  exact
    { base := { B with
        blocks := B.blocks.like rfl }
      state := state
      combined := rfl
      inv := h.inv
      resume := ⟨x, { r' with body := { r'.body with } }⟩ }

/-- **The block's CRC check keeps the relation** (`bzlib.c:825-836`,
`Decompress.lean:106-111`): from the output stage, at `bb46`. A mismatch reaches `bb125` with
`BZ_DATA_ERROR` (-4), where `BZ2_bzDecompressEnd`'s fields are intact. A match reaches `bb92`,
and the memory holds the state in which the Oracle's `loop` goes on. -/
theorem Handle.blockCrc (E : Env) {L : Layout} {g : Ghost} {s : OState} {m : Mem}
    (h : Handle L g s m) (stage : s.stage = .output) (quiet : g.verbosity.toInt < 2) :
    let crc := Crc.finalise s.out.crc
    let W : Nat → Nat → Prop := fun b k => Bytes L.db (L.d + 3184) 4 b k ∨
      Bytes L.db (L.d + 3188) 4 b k ∨ Bytes L.db (L.d + 8) 4 b k
    (crc ≠ s.out.storedCrc → ∃ m',
      (∀ fuel : Nat, (Step.run (step E) (fuel + 3) (.bb46 (.mem L.db (L.d : Int)))).run m =
        (Step.run (step E) fuel (.bb125 (Bits.ofBitVec (BitVec.ofInt 32 (-4))))).run m') ∧
      Frame W m m' ∧ Handle L g (s.halt .dataError) m') ∧
    (crc = s.out.storedCrc → ∃ m',
      (∀ fuel : Nat, (Step.run (step E) (fuel + 4) (.bb46 (.mem L.db (L.d : Int)))).run m =
        (Step.run (step E) fuel (.bb92 (.mem L.db (L.d : Int)))).run m') ∧
      Frame W m m' ∧ Handle L { g with combinedCRC := (Crc.combine s.combinedCrc crc).toBitVec }
        { s with
          stage := .parsing, combinedCrc := Crc.combine s.combinedCrc crc,
          parser := { s.parser with pc := .blkhdr1 } } m') := by
  intro crc W
  have hh := h
  have h := h.output stage
  obtain ⟨mo, tab, walk⟩ := h.block
  -- the walk of either mode has the Oracle's CRCs
  have fields : mo.crc = s.out.crc ∧ mo.storedCrc = s.out.storedCrc := by
    unfold Tables at tab
    cases hs : s.parser.small with
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at tab
      rw [tab.1]
      exact ⟨rfl, rfl⟩
    | true =>
      simp only [hs, ↓reduceIte] at tab
      obtain ⟨blk, q, rel, _⟩ := tab
      have f := rel.fields
      exact ⟨f.2.2.2.2.2.2.2.1.symm, f.2.2.2.2.2.2.2.2.1.symm⟩
  obtain ⟨x, r⟩ := h.resume
  have hcc : At m L.db (L.d + 3188) (encode 32 s.combinedCrc.toBitVec) :=
    h.combined ▸ r.combinedCRC
  have hbc : At m L.db (L.d + 3184) (encode 32 s.out.crc.toBitVec) := fields.1 ▸ walk.crc
  have hsc : At m L.db (L.d + 3176) (encode 32 s.out.storedCrc.toBitVec) :=
    fields.2 ▸ walk.storedCrc
  have run := blockCrc_run E h.base.dreg h.base.dalign (cc := s.combinedCrc) (bc := s.out.crc)
    (sc := s.out.storedCrc) quiet hcc hbc hsc h.base.verbosity
  refine ⟨fun ne => ?_, fun eq => ?_⟩
  · -- only `calculatedBlockCRC` is written
    have F : Frame (fun b k => Bytes L.db (L.d + 3184) 4 b k) m
        (putBytes m L.db (L.d + 3184) (encode 32 (Crc.finalise s.out.crc).toBitVec)) := by
      have := BZ2_decompress.frame_put m L.db (L.d + 3184)
        (encode 32 (Crc.finalise s.out.crc).toBitVec)
      rwa [enc32_length] at this
    have B : Base L g s.parser _ := h.base.crcFrame rfl F fun b k c => by
      unfold Bytes at c
      exact ⟨c.1, by omega⟩
    exact ⟨_, run.1 ne, F.mono fun _ _ c => Or.inl c, B.toCloseable⟩
  · obtain ⟨m', hrun, F, _, hcc', hst, _⟩ := run.2 eq
    refine ⟨m', hrun, F, hh.nextBlock stage F (fun b k c => ?_) hcc' hst⟩
    unfold Bytes at c
    omega

end Bzip2.Bridge.Fn.BZ2_bzDecompress
