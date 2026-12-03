import Bzip2.Proofs.StreamInvariance.Header.Arms

/-!
# Stream invariance, header: one arm at a time

For each arm of the stream header, of a block's header and of the end of the stream
(`decompress.c:197-352`, `588-612`), what it does when it goes on to a next label: the bits it
reads from the reader `r` the machine `Reads`, the next label, and the state it leaves, as the
state it started from with the fields the arm sets. A `GET_BITS` moves the bit buffer and the
input position (`bb`, `bl`, `p`), which the reader then accounts for (`Reads`). The checks of an
arm that goes on hold (`origPtr` in range, two to six tables, at least one selector, selectors
below the number of tables, code lengths in 1 to 20): an arm that fails one ends the call
instead.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Step

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms

/-- Running `if c then x else y`. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : M α) (m : State) :
    (if c then x else y).run.run m = if c then x.run.run m else y.run.run m := by
  split <;> rfl

/-- Runs the machine's code in a hypothesis as far as it goes without a case split. -/
macro "arm_simp" " at " h:ident : tactic => `(tactic|
  simp only [run_bind, run_modify, run_test, run_pure, run_gets, run_stop, run_modifyGet, run_ite,
    beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true,
    Bool.and_eq_true] at $h:ident)

/-- `GET_UCHAR` and a check of the byte (`Parser.expect`): the byte read is the one wanted. -/
theorem run_expect {label : Pc} {want : UInt32} {err : Ret} {next : Pc} {m : State}
    {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : (Parser.expect label want err next).run.run m = (.ok pc', m')) :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (want, r') ∧ pc' = next ∧
      m' = { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } ∧ Reads m' r' := by
  unfold Parser.expect at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  split at h
  · cases h
  · rename_i hv
    have hv' : v = want := by simpa using hv
    rw [run_pure] at h
    cases h
    exact ⟨r', bb, bl, p, hv' ▸ hr, rfl, rfl, hR'⟩

/-- `GET_UCHAR` and a check of the byte, followed by more code `f`. -/
theorem run_expect_bind {label : Pc} {want : UInt32} {err : Ret} {next : Pc} {β : Type}
    {f : Pc → M β} {m : State} {r : BitReader} (hR : Reads m r) {b : β} {m' : State}
    (h : (Parser.expect label want err next >>= f).run.run m = (.ok b, m')) :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (want, r') ∧
      Reads { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } r' ∧
      (f next).run.run { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } =
        (.ok b, m') := by
  rw [run_bind] at h
  split at h
  · rename_i pc₁ m₁ he
    obtain ⟨r', bb, bl, p, hr, rfl, rfl, hR'⟩ := run_expect hR he
    exact ⟨r', bb, bl, p, hr, hR', h⟩
  · cases h

/-- The arm of the level byte (`decompress.c:206-220`): a level `1` to `9`, and the window and
the bit buffer as `GET_BITS` left them. -/
theorem arm_magic4 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .magic4 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader), r.readBits 8 = .ok (v, r') ∧ 0x31 ≤ v.toNat ∧
      v.toNat ≤ 0x39 ∧ pc' = .blkhdr1 ∧ m'.blockSize100k = v.toNat - 0x30 ∧ Reads m' r' ∧
      m'.inUse16 = m.inUse16 := by
  unfold Arm at h
  simp only [Parser.arm, Parser.levelByte] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  split at h
  · arm_simp at h
    cases h
  rename_i hv
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, UInt32.lt_iff_toNat_lt,
    gt_iff_lt, UInt32.reduceToNat] at hv
  refine ⟨v, r', hr, by omega, by omega, ?_⟩
  arm_simp at h
  by_cases hs : m.small = true
  · simp only [hs] at h
    rcases ha : m.alloc.take with _ | a <;> simp only [ha] at h
    · rcases hb : m.alloc.afterFailure.take with _ | b <;> simp only [hb] at h <;> cases h
    · rcases hb : a.take with _ | b <;> simp only [hb] at h <;> cases h
      exact ⟨rfl, rfl, hR'.congr rfl rfl rfl rfl rfl, rfl⟩
  · simp only [hs] at h
    rcases ha : m.alloc.take with _ | a <;> simp only [ha] at h <;> cases h
    exact ⟨rfl, rfl, hR'.congr rfl rfl rfl rfl rfl, rfl⟩

/-- The arm of the first byte of a block or of the end of the stream (`decompress.c:222-225`):
`0x31` goes on to the block magic, `0x17` to the end-of-stream magic. -/
theorem arm_blkhdr1 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .blkhdr1 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      ((v = 0x31 ∧ pc' = .blkhdr2) ∨ (v = 0x17 ∧ pc' = .endhdr2)) ∧
      m' = { m with pc := .blkhdr1, bsBuff := bb, bsLive := bl, pos := p } ∧ Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  refine ⟨v, r', bb, bl, p, hr, ?_⟩
  split at h
  · rename_i hv
    cases h
    exact ⟨.inr ⟨by simpa using hv, rfl⟩, rfl, hR'⟩
  · split at h
    · cases h
    · rename_i hv
      cases h
      exact ⟨.inl ⟨by simpa using hv, rfl⟩, rfl, hR'⟩

/-- The arm of the last byte of the block magic (`decompress.c:235-240`): the block CRC starts
at 0. -/
theorem arm_blkhdr6 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .blkhdr6 m pc' m') :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (0x59, r') ∧
      pc' = .bcrc1 ∧
      m' = { m with pc := .blkhdr6, bsBuff := bb, bsLive := bl, pos := p, storedBlockCRC := 0 } ∧
      Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨r', bb, bl, p, hr, hR', h⟩ := run_expect_bind hR h
  arm_simp at h
  cases h
  exact ⟨r', bb, bl, p, hr, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- The arm of the last byte of the end-of-stream magic (`decompress.c:599-601`): the combined
CRC starts at 0. -/
theorem arm_endhdr6 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .endhdr6 m pc' m') :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (0x90, r') ∧
      pc' = .ccrc1 ∧
      m' = { m with
        pc := .endhdr6, bsBuff := bb, bsLive := bl, pos := p,
        storedCombinedCRC := 0 } ∧ Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨r', bb, bl, p, hr, hR', h⟩ := run_expect_bind hR h
  arm_simp at h
  cases h
  exact ⟨r', bb, bl, p, hr, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- A byte of the block CRC (`decompress.c:242-249`), shifted in from below. -/
theorem run_blockCrcByte {label next : Pc} {m : State} {r : BitReader} (hR : Reads m r)
    {pc' : Pc} {m' : State} (h : (Parser.blockCrcByte label next).run.run m = (.ok pc', m')) :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      pc' = next ∧
      m' = { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        storedBlockCRC := m.storedBlockCRC <<< 8 ||| v } ∧ Reads m' r' := by
  unfold Parser.blockCrcByte at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  arm_simp at h
  cases h
  exact ⟨v, r', bb, bl, p, hr, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- A byte of the stored combined CRC (`decompress.c:602-609`), shifted in from below, followed
by more code `f`. -/
theorem run_combinedCrcByte {β : Type} {label : Pc} {f : Unit → M β} {m : State}
    {r : BitReader} (hR : Reads m r) {b : β} {m' : State}
    (h : (Parser.combinedCrcByte label >>= f).run.run m = (.ok b, m')) :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      Reads { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v } r' ∧
      (f ()).run.run { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v } = (.ok b, m') := by
  unfold Parser.combinedCrcByte at h
  rw [bind_assoc] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  rw [run_bind, run_modify] at h
  exact ⟨v, r', bb, bl, p, hr, hR'.congr rfl rfl rfl rfl rfl, h⟩

/-- The arms of the first three bytes of the stored combined CRC. -/
theorem arm_ccrc {label next : Pc} (hl : (label = .ccrc1 ∧ next = .ccrc2) ∨
      (label = .ccrc2 ∧ next = .ccrc3) ∨ (label = .ccrc3 ∧ next = .ccrc4))
    {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm label m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      pc' = next ∧
      m' = { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v } ∧ Reads m' r' := by
  unfold Arm at h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Parser.arm] at h
    obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := run_combinedCrcByte hR h
    rw [run_pure] at h
    cases h
    exact ⟨v, r', bb, bl, p, hr, rfl, rfl, hR'⟩

/-- `GET_BITS` ends the call only for want of input. -/
theorem getBits_error {label : Pc} {n : Nat} {m : State} {e : Ret} {m' : State}
    (h : (getBits label n).run.run m = (.error e, m')) : e = .needInput := by
  unfold getBits at h
  rw [run_bind, run_modifyGet] at h
  dsimp only at h
  split at h
  · rename_i hn
    split at hn
    · cases hn
      rw [run_pure] at h
      cases h
    · cases hn
  · rename_i hn
    split at hn
    · cases hn
    · cases hn
      rw [run_stop] at h
      cases h
      rfl

/-- The arm of the last byte of the stored combined CRC ends the stream with that byte read
(`decompress.c:609-612`). -/
theorem halts_ccrc4 {m : State} {r : BitReader} (hR : Reads m r) {m' : State}
    (h : Halts .ccrc4 m .streamEnd m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      m' = { m with
        pc := .ccrc4, bsBuff := bb, bsLive := bl, pos := p,
        storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v } ∧ Reads m' r' := by
  unfold Halts at h
  simp only [Parser.arm, Parser.combinedCrcByte, bind_assoc] at h
  rw [run_bind] at h
  split at h
  · rename_i v m₁ hg
    obtain ⟨r', hr, hR', hm⟩ := getBits_ok .ccrc4 8 (by omega) m r hR v m₁ hg
    arm_simp at h
    cases h
    refine ⟨v, r', m₁.bsBuff, m₁.bsLive, m₁.pos, hr, ?_, ?_⟩
    · rw [← hm]
    · exact hR'.congr rfl rfl rfl rfl rfl
  · rename_i e m₁ hg
    have := getBits_error hg
    cases h
    cases this

/-- The arms of the first two bytes of `origPtr` (`decompress.c:254-257`). -/
theorem arm_origptr {label next : Pc}
    (hl : (label = .origptr1 ∧ next = .origptr2) ∨ (label = .origptr2 ∧ next = .origptr3))
    {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm label m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      pc' = next ∧
      m' = { m with
        pc := label, bsBuff := bb, bsLive := bl, pos := p,
        origPtr := m.origPtr * 256 + v.toNat } ∧ Reads m' r' := by
  unfold Arm at h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Parser.arm, Parser.origPtrByte, bind_assoc] at h
    obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
    arm_simp at h
    cases h
    exact ⟨v, r', bb, bl, p, hr, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- The arm of the last byte of `origPtr` (`decompress.c:258-264`): `origPtr` is at most
`10 + 100000 * blockSize100k`, and the symbol map starts. -/
theorem arm_origptr3 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .origptr3 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      pc' = .mapping1 ∧ m.origPtr * 256 + v.toNat ≤ 10 + 100000 * m.blockSize100k ∧
      m' = { m with
        pc := .origptr3, bsBuff := bb, bsLive := bl, pos := p,
        origPtr := m.origPtr * 256 + v.toNat, i := 0 } ∧ Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm, Parser.origPtrByte, bind_assoc] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  rw [run_bind, run_modify] at h
  dsimp only at h
  rw [run_bind, run_test] at h
  dsimp only at h
  split at h
  · rename_i hv
    arm_simp at h
    cases h
  · rename_i hv
    arm_simp at h
    cases h
    exact ⟨v, r', bb, bl, p, hr, rfl, by simpa using hv, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- The arm of the randomisation bit (`decompress.c:251-253`). -/
theorem arm_randbit {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .randbit m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      pc' = .origptr1 ∧
      m' = { m with
        pc := .randbit, bsBuff := bb, bsLive := bl, pos := p,
        blockRandomised := v == 1, origPtr := 0 } ∧ Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  arm_simp at h
  cases h
  exact ⟨v, r', bb, bl, p, hr, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- An arm of the 16 group flags (`decompress.c:267-272`); after the last one the bytes of the
first group in use are next (none in use ends the call, `decompress.c:282-284`). -/
theorem arm_mapping1 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .mapping1 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      Reads m' r' ∧
      ((m.i + 1 < 16 ∧ pc' = .mapping1 ∧
        m' = { m with
          pc := .mapping1, bsBuff := bb, bsLive := bl, pos := p,
          inUse16 := m.inUse16.set! m.i (v == 1), i := m.i + 1 }) ∨
       (¬ m.i + 1 < 16 ∧ pc' = .mapping2 ∧ Parser.firstSet (m.inUse16.set! m.i (v == 1)) 0 < 16 ∧
        m' = { m with
          pc := .mapping1, bsBuff := bb, bsLive := bl, pos := p,
          inUse16 := m.inUse16.set! m.i (v == 1), usedBytes := #[],
          i := Parser.firstSet (m.inUse16.set! m.i (v == 1)) 0, j := 0 })) := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  refine ⟨v, r', bb, bl, p, hr, ?_⟩
  arm_simp at h
  by_cases hi : m.i + 1 < 16
  · simp only [hi, ↓reduceIte] at h
    cases h
    exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inl ⟨hi, rfl, rfl⟩⟩
  · simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i hf
      cases h
      exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr ⟨hi, rfl, hf, rfl⟩⟩
    · simp only [Parser.mapDone] at h
      arm_simp at h
      simp only [Array.isEmpty_empty, ↓reduceIte] at h
      cases h

/-- An arm of the bytes of a group in use (`decompress.c:276-281`): the byte is in use if the
bit is set; after the 16th the next group in use is next, and after the last group the number
of tables (none in use ends the call, `decompress.c:282-284`). -/
theorem arm_mapping2 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .mapping2 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      m' = { m with
        pc := .mapping2, bsBuff := bb, bsLive := bl, pos := p,
        usedBytes := if v = 1 then m.usedBytes.push (m.i * 16 + m.j).toUInt8 else m.usedBytes,
        i := if m.j + 1 = 16 then Parser.firstSet m.inUse16 (m.i + 1) else m.i,
        j := if m.j + 1 = 16 then 0 else m.j + 1 } ∧ Reads m' r' ∧
      pc' = (if m'.i < 16 then .mapping2 else .selector1) ∧
      (16 ≤ m'.i → m'.usedBytes ≠ #[]) := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  refine ⟨v, r', bb, bl, p, hr, ?_⟩
  arm_simp at h
  by_cases hj : m.j + 1 = 16 <;> by_cases hv : v = 1 <;>
    simp only [hj, hv, ↓reduceIte] at h ⊢ <;> split at h <;> rename_i hi <;>
    (try simp only [Parser.mapDone] at h) <;> (try arm_simp at h)
  all_goals try split at h
  all_goals cases h
  all_goals refine ⟨rfl, hR'.congr rfl rfl rfl rfl rfl, ?_, ?_⟩
  all_goals simp_all

/-- The arm of the number of tables (`decompress.c:286-288`): two to six. -/
theorem arm_selector1 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .selector1 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 3 = .ok (v, r') ∧
      2 ≤ v.toNat ∧ v.toNat ≤ 6 ∧ pc' = .selector2 ∧
      m' = { m with
        pc := .selector1, bsBuff := bb, bsLive := bl, pos := p, nGroups := v.toNat } ∧
      Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  split at h
  · arm_simp at h
    cases h
  · rename_i hv
    arm_simp at h
    cases h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, UInt32.lt_iff_toNat_lt,
      gt_iff_lt, UInt32.reduceToNat] at hv
    exact ⟨v, r', bb, bl, p, hr, by omega, by omega, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- The arm of the number of selectors (`decompress.c:289-290`): at least one. -/
theorem arm_selector2 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .selector2 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 15 = .ok (v, r') ∧
      1 ≤ v.toNat ∧ pc' = .selector3 ∧
      m' = { m with
        pc := .selector2, bsBuff := bb, bsLive := bl, pos := p, nSelectors := v.toNat, i := 0,
        j := 0, selectorMtf := #[] } ∧
      Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  split at h
  · arm_simp at h
    cases h
  · rename_i hv
    arm_simp at h
    cases h
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_one] at hv
    exact ⟨v, r', bb, bl, p, hr, by omega, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- An arm of a selector's unary code (`decompress.c:291-306`): a 0 ends the selector, which
is kept if fewer than `BZ_MAX_SELECTORS` are (after the last one their move-to-front code is
undone, `decompress.c:308-320`, and the tables are next); a 1 counts up, below the number of
tables (`decompress.c:297`). -/
theorem arm_selector3 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .selector3 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      Reads m' r' ∧
      ((v = 0 ∧ m.i + 1 < m.nSelectors ∧ pc' = .selector3 ∧
        m' = { m with
          pc := .selector3, bsBuff := bb, bsLive := bl, pos := p, i := m.i + 1, j := 0,
          selectorMtf :=
            if m.i < Parser.maxSelectors then m.selectorMtf.push m.j else m.selectorMtf }) ∨
       (v = 0 ∧ ¬ m.i + 1 < m.nSelectors ∧ pc' = .coding1 ∧
        m' = { m with
          pc := .selector3, bsBuff := bb, bsLive := bl, pos := p, i := m.i + 1, j := 0,
          selectorMtf :=
            if m.i < Parser.maxSelectors then m.selectorMtf.push m.j else m.selectorMtf,
          nSelectors := min m.nSelectors Parser.maxSelectors, t := 0, tables := #[],
          selector := Parser.undoMtf m.nGroups
            (if m.i < Parser.maxSelectors then m.selectorMtf.push m.j else m.selectorMtf) }) ∨
       (v ≠ 0 ∧ m.j + 1 < m.nGroups ∧ pc' = .selector3 ∧
        m' = { m with
          pc := .selector3, bsBuff := bb, bsLive := bl, pos := p, j := m.j + 1 })) := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  refine ⟨v, r', bb, bl, p, hr, ?_⟩
  by_cases hv : v = 0
  · simp only [hv, beq_self_eq_true, ↓reduceIte] at h
    arm_simp at h
    by_cases hi : m.i + 1 < m.nSelectors
    · simp only [hi, ↓reduceIte] at h
      cases h
      exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inl ⟨hv, hi, rfl, rfl⟩⟩
    · simp only [hi, ↓reduceIte, Parser.selectorsDone] at h
      arm_simp at h
      cases h
      exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr (.inl ⟨hv, hi, rfl, rfl⟩)⟩
  · have hv' : (v == 0) = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, ↓reduceIte] at h
    arm_simp at h
    split at h
    · cases h
    · rename_i hj
      cases h
      exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr (.inr ⟨hv, by omega, rfl, rfl⟩)⟩

/-- The check of a code length (`decompress.c:326-328`) and the next bit. -/
theorem run_codingCheck {m : State} {pc' : Pc} {m' : State}
    (h : Parser.codingCheck.run.run m = (.ok pc', m')) :
    1 ≤ m.curr ∧ m.curr ≤ 20 ∧ pc' = .coding2 ∧ m' = m := by
  unfold Parser.codingCheck at h
  arm_simp at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [not_or, not_lt, Decompress.Huffman.longestCode] at hc
    exact ⟨hc.1, hc.2, rfl, rfl⟩

/-- The arm of the first code length of a table (`decompress.c:323-328`): in 1 to 20. -/
theorem arm_coding1 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .coding1 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 5 = .ok (v, r') ∧
      1 ≤ v.toNat ∧ v.toNat ≤ 20 ∧ pc' = .coding2 ∧
      m' = { m with
        pc := .coding1, bsBuff := bb, bsLive := bl, pos := p, curr := v.toNat, i := 0,
        row := #[] } ∧
      Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  rw [run_bind, run_modify] at h
  obtain ⟨h1, h2, rfl, rfl⟩ := run_codingCheck h
  exact ⟨v, r', bb, bl, p, hr, h1, h2, rfl, rfl, hR'.congr rfl rfl rfl rfl rfl⟩

/-- The arm of the second bit of a step of a code length (`decompress.c:331-332`): the length
goes up for 0 and down for 1, and stays in 1 to 20. -/
theorem arm_coding3 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .coding3 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      1 ≤ (if v = 0 then m.curr + 1 else m.curr - 1) ∧
      (if v = 0 then m.curr + 1 else m.curr - 1) ≤ 20 ∧ pc' = .coding2 ∧
      m' = { m with
        pc := .coding3, bsBuff := bb, bsLive := bl, pos := p,
        curr := if v = 0 then m.curr + 1 else m.curr - 1 } ∧
      Reads m' r' := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  rw [run_bind, run_modify] at h
  obtain ⟨h1, h2, rfl, rfl⟩ := run_codingCheck h
  simp only [beq_iff_eq] at h1 h2
  exact ⟨v, r', bb, bl, p, hr, h1, h2, rfl, by simp only [beq_iff_eq],
    hR'.congr rfl rfl rfl rfl rfl⟩

/-- The decoding tables `Parser.groupDone` makes of the code lengths `row` of a table
(`decompress.c:338-353`), as `Header.parse` does. -/
def tablesOfRow (row : Array UInt8) : Decompress.Huffman.Tables :=
  Decompress.Huffman.createDecodeTables row (row.foldl (fun a l => min a l.toNat) 32)
    (row.foldl (fun a l => max a l.toNat) 0)

/-- The arm of the first bit of a step of a code length (`decompress.c:329-334`): a 1 is a
step (its direction is next); a 0 ends the length, and then the next length (checked to be
in 1 to 20), the next table, or, after the last table, the first symbol (`decompress.c:337-379`)
is next, with the first group's table chosen (at least one selector, `decompress.c:78-79`). -/
theorem arm_coding2 {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm .coding2 m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 1 = .ok (v, r') ∧
      Reads m' r' ∧
      ((v ≠ 0 ∧ pc' = .coding3 ∧
        m' = { m with pc := .coding2, bsBuff := bb, bsLive := bl, pos := p }) ∨
       (v = 0 ∧ m.i + 1 < m.usedBytes.size + 2 ∧ 1 ≤ m.curr ∧ m.curr ≤ 20 ∧ pc' = .coding2 ∧
        m' = { m with
          pc := .coding2, bsBuff := bb, bsLive := bl, pos := p,
          row := m.row.push m.curr.toUInt8, i := m.i + 1 }) ∨
       (v = 0 ∧ ¬ m.i + 1 < m.usedBytes.size + 2 ∧ m.t + 1 < m.nGroups ∧ pc' = .coding1 ∧
        m' = { m with
          pc := .coding2, bsBuff := bb, bsLive := bl, pos := p, row := #[], i := m.i + 1,
          tables := m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)), t := m.t + 1 }) ∨
       (v = 0 ∧ ¬ m.i + 1 < m.usedBytes.size + 2 ∧ ¬ m.t + 1 < m.nGroups ∧ 0 < m.nSelectors ∧
        pc' = .mtf1 ∧
        m' = { m with
          pc := .coding2, bsBuff := bb, bsLive := bl, pos := p, row := #[], i := m.i + 1,
          tables := m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)), t := m.t + 1,
          nblockMAX := 100000 * m.blockSize100k, groupsUsed := 1, groupPos := 49,
          unzftab := Array.replicate 256 0, mtf := ByteArray.mk ((Array.range 256).map Nat.toUInt8),
          tt := #[], gSel := m.selector[0]!,
          zn := ((m.tables.push (tablesOfRow (m.row.push m.curr.toUInt8)))[m.selector[0]!]!).minLen
          })) := by
  unfold Arm at h
  simp only [Parser.arm] at h
  obtain ⟨v, r', bb, bl, p, hr, hR', h⟩ := bind_getBits (by omega) hR h
  refine ⟨v, r', bb, bl, p, hr, ?_⟩
  by_cases hv : v = 0
  · simp only [hv, beq_self_eq_true, ↓reduceIte] at h
    arm_simp at h
    by_cases hi : m.i + 1 < m.usedBytes.size + 2
    · simp only [hi, ↓reduceIte] at h
      obtain ⟨h1, h2, rfl, rfl⟩ := run_codingCheck h
      exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr (.inl ⟨hv, hi, h1, h2, rfl, rfl⟩)⟩
    · simp only [hi, ↓reduceIte, Parser.groupDone] at h
      arm_simp at h
      by_cases ht : m.t + 1 < m.nGroups
      · simp only [ht, ↓reduceIte] at h
        cases h
        exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr (.inr (.inl ⟨hv, hi, ht, rfl, rfl⟩))⟩
      · simp only [ht, ↓reduceIte, Parser.startSymbols, Parser.symHead] at h
        arm_simp at h
        by_cases hs : 0 ≥ m.nSelectors
        · simp only [hs, ↓reduceIte] at h
          cases h
        · simp only [hs, ↓reduceIte] at h
          cases h
          exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inr (.inr (.inr ⟨hv, hi, ht, by omega, rfl, rfl⟩))⟩
  · have hv' : (v == 0) = false := by simpa using hv
    simp only [hv', Bool.false_eq_true, ↓reduceIte] at h
    arm_simp at h
    cases h
    exact ⟨hR'.congr rfl rfl rfl rfl rfl, .inl ⟨hv, rfl, rfl⟩⟩

end Bzip2.Proofs.StreamInvariance.Header.Step
