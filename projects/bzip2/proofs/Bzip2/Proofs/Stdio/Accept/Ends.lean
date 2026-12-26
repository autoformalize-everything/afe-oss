import Bzip2.Proofs.Stdio.Accept.Bits
import Bzip2.Proofs.StreamInvariance.Header

/-!
# Stdio proofs: the parser accepts a stream header, a block magic and an end of stream

When `readHeader` reads a stream header, the parser's arms from `.magic1` go on to `.blkhdr1`
(`header_steps`; `decompress.c:197-220`, with no allocation to fail). When the reader has the
end-of-stream magic and the combined CRC, the arms from `.blkhdr1` go on to the last byte of the
CRC and end the stream there (`trailer_steps`; `decompress.c:588-612`).
-/

namespace Bzip2.Proofs.Stdio.Accept.Ends

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Oracle.Decompress.Stream
  Bzip2.Proofs.StreamInvariance.Machine Bzip2.Proofs.Stdio.Accept.Bits
open Bzip2.Proofs.Decompress.Stream (expectWith expectWith_cons expectWith_nil readHeader_eq
  expectBytes_eq)

/-- A step of `Except` that succeeds had both its parts succeed. -/
theorem ok_inv {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- When `expectWith` reads `b :: l`, the reader has `b` and then `l`. -/
theorem expectWith_inv {e : Error} {b : UInt8} {l : List UInt8} {r r' : BitReader}
    (h : expectWith e (b :: l) r = .ok r') :
    ∃ r₁, r.readBits 8 = .ok (b.toUInt32, r₁) ∧ expectWith e l r₁ = .ok r' := by
  rw [expectWith_cons] at h
  obtain ⟨⟨c, r₁⟩, hb, h⟩ := ok_inv h
  split at h
  · cases h
  rename_i hc
  have hc' : c = b := by simpa using hc
  exact ⟨r₁, hc' ▸ readBits_of_readByte hb, h⟩

/-- The arm of the level byte goes on to the first block when the byte is a level and no
allocation is to fail (`decompress.c:206-220`). -/
theorem magic4_arm {m : State} {r r' : BitReader} {v : UInt32} (hR : Reads m r)
    (ha : m.alloc.failIn = none) (h : r.readBits 8 = .ok (v, r')) (h1 : 0x31 ≤ v.toNat)
    (h2 : v.toNat ≤ 0x39) : ∃ m', Arm .magic4 m .blkhdr1 m' ∧ Reads m' r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads .magic4 (by omega) hR h
  have hv : ¬ (v < 0x31 || v > 0x39) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt,
      UInt32.reduceToNat]
    omega
  obtain ⟨live, failIn⟩ : ∃ live failIn, m.alloc = ⟨live, failIn⟩ := ⟨_, _, rfl⟩
  obtain ⟨failIn, hal⟩ := failIn
  have hf : failIn = none := by rw [hal] at ha; exact ha
  subst hf
  unfold Arm
  simp only [Parser.arm, Parser.levelByte]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  dsimp only
  rw [ite_eq_right hv]
  by_cases hs : m.small = true
  · refine ⟨_, ?_, hR'.congr (m' := { m with
      pc := .magic4, bsBuff := bb, bsLive := bl, pos := p, blockSize100k := v.toNat - 0x30,
      alloc := ⟨live + 1 + 1, none⟩, hasLl16 := true, hasLl4 := true }) rfl rfl rfl rfl rfl⟩
    simp only [Bzip2.Proofs.StreamInvariance.Header.Arms.run_bind,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_modify,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_gets,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_modifyGet,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_pure, hs, hal, Alloc.take, ↓reduceIte,
      Bool.and_self, Bool.not_true, Bool.false_eq_true]
  · have hs' : m.small = false := by simpa using hs
    refine ⟨_, ?_, hR'.congr (m' := { m with
      pc := .magic4, bsBuff := bb, bsLive := bl, pos := p, blockSize100k := v.toNat - 0x30,
      alloc := ⟨live + 1, none⟩, hasTt := true }) rfl rfl rfl rfl rfl⟩
    simp only [Bzip2.Proofs.StreamInvariance.Header.Arms.run_bind,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_modify,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_gets,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_modifyGet,
      Bzip2.Proofs.StreamInvariance.Header.Arms.run_pure, hs', hal, Alloc.take, ↓reduceIte,
      Bool.not_true, Bool.false_eq_true]

/-- The arms of a stream header that `readHeader` reads go on to the first block
(`decompress.c:197-220`). -/
theorem header_steps {m : State} {r r' : BitReader} {level : Nat} (hR : Reads m r)
    (ha : m.alloc.failIn = none) (h : readHeader r = .ok (level, r')) :
    ∃ m', Steps .magic1 m .blkhdr1 m' ∧ Reads m' r' := by
  rw [readHeader_eq] at h
  obtain ⟨r₃, hm, h⟩ := ok_inv h
  obtain ⟨⟨c, r₄⟩, hc, h⟩ := ok_inv h
  dsimp only at h
  split at h
  · cases h
  rename_i hlev
  obtain ⟨-, rfl⟩ : c.toNat - 0x30 = level ∧ r₄ = r' := by
    have : (Except.ok (c.toNat - 0x30, r₄) : Except Error (Nat × BitReader)) =
        .ok (level, r') := h
    simpa using this
  have hl : headerMagic.toList = [0x42, 0x5a, 0x68] := rfl
  rw [hl] at hm
  obtain ⟨r₁, h₁, hm⟩ := expectWith_inv hm
  obtain ⟨r₂, h₂, hm⟩ := expectWith_inv hm
  obtain ⟨r₃', h₃, hm⟩ := expectWith_inv hm
  rw [expectWith_nil] at hm
  cases hm
  obtain ⟨bb₁, bl₁, p₁, a₁, R₁⟩ :=
    expect_arm (label := .magic1) (next := .magic2) (err := .dataErrorMagic) rfl hR h₁
  obtain ⟨bb₂, bl₂, p₂, a₂, R₂⟩ :=
    expect_arm (label := .magic2) (next := .magic3) (err := .dataErrorMagic) rfl R₁ h₂
  obtain ⟨bb₃, bl₃, p₃, a₃, R₃⟩ :=
    expect_arm (label := .magic3) (next := .magic4) (err := .dataErrorMagic) rfl R₂ h₃
  have hcn : 0x31 ≤ c.toNat ∧ c.toNat ≤ 0x39 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, UInt8.lt_iff_toNat_lt,
      UInt8.reduceToNat] at hlev
    omega
  have hcv : c.toUInt32.toNat = c.toNat := UInt8.toNat_toUInt32 c
  obtain ⟨m₄, a₄, R₄⟩ := magic4_arm R₃ (by exact ha) (readBits_of_readByte hc)
    (by omega) (by omega)
  exact ⟨m₄, .head a₁ (.head a₂ (.head a₃ (.head a₄ (.refl _ _)))), R₄⟩

/-- The arm of a byte of the combined CRC, which goes on to the next. -/
theorem ccrc_arm {label next : Pc} (hl : Parser.arm label =
      (do Parser.combinedCrcByte label; pure next)) {m : State} {r r' : BitReader} {v : UInt32}
    (hR : Reads m r) (h : r.readBits 8 = .ok (v, r')) :
    ∃ m', Arm label m next m' ∧ Reads m' r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads label (by omega) hR h
  refine ⟨_, ?_, hR'.congr (m' := { m with
    pc := label, bsBuff := bb, bsLive := bl, pos := p,
    storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v }) rfl rfl rfl rfl rfl⟩
  unfold Arm
  rw [hl]
  simp only [Parser.combinedCrcByte, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The arm of the last byte of the combined CRC ends the stream (`decompress.c:611-612`). -/
theorem ccrc4_halts {m : State} {r r' : BitReader} {v : UInt32} (hR : Reads m r)
    (h : r.readBits 8 = .ok (v, r')) : ∃ m', Halts .ccrc4 m .streamEnd m' := by
  obtain ⟨bb, bl, p, hg, -⟩ := getBits_reads .ccrc4 (by omega) hR h
  refine ⟨{ m with
    pc := .ccrc4, bsBuff := bb, bsLive := bl, pos := p,
    storedCombinedCRC := m.storedCombinedCRC <<< 8 ||| v }, ?_⟩
  unfold Halts
  simp only [Parser.arm, Parser.combinedCrcByte, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The arm of the last byte of the end-of-stream magic goes on to the combined CRC. -/
theorem endhdr6_arm {m : State} {r r' : BitReader} (hR : Reads m r)
    (h : r.readBits 8 = .ok (0x90, r')) : ∃ m', Arm .endhdr6 m .ccrc1 m' ∧ Reads m' r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads .endhdr6 (by omega) hR h
  refine ⟨{ m with
    pc := .endhdr6, bsBuff := bb, bsLive := bl, pos := p, storedCombinedCRC := 0 }, ?_,
    hR'.congr rfl rfl rfl rfl rfl⟩
  unfold Arm
  simp only [Parser.arm, Parser.expect, bind_assoc]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
  rfl

/-- The arms of the end of a stream, when the reader has its magic and its combined CRC
(`decompress.c:588-612`). -/
theorem trailer_steps {m : State} {r r₁ r₂ r₃ : BitReader} {stored : UInt32} (hR : Reads m r)
    (h₁ : r.readByte = .ok (0x17, r₁)) (h₂ : expectBytes endMagic r₁ = .ok r₂)
    (h₃ : r₂.readBits 32 = .ok (stored, r₃)) :
    ∃ m₁ m₂, Steps .blkhdr1 m .ccrc4 m₁ ∧ Halts .ccrc4 m₁ .streamEnd m₂ := by
  have hb : r.readBits 8 = .ok (0x17, r₁) := readBits_of_readByte h₁
  obtain ⟨bb, bl, p, hg, R₁⟩ := getBits_reads .blkhdr1 (by omega) hR hb
  have a₁ : Arm .blkhdr1 m .endhdr2
      { m with pc := .blkhdr1, bsBuff := bb, bsLive := bl, pos := p } := by
    unfold Arm
    simp only [Parser.arm]
    rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]
    rfl
  rw [expectBytes_eq] at h₂
  have hl : endMagic.toList = [0x72, 0x45, 0x38, 0x50, 0x90] := rfl
  rw [hl] at h₂
  obtain ⟨s₂, e₂, h₂⟩ := expectWith_inv h₂
  obtain ⟨s₃, e₃, h₂⟩ := expectWith_inv h₂
  obtain ⟨s₄, e₄, h₂⟩ := expectWith_inv h₂
  obtain ⟨s₅, e₅, h₂⟩ := expectWith_inv h₂
  obtain ⟨s₆, e₆, h₂⟩ := expectWith_inv h₂
  rw [expectWith_nil] at h₂
  cases h₂
  obtain ⟨_, _, _, a₂, R₂⟩ :=
    expect_arm (label := .endhdr2) (next := .endhdr3) (err := .dataError) rfl R₁ e₂
  obtain ⟨_, _, _, a₃, R₃⟩ :=
    expect_arm (label := .endhdr3) (next := .endhdr4) (err := .dataError) rfl R₂ e₃
  obtain ⟨_, _, _, a₄, R₄⟩ :=
    expect_arm (label := .endhdr4) (next := .endhdr5) (err := .dataError) rfl R₃ e₄
  obtain ⟨_, _, _, a₅, R₅⟩ :=
    expect_arm (label := .endhdr5) (next := .endhdr6) (err := .dataError) rfl R₄ e₅
  obtain ⟨m₆, a₆, R₆⟩ := endhdr6_arm R₅ e₆
  obtain ⟨x, y, t₁, hx, hy⟩ := readBits_split (a := 8) (b := 24) (by omega) (by omega)
    (by omega) h₃
  obtain ⟨y, z, t₂, hy, hz⟩ := readBits_split (a := 8) (b := 16) (by omega) (by omega)
    (by omega) hy
  obtain ⟨z, w, t₃, hz, hw⟩ := readBits_split (a := 8) (b := 8) (by omega) (by omega)
    (by omega) hz
  obtain ⟨m₇, a₇, R₇⟩ := ccrc_arm (label := .ccrc1) (next := .ccrc2) rfl R₆ hx
  obtain ⟨m₈, a₈, R₈⟩ := ccrc_arm (label := .ccrc2) (next := .ccrc3) rfl R₇ hy
  obtain ⟨m₉, a₉, R₉⟩ := ccrc_arm (label := .ccrc3) (next := .ccrc4) rfl R₈ hz
  obtain ⟨m', hh⟩ := ccrc4_halts R₉ hw
  exact ⟨m₉, m', .head a₁ (.head a₂ (.head a₃ (.head a₄ (.head a₅ (.head a₆ (.head a₇
    (.head a₈ (.head a₉ (.refl _ _))))))))), hh⟩

end Bzip2.Proofs.Stdio.Accept.Ends
