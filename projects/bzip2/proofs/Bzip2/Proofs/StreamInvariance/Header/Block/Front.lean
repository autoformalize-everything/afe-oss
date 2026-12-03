import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.StreamInvariance.Header.Bits
import Bzip2.Proofs.Decompress.Stream

/-!
# Stream invariance, block header: the magic, the CRC, the randomisation bit and `origPtr`

The arms from `.blkhdr1` to `.mapping1` (`decompress.c:222-264`) read what the first lines of
`Header.parse` and `Decompress.Stream.blocks` read: the first byte `0x31` and the other five bytes
of the block magic (`expectBytes`), the block CRC (four bytes, shifted in: one `readBits 32`), the
randomisation bit and the three bytes of `origPtr` (one `readBits 24`). `front` is the statement
that follows a path of arms through them.
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Front

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms Bzip2.Proofs.StreamInvariance.Header.Step
  Bzip2.Proofs.StreamInvariance.Header.Bits Bzip2.Proofs.Decompress.Stream

/-! ### The reads of the oracle -/

/-- `expectWith`, one byte more. -/
theorem expectWith_step {e : Error} {b : UInt8} {l : List UInt8} {r r₁ r' : BitReader}
    (h : r.readByte = .ok (b, r₁)) (h' : expectWith e l r₁ = .ok r') :
    expectWith e (b :: l) r = .ok r' := by
  rw [expectWith_cons, h]
  simp only [bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact h'

/-- The five bytes after the first of a block magic (`decompress.c:226-235`), read one after the
other, are what `expectBytes` reads. -/
theorem expectBytes_blockMagic {r r₁ r₂ r₃ r₄ r₅ : BitReader}
    (h₁ : r.readBits 8 = .ok (0x41, r₁)) (h₂ : r₁.readBits 8 = .ok (0x59, r₂))
    (h₃ : r₂.readBits 8 = .ok (0x26, r₃)) (h₄ : r₃.readBits 8 = .ok (0x53, r₄))
    (h₅ : r₄.readBits 8 = .ok (0x59, r₅)) :
    Bzip2.Oracle.Decompress.Stream.expectBytes
      Bzip2.Oracle.Decompress.Stream.blockMagic r = .ok r₅ := by
  rw [expectBytes_eq]
  exact expectWith_step (readByte_of_readBits h₁) (expectWith_step (readByte_of_readBits h₂)
    (expectWith_step (readByte_of_readBits h₃) (expectWith_step (readByte_of_readBits h₄)
      (expectWith_step (readByte_of_readBits h₅) (by rw [expectWith_nil]; rfl)))))

/-- Three bytes read one after the other are a read of 24 bits. -/
theorem readBits_24 {r r₁ r₂ r₃ : BitReader} {x y z : UInt32} (h₁ : r.readBits 8 = .ok (x, r₁))
    (h₂ : r₁.readBits 8 = .ok (y, r₂)) (h₃ : r₂.readBits 8 = .ok (z, r₃)) :
    ∃ w : UInt32, r.readBits 24 = .ok (w, r₃) ∧
      w.toNat = (x.toNat * 256 + y.toNat) * 256 + z.toNat := by
  obtain ⟨w₂, hw₂, hv₂⟩ := readBits_add (by omega) (by omega) (by omega) h₁ h₂
  obtain ⟨w₃, hw₃, hv₃⟩ := readBits_add (by omega) (by omega) (by omega) hw₂ h₃
  exact ⟨w₃, hw₃, by rw [hv₃, hv₂]; rfl⟩

/-- Four bytes read one after the other are a read of 32 bits. -/
theorem readBits_32 {r r₁ r₂ r₃ r₄ : BitReader} {x y z u : UInt32}
    (h₁ : r.readBits 8 = .ok (x, r₁)) (h₂ : r₁.readBits 8 = .ok (y, r₂))
    (h₃ : r₂.readBits 8 = .ok (z, r₃)) (h₄ : r₃.readBits 8 = .ok (u, r₄)) :
    ∃ w : UInt32, r.readBits 32 = .ok (w, r₄) ∧
      w.toNat = ((x.toNat * 256 + y.toNat) * 256 + z.toNat) * 256 + u.toNat := by
  obtain ⟨w₃, hw₃, hv₃⟩ := readBits_24 h₁ h₂ h₃
  obtain ⟨w₄, hw₄, hv₄⟩ := readBits_add (by omega) (by omega) (by omega) hw₃ h₄
  exact ⟨w₄, hw₄, by rw [hv₄, hv₃]; rfl⟩

/-- The four bytes of the block CRC, shifted in from below as the parser does
(`decompress.c:242-249`), are the 32 bits. -/
theorem crc_eq {x y z u w : UInt32} (hx : x.toNat < 256) (hy : y.toNat < 256)
    (hz : z.toNat < 256) (hu : u.toNat < 256)
    (hw : w.toNat = ((x.toNat * 256 + y.toNat) * 256 + z.toNat) * 256 + u.toNat) :
    (((((0 : UInt32) <<< 8 ||| x) <<< 8 ||| y) <<< 8 ||| z) <<< 8 ||| u) = w := by
  apply UInt32.toNat_inj.mp
  rw [shl_or_toNat _ _ hu, shl_or_toNat _ _ hz, shl_or_toNat _ _ hy, shl_or_toNat _ _ hx, hw]
  simp only [UInt32.toNat_zero]
  omega

/-- The range of `origPtr` (`decompress.c:261-264`), from its three bytes. -/
theorem ptr_le {a o₁ o₂ o₃ t L : Nat} (ha : a = (0 * 256 + o₁) * 256 + o₂)
    (h : a * 256 + o₃ ≤ 10 + 100000 * L) (ht : t = (o₁ * 256 + o₂) * 256 + o₃) :
    t ≤ 10 + 100000 * L := by
  omega

/-- `origPtr` as the parser builds it from its three bytes (`decompress.c:254-259`). -/
theorem ptr_eq {a o₁ o₂ o₃ t : Nat} (ha : a = (0 * 256 + o₁) * 256 + o₂)
    (ht : t = (o₁ * 256 + o₂) * 256 + o₃) : a * 256 + o₃ = t := by
  omega

/-! ### The arms -/

/-- The arms of the second to fifth byte of the block magic (`decompress.c:226-234`). -/
theorem arm_blkhdr_mid {pc next : Pc} {want : UInt32}
    (hl : (pc = .blkhdr2 ∧ want = 0x41 ∧ next = .blkhdr3) ∨
      (pc = .blkhdr3 ∧ want = 0x59 ∧ next = .blkhdr4) ∨
      (pc = .blkhdr4 ∧ want = 0x26 ∧ next = .blkhdr5) ∨
      (pc = .blkhdr5 ∧ want = 0x53 ∧ next = .blkhdr6))
    {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm pc m pc' m') :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (want, r') ∧ pc' = next ∧
      m' = { m with pc := pc, bsBuff := bb, bsLive := bl, pos := p } ∧ Reads m' r' := by
  unfold Arm at h
  rcases hl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Parser.arm] at h
    exact run_expect hR h

/-- The arms of the four bytes of the block CRC (`decompress.c:242-249`). -/
theorem arm_bcrc {pc next : Pc}
    (hl : (pc = .bcrc1 ∧ next = .bcrc2) ∨ (pc = .bcrc2 ∧ next = .bcrc3) ∨
      (pc = .bcrc3 ∧ next = .bcrc4) ∨ (pc = .bcrc4 ∧ next = .randbit))
    {m : State} {r : BitReader} (hR : Reads m r) {pc' : Pc} {m' : State}
    (h : Arm pc m pc' m') :
    ∃ (v : UInt32) (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (v, r') ∧
      pc' = next ∧
      m' = { m with
        pc := pc, bsBuff := bb, bsLive := bl, pos := p,
        storedBlockCRC := m.storedBlockCRC <<< 8 ||| v } ∧ Reads m' r' := by
  unfold Arm at h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [Parser.arm] at h
    exact run_blockCrcByte hR h

/-- From the first byte of a block to the symbol map (`decompress.c:222-264`): the arms read the
byte `0x31` and the five bytes of the block magic, the block CRC, the randomisation bit and
`origPtr` as `blocks` and `Header.parse` do, and `origPtr` is in range. They leave the state `mx`,
at the first group flag, and what is left of the path goes on from it. -/
theorem front {m : State} {r : BitReader} (hR : Reads m r) {m₁ : State}
    (hs : HS .blkhdr1 m .mtf1 m₁) :
    ∃ (r₁ ra rA rB r₃ : BitReader) (crc ptr : UInt32) (b : Bool) (mx : State),
      r.readByte = .ok (0x31, r₁) ∧
      Bzip2.Oracle.Decompress.Stream.expectBytes Bzip2.Oracle.Decompress.Stream.blockMagic r₁ =
        .ok ra ∧
      ra.readBits 32 = .ok (crc, rA) ∧ rA.readBit = .ok (b, rB) ∧
      rB.readBits 24 = .ok (ptr, r₃) ∧ ptr.toNat ≤ 10 + 100000 * m.blockSize100k ∧
      HS .mapping1 mx .mtf1 m₁ ∧ Reads mx r₃ ∧ mx.storedBlockCRC = crc ∧ mx.blockRandomised = b ∧
      mx.origPtr = ptr.toNat ∧ mx.i = 0 ∧ mx.inUse16 = m.inUse16 ∧
      mx.blockSize100k = m.blockSize100k := by
  -- `blkhdr1`
  obtain ⟨pc₁, m₂, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨v, r₁, bb₁, bl₁, p₁, hr₁, hv, hm₂, hR₂⟩ := arm_blkhdr1 hR ha
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · have := hs_E hs (by simp [inE])
    simp [inE] at this
  subst hm₂
  -- `blkhdr2` to `blkhdr5`
  obtain ⟨pc₂, m₃, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨r₂, bb₂, bl₂, p₂, hr₂, rfl, hm₃, hR₃⟩ :=
    arm_blkhdr_mid (Or.inl ⟨rfl, rfl, rfl⟩) hR₂ ha
  subst hm₃
  obtain ⟨pc₃, m₄, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨r₃, bb₃, bl₃, p₃, hr₃, rfl, hm₄, hR₄⟩ :=
    arm_blkhdr_mid (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hR₃ ha
  subst hm₄
  obtain ⟨pc₄, m₅, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨r₄, bb₄, bl₄, p₄, hr₄, rfl, hm₅, hR₅⟩ :=
    arm_blkhdr_mid (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hR₄ ha
  subst hm₅
  obtain ⟨pc₅, m₆, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨r₅, bb₅, bl₅, p₅, hr₅, rfl, hm₆, hR₆⟩ :=
    arm_blkhdr_mid (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hR₅ ha
  subst hm₆
  -- `blkhdr6`
  obtain ⟨pc₆, m₇, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨r₆, bb₆, bl₆, p₆, hr₆, rfl, hm₇, hR₇⟩ := arm_blkhdr6 hR₆ ha
  subst hm₇
  -- `bcrc1` to `bcrc4`
  obtain ⟨pc₇, m₈, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨x, c₁, bb₇, bl₇, p₇, hx, rfl, hm₈, hR₈⟩ := arm_bcrc (Or.inl ⟨rfl, rfl⟩) hR₇ ha
  subst hm₈
  obtain ⟨pc₈, m₉, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨y, c₂, bb₈, bl₈, p₈, hy, rfl, hm₉, hR₉⟩ :=
    arm_bcrc (Or.inr (Or.inl ⟨rfl, rfl⟩)) hR₈ ha
  subst hm₉
  obtain ⟨pc₉, m₁₀, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨z, c₃, bb₉, bl₉, p₉, hz, rfl, hm₁₀, hR₁₀⟩ :=
    arm_bcrc (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hR₉ ha
  subst hm₁₀
  obtain ⟨pc₁₀, m₁₁, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨u, c₄, bb₁₀, bl₁₀, p₁₀, hu, rfl, hm₁₁, hR₁₁⟩ :=
    arm_bcrc (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) hR₁₀ ha
  subst hm₁₁
  -- `randbit`
  obtain ⟨pc₁₁, m₁₂, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨q, rb, bb₁₁, bl₁₁, p₁₁, hq, rfl, hm₁₂, hR₁₂⟩ := arm_randbit hR₁₁ ha
  subst hm₁₂
  -- `origptr1` to `origptr3`
  obtain ⟨pc₁₂, m₁₃, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨o₁, s₁, bb₁₂, bl₁₂, p₁₂, ho₁, rfl, hm₁₃, hR₁₃⟩ :=
    arm_origptr (Or.inl ⟨rfl, rfl⟩) hR₁₂ ha
  subst hm₁₃
  obtain ⟨pc₁₃, m₁₄, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨o₂, s₂, bb₁₃, bl₁₃, p₁₃, ho₂, rfl, hm₁₄, hR₁₄⟩ :=
    arm_origptr (Or.inr ⟨rfl, rfl⟩) hR₁₃ ha
  subst hm₁₄
  obtain ⟨pc₁₄, m₁₅, ha, hs⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨o₃, s₃, bb₁₄, bl₁₄, p₁₄, ho₃, rfl, hle, hm₁₅, hR₁₅⟩ := arm_origptr3 hR₁₄ ha
  subst hm₁₅
  -- what the arms read, as the oracle reads it
  obtain ⟨w, hw, hwv⟩ := readBits_32 hx hy hz hu
  have hcrc := crc_eq (by simpa using readBits_lt (by norm_num) (by norm_num) hx)
    (by simpa using readBits_lt (by norm_num) (by norm_num) hy)
    (by simpa using readBits_lt (by norm_num) (by norm_num) hz)
    (by simpa using readBits_lt (by norm_num) (by norm_num) hu) hwv
  subst hcrc
  obtain ⟨hb, -⟩ := readBit_of_readBits hq
  obtain ⟨t, ht, htv⟩ := readBits_24 ho₁ ho₂ ho₃
  refine ⟨r₁, r₆, c₄, rb, s₃, _, t, q == 1, _, ?_,
    expectBytes_blockMagic hr₂ hr₃ hr₄ hr₅ hr₆, hw, hb, ht, ?_, hs, hR₁₅, rfl, rfl, ?_, rfl, rfl,
    rfl⟩
  · rw [readByte_of_readBits hr₁]
    rfl
  · exact ptr_le rfl hle htv
  · exact ptr_eq rfl htv

end Bzip2.Proofs.StreamInvariance.Header.Block.Front
