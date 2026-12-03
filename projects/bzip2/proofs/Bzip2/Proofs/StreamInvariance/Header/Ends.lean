import Bzip2.Proofs.StreamInvariance.Header.Bits
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.Decompress.Stream
import Bzip2.Oracle.Decompress.Stream

/-!
# Stream invariance: the arms that read the two ends of a stream

The arms of the stream header (`magic1` to `magic4`, `decompress.c:197-209`) read what
`readHeader` reads: the bytes `B`, `Z`, `h` and a level byte `1` to `9` (`stream_header`). The
arms from the first byte of a block or of the end of the stream (`blkhdr1`, `decompress.c:222-225`)
through the end-of-stream magic and the stored combined CRC (`endhdr2` to `ccrc4`,
`decompress.c:588-612`) read what `blocks` reads at the end of a stream: `0x17`, `endMagic` and
the 32 bits of the CRC (`trailer`).

Both follow the path of arms (`Arms.HS`, taken from `Steps`) one arm at a time with the lemmas
of `Header.Step`, and put the bytes they read together as the oracle's loops read them
(`Bzip2.Proofs.Decompress.Stream.expectWith`: `expectWith_cons_ok`; the four bytes of the CRC are
one read of 32 bits: `readBits_four`).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Ends

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms Bzip2.Proofs.StreamInvariance.Header.Step
  Bzip2.Proofs.StreamInvariance.Header.Bits
open Bzip2.Proofs.Decompress.Stream (expectWith expectWith_cons expectWith_nil readHeader_eq
  expectBytes_eq)

/-- `expectWith` of a byte that the reader has next, and then of more bytes that it has. -/
theorem expectWith_cons_ok {e : Error} {b : UInt8} {v : UInt32} (hv : v.toUInt8 = b)
    {l : List UInt8} {r r₁ r' : BitReader} (h : r.readBits 8 = .ok (v, r₁))
    (hl : expectWith e l r₁ = .ok r') : expectWith e (b :: l) r = .ok r' := by
  rw [expectWith_cons, readByte_of_readBits h]
  show (if ((v.toUInt8, r₁).1 != b) = true then throw e else expectWith e l (v.toUInt8, r₁).2) = _
  simp only [hv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact hl

/-- The arm of a label that is `Parser.expect` reads the byte it wants, with the window and the
bit buffer as `GET_BITS` left them, and goes on at its next label. -/
theorem arm_expect {label next : Pc} {want : UInt32} {err : Ret}
    (hl : Parser.arm label = Parser.expect label want err next) {m : State} {r : BitReader}
    (hR : Reads m r) {pc' : Pc} {m' : State} (h : Arm label m pc' m') :
    ∃ (r' : BitReader) (bb : UInt32) (bl p : Nat), r.readBits 8 = .ok (want, r') ∧ pc' = next ∧
      m' = { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } ∧ Reads m' r' := by
  unfold Arm at h
  rw [hl] at h
  exact run_expect hR h

/-- Four bytes read in a row are one read of 32 bits, with the value that the parser builds by
shifting the bytes into the stored combined CRC, from 0 (`decompress.c:601-609`). -/
theorem readBits_four {r ra rb rc rd : BitReader} {a b c d : UInt32}
    (h1 : r.readBits 8 = .ok (a, ra)) (h2 : ra.readBits 8 = .ok (b, rb))
    (h3 : rb.readBits 8 = .ok (c, rc)) (h4 : rc.readBits 8 = .ok (d, rd)) :
    r.readBits 32 =
      .ok (((((0 : UInt32) <<< 8 ||| a) <<< 8 ||| b) <<< 8 ||| c) <<< 8 ||| d, rd) := by
  obtain ⟨x, hx, hxv⟩ := readBits_add (by omega) (by omega) (by omega) h1 h2
  obtain ⟨y, hy, hyv⟩ := readBits_add (by omega) (by omega) (by omega) hx h3
  obtain ⟨z, hz, hzv⟩ := readBits_add (by omega) (by omega) (by omega) hy h4
  have ha := readBits_lt (by omega) (by omega) h1
  have hb := readBits_lt (by omega) (by omega) h2
  have hc := readBits_lt (by omega) (by omega) h3
  have hd := readBits_lt (by omega) (by omega) h4
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have e : z = ((((0 : UInt32) <<< 8 ||| a) <<< 8 ||| b) <<< 8 ||| c) <<< 8 ||| d := by
    apply UInt32.toNat_inj.mp
    rw [hzv, shl_or_toNat _ _ (by omega), shl_or_toNat _ _ (by omega),
      shl_or_toNat _ _ (by omega), shl_or_toNat _ _ (by omega), h0, hyv, hxv]
    omega
  rw [← e]
  exact hz

/-- The arms from `.magic1` to `.blkhdr1` read the stream header as `readHeader` does
(`decompress.c:197-209`). -/
theorem stream_header (r : BitReader) (m₀ m₁ : State) (hR : Reads m₀ r)
    (hs : Steps .magic1 m₀ .blkhdr1 m₁) :
    ∃ (level : Nat) (r₁ : BitReader),
      Bzip2.Oracle.Decompress.Stream.readHeader r = .ok (level, r₁) ∧ Reads m₁ r₁ ∧
      m₁.blockSize100k = level ∧ 1 ≤ level ∧ level ≤ 9 := by
  obtain ⟨pc₁, ma, ha, h1⟩ := hs_step (hs_of_steps hs) (by decide)
  obtain ⟨r₁, bb₁, bl₁, p₁, hr₁, rfl, rfl, hR₁⟩ := arm_expect rfl hR ha
  obtain ⟨pc₂, mb, hb, h2⟩ := hs_step h1 (by decide)
  obtain ⟨r₂, bb₂, bl₂, p₂, hr₂, rfl, rfl, hR₂⟩ := arm_expect rfl hR₁ hb
  obtain ⟨pc₃, mc, hc, h3⟩ := hs_step h2 (by decide)
  obtain ⟨r₃, bb₃, bl₃, p₃, hr₃, rfl, rfl, hR₃⟩ := arm_expect rfl hR₂ hc
  obtain ⟨pc₄, md, hd, h4⟩ := hs_step h3 (by decide)
  obtain ⟨v, r₄, hr₄, hv1, hv2, rfl, hbs, hR₄, -⟩ := arm_magic4 hR₃ hd
  obtain rfl := hs_blkhdr1_self h4
  refine ⟨v.toNat - 0x30, r₄, ?_, hR₄, hbs, by omega, by omega⟩
  rw [readHeader_eq]
  have hmagic : expectWith .magic Bzip2.Oracle.Decompress.Stream.headerMagic.toList r =
      .ok r₃ :=
    expectWith_cons_ok (by rfl) hr₁ (expectWith_cons_ok (by rfl) hr₂
      (expectWith_cons_ok (by rfl) hr₃ (by rw [expectWith_nil]; rfl)))
  have hnat := toUInt8_toNat_of_readBits hr₄
  have hcond : (v.toUInt8 < 0x31 || v.toUInt8 > 0x39) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, gt_iff_lt,
      UInt8.reduceToNat]
    omega
  rw [hmagic]
  show (do
      let x ← r₃.readByte
      if (x.1 < 0x31 || x.1 > 0x39) = true then throw Error.magic
      return (x.1.toNat - 0x30, x.2)) = _
  rw [readByte_of_readBits hr₄]
  show (if (v.toUInt8 < 0x31 || v.toUInt8 > 0x39) = true then throw Error.magic else
    pure (v.toUInt8.toNat - 0x30, r₄)) = _
  rw [hcond, hnat]
  rfl

/-- The arms from `.blkhdr1` through the end-of-stream magic and the stored combined CRC read
what `blocks` reads at the end of a stream (`decompress.c:588-612`). -/
theorem trailer (r : BitReader) (m₀ m₁ m₂ : State) (hR : Reads m₀ r)
    (hs : Steps .blkhdr1 m₀ .ccrc4 m₁) (hh : Halts .ccrc4 m₁ .streamEnd m₂) :
    ∃ (r₁ r₂ r₃ : BitReader) (stored : UInt32), r.readByte = .ok (0x17, r₁) ∧
      Bzip2.Oracle.Decompress.Stream.expectBytes Bzip2.Oracle.Decompress.Stream.endMagic r₁ =
        .ok r₂ ∧
      r₂.readBits 32 = .ok (stored, r₃) ∧ m₂.storedCombinedCRC = stored ∧ Reads m₂ r₃ := by
  obtain ⟨pc₁, ma, ha, h1⟩ := hs_step (hs_of_steps hs) (by decide)
  obtain ⟨v, r₁, bb₁, bl₁, p₁, hr₁, hv, rfl, hR₁⟩ := arm_blkhdr1 hR ha
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := hs_B h1 (by decide)
    simp [inB] at this
  obtain ⟨pc₂, mb, hb, h2⟩ := hs_step h1 (by decide)
  obtain ⟨r₂, bb₂, bl₂, p₂, hr₂, rfl, rfl, hR₂⟩ := arm_expect rfl hR₁ hb
  obtain ⟨pc₃, mc, hc, h3⟩ := hs_step h2 (by decide)
  obtain ⟨r₃, bb₃, bl₃, p₃, hr₃, rfl, rfl, hR₃⟩ := arm_expect rfl hR₂ hc
  obtain ⟨pc₄, md, hd, h4⟩ := hs_step h3 (by decide)
  obtain ⟨r₄, bb₄, bl₄, p₄, hr₄, rfl, rfl, hR₄⟩ := arm_expect rfl hR₃ hd
  obtain ⟨pc₅, me, he, h5⟩ := hs_step h4 (by decide)
  obtain ⟨r₅, bb₅, bl₅, p₅, hr₅, rfl, rfl, hR₅⟩ := arm_expect rfl hR₄ he
  obtain ⟨pc₆, mf, hf, h6⟩ := hs_step h5 (by decide)
  obtain ⟨r₆, bb₆, bl₆, p₆, hr₆, rfl, rfl, hR₆⟩ := arm_endhdr6 hR₅ hf
  obtain ⟨pc₇, mg, hg, h7⟩ := hs_step h6 (by decide)
  obtain ⟨c₁, r₇, bb₇, bl₇, p₇, hr₇, rfl, rfl, hR₇⟩ := arm_ccrc (Or.inl ⟨rfl, rfl⟩) hR₆ hg
  obtain ⟨pc₈, mh, hh₈, h8⟩ := hs_step h7 (by decide)
  obtain ⟨c₂, r₈, bb₈, bl₈, p₈, hr₈, rfl, rfl, hR₈⟩ :=
    arm_ccrc (Or.inr (Or.inl ⟨rfl, rfl⟩)) hR₇ hh₈
  obtain ⟨pc₉, mi, hi, h9⟩ := hs_step h8 (by decide)
  obtain ⟨c₃, r₉, bb₉, bl₉, p₉, hr₉, rfl, rfl, hR₉⟩ :=
    arm_ccrc (Or.inr (Or.inr ⟨rfl, rfl⟩)) hR₈ hi
  obtain rfl := hs_ccrc4_self h9
  obtain ⟨c₄, r₁₀, bb₁₀, bl₁₀, p₁₀, hr₁₀, rfl, hR₁₀⟩ := halts_ccrc4 hR₉ hh
  refine ⟨r₁, r₆, r₁₀, _, readByte_of_readBits hr₁, ?_, readBits_four hr₇ hr₈ hr₉ hr₁₀, rfl,
    hR₁₀⟩
  rw [expectBytes_eq]
  exact expectWith_cons_ok (by rfl) hr₂ (expectWith_cons_ok (by rfl) hr₃
    (expectWith_cons_ok (by rfl) hr₄ (expectWith_cons_ok (by rfl) hr₅
      (expectWith_cons_ok (by rfl) hr₆ (by rw [expectWith_nil]; rfl)))))

end Bzip2.Proofs.StreamInvariance.Header.Ends
