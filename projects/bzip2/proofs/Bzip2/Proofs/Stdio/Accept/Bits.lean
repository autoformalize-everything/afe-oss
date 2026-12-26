import Bzip2.Proofs.StreamInvariance.Header.Bits
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.StreamInvariance.Symbols.Run

/-!
# Stdio proofs: the parser takes the bits a reader has

The other direction of `Machine.getBits_ok`: when the reader that the parser's machine `Reads`
has the `n` bits that a `GET_BITS` (`decompress.c:43-65`) asks for, the `GET_BITS` finds them
(`getBits_reads`). With it, the arms of the stream header, of a block magic and of the end of the
stream that read one byte and check it go on when the reader has the byte they want.
-/

namespace Bzip2.Proofs.Stdio.Accept.Bits

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Machine.Fill Bzip2.Proofs.StreamInvariance.Header.Bits

/-- A read of `n ≤ 32` bits that succeeds had the bits. -/
theorem le_remaining {r r' : BitReader} {n : Nat} {v : UInt32} (hn : n ≤ 32)
    (h : r.readBits n = .ok (v, r')) : n ≤ r.remaining := by
  by_contra hc
  rw [Bzip2.Proofs.Huffman.Bits.readBits_eof r n hn (by omega)] at h
  cases h

/-- `GET_BITS` finds the bits that the reader has, leaving the window and the bit buffer as the
reader after them accounts for. -/
theorem getBits_reads (label : Pc) {n : Nat} (hn : n ≤ 24) {m : State} {r r' : BitReader}
    {v : UInt32} (hR : Reads m r) (h : r.readBits n = .ok (v, r')) :
    ∃ (bb : UInt32) (bl p : Nat),
      (getBits label n).run.run m =
        (.ok v, { m with pc := label, bsBuff := bb, bsLive := bl, pos := p }) ∧
      Reads { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } r' := by
  rcases hg : (getBits label n).run.run m with ⟨e | w, m'⟩
  · exfalso
    obtain ⟨hi, he, hp, hl, hrp, hb⟩ := id hR
    have hinv : FillInv r.data n { m with pc := label } :=
      ⟨hi, he, hp, by simp only; omega, by simp only; omega,
        by simp only; rw [show 8 * m.pos - m.bsLive = r.pos by omega]; exact hb⟩
    obtain ⟨⟨-, -, -, -, hl8, -⟩, -, hpos, hdone⟩ :=
      fill_spec r.data n hn { m with pc := label } hinv
    have hrem := le_remaining (by omega) h
    rw [getBits_run] at hg
    split at hg
    · cases hg
    rename_i hlt
    simp only [BitReader.remaining] at hrem
    simp only at hpos
    omega
  · obtain ⟨r'', hr, hR', hm⟩ := getBits_ok label n hn m r hR w m' hg
    rw [h, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨m'.bsBuff, m'.bsLive, m'.pos, ?_⟩
    rw [hm]
    exact ⟨rfl, hR'⟩

/-- A `GET_BITS` and then the code `f`, when the reader has the bits. -/
theorem getBits_bind {β : Type} (label : Pc) {n : Nat} (hn : n ≤ 24) (f : UInt32 → M β)
    {m : State} {r r' : BitReader} {v : UInt32} (hR : Reads m r)
    (h : r.readBits n = .ok (v, r')) :
    ∃ (bb : UInt32) (bl p : Nat),
      (getBits label n >>= f).run.run m =
        (f v).run.run { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } ∧
      Reads { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_reads label hn hR h
  refine ⟨bb, bl, p, ?_, hR'⟩
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hg]

/-- One bit that the reader has is a read of one bit, 0 or 1. -/
theorem readBits_of_readBit {r r' : BitReader} {b : Bool} (h : r.readBit = .ok (b, r')) :
    r.readBits 1 = .ok ((if b then 1 else 0), r') := by
  have hrem : 1 ≤ r.remaining := by
    by_contra hc
    have hend : r.atEnd = true := by
      simp only [BitReader.atEnd, decide_eq_true_eq]
      simp only [BitReader.remaining] at hc
      omega
    simp [BitReader.readBit, hend] at h
  obtain ⟨v, hv, -⟩ := Bzip2.Proofs.Huffman.Bits.readBits_ok r 1 (by omega) (by omega) hrem
  obtain ⟨hb', hv01⟩ := readBit_of_readBits hv
  rw [h, Except.ok.injEq, Prod.mk.injEq] at hb'
  obtain ⟨hb, hr⟩ := hb'
  rw [hv, ← hr]
  have : v = if b then 1 else 0 := by
    rcases hv01 with rfl | rfl <;> subst hb <;> rfl
  rw [this]

/-- A byte that the reader has is a read of 8 bits with its value. -/
theorem readBits_of_readByte {r r' : BitReader} {c : UInt8} (h : r.readByte = .ok (c, r')) :
    r.readBits 8 = .ok (c.toUInt32, r') := by
  unfold BitReader.readByte at h
  rcases hv : r.readBits 8 with e | ⟨v, r''⟩
  · rw [hv] at h
    cases h
  rw [hv] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlt := readBits_lt (by omega) (by omega) hv
  have : v.toUInt8.toUInt32 = v := by
    apply UInt32.toNat_inj.mp
    rw [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8]
    exact Nat.mod_eq_of_lt hlt
  rw [this]

/-- A read of `a + b` bits that succeeds is a read of `a` bits and then one of `b`. -/
theorem readBits_split {r r' : BitReader} {a b : Nat} {v : UInt32} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 32) (h : r.readBits (a + b) = .ok (v, r')) :
    ∃ (x y : UInt32) (r₁ : BitReader),
      r.readBits a = .ok (x, r₁) ∧ r₁.readBits b = .ok (y, r') := by
  have hrem := le_remaining hab h
  obtain ⟨x, hx, -⟩ := Bzip2.Proofs.Huffman.Bits.readBits_ok r a ha (by omega) (by omega)
  have hrem₁ := Bzip2.Proofs.StreamInvariance.Header.Bits.readBits_spec ha (by omega) hx
  have hb' : b ≤ ({ r with pos := r.pos + a } : BitReader).remaining := by
    simp only [BitReader.remaining] at hrem ⊢
    omega
  obtain ⟨y, hy, -⟩ := Bzip2.Proofs.Huffman.Bits.readBits_ok _ b hb (by omega) hb'
  obtain ⟨w, hw, -⟩ := readBits_add ha hb hab hx hy
  rw [h, Except.ok.injEq, Prod.mk.injEq] at hw
  exact ⟨x, y, _, hx, hw.2 ▸ hy⟩

/-- The arm of a label that is `Parser.expect` goes on at its next label when the reader has the
byte it wants. -/
theorem expect_arm {label next : Pc} {want : UInt32} {err : Ret}
    (hl : Parser.arm label = Parser.expect label want err next) {m : State} {r r' : BitReader}
    (hR : Reads m r) (h : r.readBits 8 = .ok (want, r')) :
    ∃ (bb : UInt32) (bl p : Nat),
      Arm label m next { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } ∧
      Reads { m with pc := label, bsBuff := bb, bsLive := bl, pos := p } r' := by
  obtain ⟨bb, bl, p, hg, hR'⟩ := getBits_bind label (by omega)
    (fun uc => if uc != want then stop err else pure next) hR h
  refine ⟨bb, bl, p, ?_, hR'⟩
  unfold Arm
  rw [hl]
  refine hg.trans ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

end Bzip2.Proofs.Stdio.Accept.Bits
