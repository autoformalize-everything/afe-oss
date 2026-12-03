import Bzip2.Proofs.Huffman.Bits

/-!
# Stream invariance, header: reads of the one-shot reader

The parser reads a field of the block header in pieces (`GET_UCHAR` per byte of the block CRC
and of `origPtr`, `decompress.c:241-259`, `GET_BIT` per bit), where `Header.parse` reads it at
once (`readBits 32`, `readBits 24`, `readBit`). This module says when those agree:
`readBits_spec` (what a successful `readBits` takes), `readBits_add` (two reads in a row are one
read of both), `readBit_of_readBits` (a one-bit `readBits` is a `readBit`), `readByte_of_readBits`
and `shl_or_toNat` (shifting a byte into a `UInt32`, as the parser builds the CRCs).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Bits

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Huffman.Bits

/-- A successful read of `0 < n ≤ 32` bits takes the next `n` bits, as a number. -/
theorem readBits_spec {r r' : BitReader} {n : Nat} {v : UInt32} (hn0 : 0 < n) (hn : n ≤ 32)
    (h : r.readBits n = .ok (v, r')) :
    n ≤ r.remaining ∧ r' = { r with pos := r.pos + n } ∧ v.toNat = valAt r.data r.pos n := by
  by_cases hr : n ≤ r.remaining
  · obtain ⟨v', h', hv'⟩ := readBits_ok r n hn0 hn hr
    rw [h'] at h
    cases h
    refine ⟨hr, rfl, ?_⟩
    rw [hv', take_bits r n hr]
    rfl
  · rw [readBits_eof r n hn (by omega)] at h
    cases h

/-- The value of a successful read of `n ≤ 32` bits is below `2 ^ n`. -/
theorem readBits_lt {r r' : BitReader} {n : Nat} {v : UInt32} (hn0 : 0 < n) (hn : n ≤ 32)
    (h : r.readBits n = .ok (v, r')) : v.toNat < 2 ^ n := by
  rw [(readBits_spec hn0 hn h).2.2]
  exact valAt_lt _ _ _

/-- Two reads in a row, of `a` and then `b` bits, are one read of `a + b ≤ 32` bits. -/
theorem readBits_add {r r₁ r₂ : BitReader} {a b : Nat} {x y : UInt32} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 32) (h₁ : r.readBits a = .ok (x, r₁)) (h₂ : r₁.readBits b = .ok (y, r₂)) :
    ∃ v : UInt32, r.readBits (a + b) = .ok (v, r₂) ∧ v.toNat = x.toNat * 2 ^ b + y.toNat := by
  obtain ⟨hr₁, rfl, hx⟩ := readBits_spec ha (by omega) h₁
  obtain ⟨hr₂, rfl, hy⟩ := readBits_spec hb (by omega) h₂
  have hr : a + b ≤ r.remaining := by
    simp only [BitReader.remaining] at hr₁ hr₂ ⊢
    omega
  obtain ⟨v, hv, hv'⟩ := readBits_ok r (a + b) (by omega) hab hr
  refine ⟨v, ?_, ?_⟩
  · rw [hv, Nat.add_assoc]
  · rw [hv', take_bits r _ hr, hx, hy]
    exact valAt_add _ _ _ _

/-- A read of one bit is `readBit`: the bit is set when the value is 1, and the value is 0 or 1. -/
theorem readBit_of_readBits {r r' : BitReader} {v : UInt32} (h : r.readBits 1 = .ok (v, r')) :
    r.readBit = .ok (v == 1, r') ∧ (v = 0 ∨ v = 1) := by
  obtain ⟨hr, rfl, hv⟩ := readBits_spec (by omega) (by omega) h
  have hend : r.atEnd = false := by
    simp only [BitReader.atEnd, decide_eq_false_iff_not]
    simp only [BitReader.remaining] at hr
    omega
  rw [readBit_eq r hend]
  have hv1 : v.toNat = if bitAt r.data r.pos then 1 else 0 := by
    rw [hv]
    simp only [valAt, List.range'_one, List.map_cons, List.map_nil, val, List.foldl_cons,
      List.foldl_nil]
    split <;> rfl
  have hv01 : v = (if bitAt r.data r.pos then 1 else 0) := by
    apply UInt32.toNat_inj.mp
    rw [hv1]
    split <;> rfl
  refine ⟨?_, ?_⟩
  · rw [hv01]
    cases bitAt r.data r.pos <;> rfl
  · rw [hv01]
    cases bitAt r.data r.pos
    · exact .inl rfl
    · exact .inr rfl

/-- `readByte` is a read of 8 bits, truncated to a byte. -/
theorem readByte_of_readBits {r r' : BitReader} {v : UInt32} (h : r.readBits 8 = .ok (v, r')) :
    r.readByte = .ok (v.toUInt8, r') := by
  unfold BitReader.readByte
  rw [h]

/-- A read of 8 bits truncated to a byte keeps its value. -/
theorem toUInt8_toNat_of_readBits {r r' : BitReader} {v : UInt32}
    (h : r.readBits 8 = .ok (v, r')) : v.toUInt8.toNat = v.toNat := by
  have := readBits_lt (by omega) (by omega) h
  simp only [UInt32.toNat_toUInt8]
  exact Nat.mod_eq_of_lt this

/-- Shifting a byte `y` into a `UInt32` from below (`(x << 8) | y`, as `decompress.c:245` does
for the block CRC). -/
theorem shl_or_toNat (x y : UInt32) (hy : y.toNat < 256) :
    (x <<< 8 ||| y).toNat = x.toNat % 16777216 * 256 + y.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have h1 : x.toNat <<< ((8 : UInt32).toNat % 32) % 2 ^ 32 = (x.toNat % 16777216) <<< 8 := by
    simp only [Nat.shiftLeft_eq]
    rw [show (8 : UInt32).toNat % 32 = 8 from rfl, show 2 ^ 32 = 16777216 * 2 ^ 8 from rfl,
      Nat.mul_mod_mul_right]
  rw [h1, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hy), Nat.shiftLeft_eq]

end Bzip2.Proofs.StreamInvariance.Header.Bits
