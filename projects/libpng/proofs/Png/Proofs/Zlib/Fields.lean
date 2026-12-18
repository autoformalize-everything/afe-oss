import Png.Spec.Zlib
import Png.Decoder.Zlib

/-!
# Proofs: the fields of the stored-blocks references, as numbers

The stored-blocks reference reads each field of a zlib stream (the two header bytes, a block header
byte, `LEN` and `NLEN`, the four bytes of a dictionary identifier or of the Adler-32 check value)
from the bytes that arrive one at a time. The decoder's (`Png.Decoder.Zlib.Stored`) shifts them into
one `UInt32` and tests it with shifts and masks; the spec's (`Png.Spec.Zlib.Stored`) keeps them in a
list and tests them with `Nat` arithmetic: `be` for a number, `headerOk` for the header and
`flg.toNat / 32 % 2` for its `FDICT` bit. The header's rules are `png-3.md §10.1`'s (method 8, a
window of at most 32768 bytes, no preset dictionary) and RFC 1950's check bits (section 2.2:
`FCHECK` makes `CMF * 256 + FLG` a multiple of 31), in the layout of that section: `CM` the low
nibble of `CMF`, `CINFO` the high one, `FDICT` bit 5 of `FLG`. The rest is DEFLATE's (RFC 1951):
`% 2` and `/ 2 % 4` for the `BFINAL` and `BTYPE` bits of a block header, the first bit and the next
two (section 3.2.3), packed from the byte's least-significant bit (section 3.1.1); and
`l0 + 256 * l1` for a stored block's `LEN`, `NLEN` being its one's complement (section 3.2.4),
both least-significant byte first (section 3.1). The module follows no C source: both readings are
Lean definitions. Its lemmas say that the two readings of a field agree, one lemma per test the
decoder makes, in the form the decoder's source has, so that a proof about the decoder can use them
as they stand:

* `toNat_push`: shifting a byte into the word is `n * 256 + byte` while the word has room;
* `head_ok`, `head_dict`: the header's checks (`headerOk`) and its `FDICT` bit;
* `type_last`, `type_kind`: a block header's `BFINAL` bit and `BTYPE`;
* `lens_len`, `lens_nlen`, `lens_ok`: `LEN` and `NLEN` from the four bytes in the order they arrive
  (each little-endian), and the check that `NLEN` is the complement of `LEN`, which the decoder
  makes with `^^^ == 0xFFFF` and the spec with a sum.
-/

namespace Png.Proofs.Zlib.Fields

open Png.Spec.Zlib.Stored (be headerOk)

/-- `be` of a list with one more byte at its end. -/
theorem be_append_single (l : List UInt8) (x : UInt8) : be (l ++ [x]) = be l * 256 + x.toNat := by
  simp [be, List.foldl_append]

/-- The big-endian fold over `l` from `n < 256 ^ k` is below `256 ^ (k + l.length)`. -/
theorem foldl_lt (l : List UInt8) (n k : Nat) (h : n < 256 ^ k) :
    l.foldl (fun n x => n * 256 + x.toNat) n < 256 ^ (k + l.length) := by
  induction l generalizing n k with
  | nil => simpa using h
  | cons x l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hx := x.toNat_lt
    have := ih (n * 256 + x.toNat) (k + 1) (by rw [Nat.pow_succ]; omega)
    rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- A big-endian number of `n` bytes is below `256 ^ n`. -/
theorem be_lt (l : List UInt8) : be l < 256 ^ l.length := by
  have := foldl_lt l 0 0 (by simp)
  simpa [be] using this

/-- Shifting a byte into the word is `n * 256 + byte` while the word has room for it. -/
theorem toNat_push (h : UInt32) (x : UInt8) (hh : h.toNat < 2 ^ 24) :
    ((h <<< 8) ||| x.toUInt32).toNat = h.toNat * 256 + x.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft]
  have h8 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h8, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hx : x.toUInt32.toNat = x.toNat := by simp
  rw [hx]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := x.toNat) (by simpa using x.toNat_lt) h.toNat
  rw [Nat.shiftLeft_eq] at this
  omega


/-- A right shift of a `UInt32` by less than 32 is a division by a power of two. -/
theorem toNat_shiftRight (v : UInt32) (k : UInt32) (hk : k.toNat < 32) :
    (v >>> k).toNat = v.toNat / 2 ^ k.toNat := by
  rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

/-- Masking with 15 is the remainder modulo 16. -/
theorem and_15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
/-- Masking with 3 is the remainder modulo 4. -/
theorem and_3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
/-- Masking with 255 is the remainder modulo 256. -/
theorem and_255 (x : Nat) : x &&& 255 = x % 256 := Nat.and_two_pow_sub_one_eq_mod x 8

/-- The decoder's check of the two header bytes is the spec's `headerOk`. -/
theorem head_ok (v : UInt32) (cmf flg : UInt8) (hv : v.toNat = cmf.toNat * 256 + flg.toNat) :
    (v >>> 8 &&& 15 == 8 && decide (v >>> 8 >>> 4 ≤ 7) && v % 31 == 0) = true ↔
      headerOk cmf flg := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, headerOk]
  rw [← UInt32.toNat_inj, ← UInt32.toNat_inj, UInt32.le_iff_toNat_le]
  have h8 : (8 : UInt32).toNat = 8 := by decide
  have h4 : (4 : UInt32).toNat = 4 := by decide
  have h7 : (7 : UInt32).toNat = 7 := by decide
  have h0 : (0 : UInt32).toNat = 0 := by decide
  have h15 : (15 : UInt32).toNat = 15 := by decide
  have h31 : (31 : UInt32).toNat = 31 := by decide
  have e1 : (v >>> 8).toNat = cmf.toNat := by
    rw [toNat_shiftRight v 8 (by decide), h8]
    have := flg.toNat_lt
    omega
  have e2 : (v >>> 8 >>> 4).toNat = cmf.toNat / 16 := by
    have := toNat_shiftRight (v >>> 8) 4 (by decide)
    rw [h4, e1] at this
    omega
  rw [UInt32.toNat_and, UInt32.toNat_mod, e1, e2, h8, h7, h0, h15, h31, and_15, hv]
  omega


/-- A mask `2 ^ n` selects a zero bit exactly when that bit is not set. -/
theorem and_two_pow_eq_zero_iff (x n : Nat) : x &&& 2 ^ n = 0 ↔ x.testBit n = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.testBit n) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : n = i
    · subst hi
      simp [h]
    · simp [hi]

/-- The decoder's test that `FDICT` is clear is the spec's (bit 5 of the flag byte). -/
theorem head_dict (v : UInt32) (cmf flg : UInt8) (hv : v.toNat = cmf.toNat * 256 + flg.toNat) :
    (v &&& 32 == 0) = true ↔ ¬ flg.toNat / 32 % 2 = 1 := by
  simp only [beq_iff_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_and]
  have h32 : (32 : UInt32).toNat = 2 ^ 5 := by decide
  have h0 : (0 : UInt32).toNat = 0 := by decide
  rw [h32, h0, and_two_pow_eq_zero_iff, Nat.testBit_eq_decide_div_mod_eq, hv]
  have := flg.toNat_lt
  simp only [decide_eq_false_iff_not]
  omega

/-- The decoder's `BFINAL` is the spec's: the low bit of the block header byte. -/
theorem type_last (v : UInt32) (b : UInt8) (hv : v.toNat = b.toNat) :
    (v &&& 1 == 1) = decide (b.toNat % 2 = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_and]
  have h1 : (1 : UInt32).toNat = 1 := by decide
  rw [h1, Nat.and_one_is_mod, hv]

/-- The decoder's test that `BTYPE` is 0 (a stored block) is the spec's. -/
theorem type_kind (v : UInt32) (b : UInt8) (hv : v.toNat = b.toNat) :
    ((v >>> 1) &&& 3 == 0) = true ↔ b.toNat / 2 % 4 = 0 := by
  simp only [beq_iff_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_and, toNat_shiftRight v 1 (by decide)]
  have h1 : (1 : UInt32).toNat = 1 := by decide
  have h3 : (3 : UInt32).toNat = 3 := by decide
  have h0 : (0 : UInt32).toNat = 0 := by decide
  rw [h1, h3, h0, and_3, hv]


/-- Masking with `0xFF00` keeps the second byte, in its place. -/
theorem and_ff00 (x : Nat) : x &&& 0xFF00 = x / 256 % 256 * 256 := by
  have h1 : (x &&& 0xFF00) % 256 = 0 := by
    have := Nat.and_mod_two_pow (a := x) (b := 0xFF00) (n := 8)
    simp only [Nat.reducePow] at this
    rw [this]
    simp
  have h2 : (x &&& 0xFF00) / 256 = x / 256 % 256 := by
    have := Nat.and_div_two_pow (a := x) (b := 0xFF00) (n := 8)
    simp only [Nat.reducePow] at this
    rw [this, and_255]
  omega

/-- The decoder's `LEN`, from the four bytes it holds, is the spec's. -/
theorem lens_len (v : UInt32) (l0 l1 n0 n1 : UInt8)
    (hv : v.toNat = ((l0.toNat * 256 + l1.toNat) * 256 + n0.toNat) * 256 + n1.toNat) :
    ((v >>> 24) ||| ((v >>> 8) &&& (0xFF00 : UInt32))).toNat = l0.toNat + 256 * l1.toNat := by
  have h8 : (8 : UInt32).toNat = 8 := by decide
  have h24 : (24 : UInt32).toNat = 24 := by decide
  have hff : (0xFF00 : UInt32).toNat = 0xFF00 := by decide
  have a1 : (v >>> 24).toNat = l0.toNat := by
    rw [toNat_shiftRight v 24 (by decide), h24]
    have := l1.toNat_lt
    have := n0.toNat_lt
    have := n1.toNat_lt
    omega
  have a2 : ((v >>> 8) &&& (0xFF00 : UInt32)).toNat = l1.toNat * 256 := by
    rw [UInt32.toNat_and, toNat_shiftRight v 8 (by decide), h8, hff, and_ff00, hv]
    have := l1.toNat_lt
    have := n0.toNat_lt
    have := n1.toNat_lt
    omega
  rw [UInt32.toNat_or, a1, a2, Nat.or_comm]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := l0.toNat) (by simpa using l0.toNat_lt)
    l1.toNat
  rw [Nat.shiftLeft_eq] at this
  simp only [Nat.reducePow] at this
  omega

/-- The decoder's `NLEN`, from the four bytes it holds, is the spec's. -/
theorem lens_nlen (v : UInt32) (l0 l1 n0 n1 : UInt8)
    (hv : v.toNat = ((l0.toNat * 256 + l1.toNat) * 256 + n0.toNat) * 256 + n1.toNat) :
    (((v >>> 8) &&& (0xFF : UInt32)) ||| ((v &&& (0xFF : UInt32)) <<< 8)).toNat =
      n0.toNat + 256 * n1.toNat := by
  have h8 : (8 : UInt32).toNat = 8 := by decide
  have hff : (0xFF : UInt32).toNat = 255 := by decide
  have b1 : ((v >>> 8) &&& (0xFF : UInt32)).toNat = n0.toNat := by
    rw [UInt32.toNat_and, toNat_shiftRight v 8 (by decide), h8, hff, and_255, hv]
    have := l1.toNat_lt
    have := n0.toNat_lt
    have := n1.toNat_lt
    omega
  have b2 : ((v &&& (0xFF : UInt32)) <<< 8).toNat = n1.toNat * 256 := by
    rw [UInt32.toNat_shiftLeft, UInt32.toNat_and, hff, and_255, hv, h8]
    have := l1.toNat_lt
    have := n0.toNat_lt
    have := n1.toNat_lt
    have e : (((l0.toNat * 256 + l1.toNat) * 256 + n0.toNat) * 256 + n1.toNat) % 256 =
        n1.toNat := by
      omega
    rw [e, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [Nat.reduceMod, Nat.reducePow]
    omega
  rw [UInt32.toNat_or, b1, b2, Nat.or_comm]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := n0.toNat) (by simpa using n0.toNat_lt)
    n1.toNat
  rw [Nat.shiftLeft_eq] at this
  simp only [Nat.reducePow] at this
  omega


/-- Two 16-bit numbers are complements (`^^^` is `0xFFFF`) exactly when their sum is `0xFFFF`. -/
theorem xor_eq_iff (a b : Nat) (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    a ^^^ b = 2 ^ 16 - 1 ↔ a + b = 2 ^ 16 - 1 := by
  have key : a ^^^ b = 2 ^ 16 - 1 ↔ b = 2 ^ 16 - (a + 1) := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      have h1 := congrArg (fun y => y.testBit i) h
      simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at h1
      rw [Nat.testBit_two_pow_sub_succ ha i]
      by_cases hi : i < 16
      · simp only [hi, decide_true, Bool.true_and]
        simp only [hi, decide_true] at h1
        cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
      · have h2 : b.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi, h2]
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, h, Nat.testBit_two_pow_sub_succ ha i]
      by_cases hi : i < 16
      · cases a.testBit i <;> simp [hi]
      · have h2 : a.testBit i = false := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi, h2]
  rw [key]
  omega

/-- The decoder's check that `NLEN` complements `LEN` is the spec's sum. -/
theorem lens_ok (len nlen : UInt32) (hl : len.toNat < 65536) (hn : nlen.toNat < 65536) :
    (len ^^^ nlen == 0xFFFF) = true ↔ len.toNat + nlen.toNat = 0xFFFF := by
  simp only [beq_iff_eq]
  rw [← UInt32.toNat_inj, UInt32.toNat_xor]
  have h : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [h]
  exact xor_eq_iff _ _ (by simpa using hl) (by simpa using hn)

end Png.Proofs.Zlib.Fields
