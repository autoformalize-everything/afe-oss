import fn.BZ2_decompress.OutputMem
import fn.unRLE_obuf_to_output_SMALL.Layout

/-!
# The packed `ll4` nibbles, on partly defined bytes

`SET_LL4` (`bzlib_private.h:458-462`) reads an `ll4` byte and writes it back with one nibble
replaced, and `GET_LL4` (`bzlib_private.h:464-465`) reads one nibble. The byte may be partly or
wholly undefined: `ll4` is `malloc`ed, and for an odd `nblock` nothing ever writes the high
nibble of the last byte. These lemmas are about the bits each step defines.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Bridge
open Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL (Nibble)

/-- The bits of a byte made by `Byte.of`. -/
theorem byte_of_bits (v d : BitVec 8) : (Byte.of v d).bits = some (v &&& d, d) := by
  unfold Byte.of
  split
  · next h =>
    subst h
    have : v &&& (255 : BitVec 8) = v := by
      rw [show (255 : BitVec 8) = BitVec.allOnes 8 by decide, BitVec.and_allOnes]
    rw [this]; rfl
  · split
    · next h => subst h; simp [Byte.bits]
    · rfl

/-- `load i8` of an integer byte reads its bits, defined or not. -/
theorem run_load_byte {m : Mem} {b o rb rn : Nat} {y : Byte} {v d : BitVec 8}
    (h : At m b o [y]) (r : Reg m b rb rn) (hlo : rb ≤ o) (hhi : o + 1 ≤ rb + rn)
    (hy : y.bits = some (v, d)) :
    ∃ t, (load 8 (.mem b (o : Int)) 1).run m = .ok (⟨v, d, t⟩, m) := by
  obtain ⟨obj, hb, hl, _, _⟩ := r
  obtain ⟨obj', hb', hs, hr⟩ := h.bytes
  rw [hb, Option.some.injEq] at hb'
  subst obj'
  simp only [List.length_singleton] at hs hr
  refine ⟨addressTag [y], run_load_bits (run_access hb hl (Int.natCast_nonneg _)
    (by exact_mod_cast hs) (by omega)) ?_⟩
  rw [Int.toNat_natCast, hr]
  simp [Bits.decode, decodeNat2, hy]

/-- `store i8` of a byte-wide integer without a tag. -/
theorem bytes8 (a : Bits 8) (h : a.tag = .none) : a.bytes = [Byte.of a.val a.mask] := by
  have e : ∀ x : BitVec 8, x.extractLsb' 0 8 = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_extractLsb', hi]
  simp [Bits.bytes, h, e, List.range_succ]

/-- The byte `SET_LL4` writes for an even index: `(y & 0xf0) | c`. -/
def setEven (a : Bits 8) (c : BitVec 32) : Bits 8 :=
  (Bits.or (Bits.and (a.setWidth 32) (Bits.ofBitVec (240 : BitVec 32)))
    (Bits.ofBitVec c)).setWidth 8

/-- The byte `SET_LL4` writes for an odd index: `(y & 0x0f) | (c << 4)`. -/
def setOdd (a : Bits 8) (c : BitVec 32) : Bits 8 :=
  (Bits.or (Bits.and (a.setWidth 32) (Bits.ofBitVec (15 : BitVec 32)))
    (Bits.ofBitVec (c <<< 4))).setWidth 8

theorem setEven_tag (a c) : (setEven a c).tag = .none := rfl

theorem setOdd_tag (a c) : (setOdd a c).tag = .none := rfl

/-- The bits of a nibble value: the high four of a number below 16 are zero. -/
theorem small_bits (c : BitVec 32) (hc : c.toNat < 16) (i : Nat) (hi : 4 ≤ i) :
    c.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (show 2 > 0 by omega) hi))

/-- A nibble is defined and holds `x`, bit by bit. -/
theorem nibble_iff (v d x : BitVec 8) (s : Nat) (hs : s = 0 ∨ s = 4) :
    ((d >>> s) &&& 15 = 15 ∧ (v >>> s) &&& 15 = x) ↔
      (∀ j < 4, d.getLsbD (s + j) = true ∧ v.getLsbD (s + j) = x.getLsbD j) ∧
        (∀ j, 4 ≤ j → x.getLsbD j = false) := by
  have f : ∀ j, (15 : BitVec 8).getLsbD j = decide (j < 4) := by
    intro j
    rw [show (15 : BitVec 8) = BitVec.ofNat 8 (2 ^ 4 - 1) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    by_cases h : j < 4
    · simp [h, show j < 8 by omega]
    · simp [h]
  constructor
  · rintro ⟨hd, hv⟩
    constructor
    · intro j hj
      have a := congrArg (fun z => z.getLsbD j) hd
      have b := congrArg (fun z => z.getLsbD j) hv
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, f, hj, decide_true,
        Bool.and_true] at a b
      exact ⟨a, b⟩
    · intro j hj
      rw [← hv]
      simp only [BitVec.getLsbD_and, f, show ¬ j < 4 by omega, decide_false, Bool.and_false]
  · rintro ⟨h, hx⟩
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, f]
      by_cases hj : j < 4
      · simp [hj, (h j hj).1]
      · simp [hj]
    · apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, f]
      by_cases hj : j < 4
      · simp [hj, (h j hj).2]
      · simp [hj, hx j (by omega)]

/-- The bits of the two `SET_LL4` bytes. -/
theorem setEven_bit (a : Bits 8) (c : BitVec 32) (hc : c.toNat < 16) (j : Nat) (hj : j < 8) :
    (setEven a c).mask.getLsbD j = (if j < 4 then true else a.mask.getLsbD j) ∧
      (setEven a c).val.getLsbD j =
        (if j < 4 then c.getLsbD j else a.val.getLsbD j && a.mask.getLsbD j) := by
  have h32 : j < 32 := by omega
  have f240 : (240 : BitVec 32).getLsbD j = decide (4 ≤ j) := by
    revert j; decide
  simp only [setEven, Bits.or, Bits.and, Bits.setWidth, Bits.ofBitVec]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, f240, hj, h32, decide_true,
    Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_and, Bool.or_false]
  by_cases h : j < 4
  · have e : ¬ 4 ≤ j := by omega
    simp only [h, e, if_true, decide_false, Bool.not_false, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.or_false, Bool.false_or]
    constructor
    · cases c.getLsbD j <;> cases a.mask.getLsbD j <;> rfl
    · cases c.getLsbD j <;> cases a.mask.getLsbD j <;> rfl
  · have e : 4 ≤ j := by omega
    have z : c.getLsbD j = false := small_bits c hc j e
    simp only [h, e, z, if_false, decide_true, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.or_false, Bool.false_or]
    constructor
    · cases a.val.getLsbD j <;> cases a.mask.getLsbD j <;> rfl
    · cases a.val.getLsbD j <;> cases a.mask.getLsbD j <;> rfl

theorem setOdd_bit (a : Bits 8) (c : BitVec 32) (hc : c.toNat < 16) (j : Nat) (hj : j < 8) :
    (setOdd a c).mask.getLsbD j = (if j < 4 then a.mask.getLsbD j else true) ∧
      (setOdd a c).val.getLsbD j =
        (if j < 4 then a.val.getLsbD j && a.mask.getLsbD j else c.getLsbD (j - 4)) := by
  have h32 : j < 32 := by omega
  have f15 : (15 : BitVec 32).getLsbD j = decide (j < 4) := by
    revert j; decide
  simp only [setOdd, Bits.or, Bits.and, Bits.setWidth, Bits.ofBitVec]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, f15, hj, h32, decide_true,
    Bool.true_and, Bool.and_true, Bool.not_true, Bool.false_and, Bool.or_false]
  by_cases h : j < 4
  · simp only [h, if_true, decide_true, Bool.not_true, Bool.and_false, Bool.and_true,
      Bool.false_and, Bool.or_false, Bool.false_or]
    constructor
    · cases a.val.getLsbD j <;> cases a.mask.getLsbD j <;> rfl
    · cases a.val.getLsbD j <;> cases a.mask.getLsbD j <;> rfl
  · simp only [h, if_false, decide_false, Bool.not_false, Bool.and_false, Bool.and_true,
      Bool.or_false, Bool.false_or, Bool.true_and]
    constructor
    · cases c.getLsbD (j - 4) <;> cases a.mask.getLsbD j <;> rfl
    · cases c.getLsbD (j - 4) <;> cases a.mask.getLsbD j <;> rfl

/-- The nibble value as the byte `Nibble` compares with. -/
theorem nibble_value (c : BitVec 32) (hc : c.toNat < 16) (j : Nat) (hj : j < 4) :
    (BitVec.ofNat 8 c.toNat).getLsbD j = c.getLsbD j := by
  rw [BitVec.getLsbD_ofNat]
  simp [show j < 8 by omega, BitVec.getLsbD]

theorem nibble_high (c : BitVec 32) (hc : c.toNat < 16) (j : Nat) (hj : 4 ≤ j) :
    (BitVec.ofNat 8 c.toNat).getLsbD j = false := by
  rw [BitVec.getLsbD_ofNat,
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (show 2 > 0 by omega) hj)),
    Bool.and_false]

/-- `SET_LL4` at an even index sets that nibble and keeps the odd one. -/
theorem nibble_setEven {y : Byte} {a : Bits 8} (c : BitVec 32) (hc : c.toNat < 16)
    (hy : y.bits = some (a.val, a.mask)) {i : Nat} (hi : i % 2 = 0) :
    Nibble i (Byte.of (setEven a c).val (setEven a c).mask) (BitVec.ofNat 8 c.toNat) ∧
      ∀ i' x, i' % 2 = 1 → Nibble i' y x →
        Nibble i' (Byte.of (setEven a c).val (setEven a c).mask) x := by
  constructor
  · refine ⟨_, _, byte_of_bits _ _, ?_⟩
    rw [hi, Nat.mul_zero, nibble_iff _ _ _ 0 (Or.inl rfl)]
    refine ⟨fun j hj => ?_, fun j hj => nibble_high c hc j hj⟩
    obtain ⟨em, ev⟩ := setEven_bit a c hc j (by omega)
    rw [Nat.zero_add, BitVec.getLsbD_and, em, ev, nibble_value c hc j hj]
    simp [hj]
  · rintro i' x hi' ⟨v, d, hv, h⟩
    rw [hy, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨_, _, byte_of_bits _ _, ?_⟩
    rw [hi', Nat.mul_one, nibble_iff _ _ _ 4 (Or.inr rfl)] at h ⊢
    refine ⟨fun j hj => ?_, h.2⟩
    obtain ⟨em, ev⟩ := setEven_bit a c hc (4 + j) (by omega)
    obtain ⟨hm, hx⟩ := h.1 j hj
    rw [BitVec.getLsbD_and, em, ev, if_neg (by omega), if_neg (by omega), hm, ← hx]
    simp

/-- `SET_LL4` at an odd index sets that nibble and keeps the even one. -/
theorem nibble_setOdd {y : Byte} {a : Bits 8} (c : BitVec 32) (hc : c.toNat < 16)
    (hy : y.bits = some (a.val, a.mask)) {i : Nat} (hi : i % 2 = 1) :
    Nibble i (Byte.of (setOdd a c).val (setOdd a c).mask) (BitVec.ofNat 8 c.toNat) ∧
      ∀ i' x, i' % 2 = 0 → Nibble i' y x →
        Nibble i' (Byte.of (setOdd a c).val (setOdd a c).mask) x := by
  constructor
  · refine ⟨_, _, byte_of_bits _ _, ?_⟩
    rw [hi, Nat.mul_one, nibble_iff _ _ _ 4 (Or.inr rfl)]
    refine ⟨fun j hj => ?_, fun j hj => nibble_high c hc j hj⟩
    obtain ⟨em, ev⟩ := setOdd_bit a c hc (4 + j) (by omega)
    rw [BitVec.getLsbD_and, em, ev, if_neg (by omega), if_neg (by omega), nibble_value c hc j hj]
    simp
  · rintro i' x hi' ⟨v, d, hv, h⟩
    rw [hy, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨_, _, byte_of_bits _ _, ?_⟩
    rw [hi', Nat.mul_zero, nibble_iff _ _ _ 0 (Or.inl rfl)] at h ⊢
    refine ⟨fun j hj => ?_, h.2⟩
    obtain ⟨em, ev⟩ := setOdd_bit a c hc j (by omega)
    obtain ⟨hm, hx⟩ := h.1 j hj
    rw [Nat.zero_add] at hm hx ⊢
    rw [BitVec.getLsbD_and, em, ev, if_pos hj, if_pos hj, hm, ← hx]
    simp

/-- `GET_LL4`: shifting the widened byte by `4 * (i % 2)` and keeping four bits reads the
nibble, whatever the other bits are. -/
theorem run_get_nibble {y : Byte} {a : Bits 8} {x : BitVec 8} {i : Nat}
    (h : Nibble i y x) (hy : y.bits = some (a.val, a.mask)) (m : Mem) :
    ∃ r : Bits 32, (lshr (a.setWidth 32)
        (Bits.ofBitVec (BitVec.ofNat 32 (4 * (i % 2))))).run m = .ok (r, m) ∧
      Bits.and r (Bits.ofBitVec (15 : BitVec 32)) =
        Bits.ofBitVec (BitVec.ofNat 32 x.toNat) := by
  obtain ⟨v, d, hv, hn⟩ := h
  rw [hy, Option.some.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  generalize hs : 4 * (i % 2) = s at hn ⊢
  have hs' : s = 0 ∨ s = 4 := by omega
  rw [nibble_iff _ _ _ s hs'] at hn
  have hsn : (BitVec.ofNat 32 s).toNat = s := by
    rw [BitVec.toNat_ofNat]; omega
  have f15 : ∀ j < 32, (15 : BitVec 32).getLsbD j = decide (j < 4) := by decide
  have xv : ∀ j < 32, (BitVec.ofNat 32 x.toNat).getLsbD j = x.getLsbD j := by
    intro j hj
    rw [BitVec.getLsbD_ofNat]
    simp [hj, BitVec.getLsbD]
  -- what a shifted byte holds in its low nibble
  have key : ∀ r : Bits 32, (∀ j < 4, r.mask.getLsbD j = true ∧ r.val.getLsbD j = x.getLsbD j) →
      Bits.and r (Bits.ofBitVec (15 : BitVec 32)) = Bits.ofBitVec (BitVec.ofNat 32 x.toNat) := by
    intro r hr
    have hm : (Bits.and r (Bits.ofBitVec (15 : BitVec 32))).mask = BitVec.allOnes 32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [Bits.and, Bits.ofBitVec, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_allOnes, f15 j hj, hj, decide_true, Bool.and_true,
        Bool.true_and]
      by_cases h4 : j < 4
      · simp [h4, (hr j h4).1]
      · simp [h4]
    have hv : (Bits.and r (Bits.ofBitVec (15 : BitVec 32))).val = BitVec.ofNat 32 x.toNat := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have : (Bits.and r (Bits.ofBitVec (15 : BitVec 32))).val.getLsbD j =
          (r.val.getLsbD j && (15 : BitVec 32).getLsbD j &&
            (Bits.and r (Bits.ofBitVec (15 : BitVec 32))).mask.getLsbD j) := by
        simp only [Bits.and, Bits.ofBitVec, BitVec.getLsbD_and]
      rw [this, hm, xv j hj, f15 j hj, BitVec.getLsbD_allOnes]
      by_cases h4 : j < 4
      · rw [(hr j h4).2]; simp [h4, hj]
      · simp [h4, hn.2 j (by omega)]
    show (⟨_, _, _⟩ : Bits 32) = ⟨_, _, _⟩
    exact congr (congr (congrArg Bits.mk hv) hm) rfl
  -- the widened byte
  have wm : ∀ j < 4, (a.setWidth 32).mask.getLsbD (s + j) = true ∧
      (a.setWidth 32).val.getLsbD (s + j) = x.getLsbD j := by
    intro j hj
    obtain ⟨hm, hx⟩ := hn.1 j hj
    have h32 : s + j < 32 := by omega
    have h8 : s + j < 8 := by omega
    constructor
    · simp only [Bits.setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, h32, decide_true,
        Bool.true_and, hm, Bool.true_or]
    · simp only [Bits.setWidth, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, h32,
        decide_true, Bool.true_and, hm, hx, Bool.true_or, Bool.and_true]
  unfold lshr
  simp only [run_bind]
  have d : (Bits.ofBitVec (BitVec.ofNat 32 s)).defd "a shift amount" =
      (pure (BitVec.ofNat 32 s) : M (BitVec 32)) := by
    simp [Bits.defd, Bits.ofBitVec]
  rw [d]
  simp only [run_pure, ok_bind, hsn, show ¬ 32 ≤ s by omega, if_false]
  by_cases hf : (a.setWidth 32).mask = BitVec.allOnes 32
  · rw [if_pos hf]
    refine ⟨_, rfl, key _ fun j hj => ⟨?_, ?_⟩⟩
    · simp only [Bits.ofBitVec, BitVec.getLsbD_allOnes]
      exact decide_eq_true (by omega)
    · simp only [Bits.ofBitVec, BitVec.getLsbD_ushiftRight]
      exact (wm j hj).2
  · rw [if_neg hf]
    refine ⟨_, rfl, key _ fun j hj => ⟨?_, ?_⟩⟩
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, (wm j hj).1, Bool.true_or]
    · simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        (wm j hj).1, (wm j hj).2, Bool.true_or, Bool.and_true]

end Bzip2.Bridge.Fn.BZ2_decompress
