import BZ2_hbMakeCodeLengths.Arr

/-!
# `BZ2_hbMakeCodeLengths`: 32-bit arithmetic in the forms the nodes produce

The nodes compute on `BitVec.ofInt 32 z` values: comparisons (`icmp slt`, `sle`, `sgt`, `sge`,
`eq`), `add nsw`, `sub nsw`, `shl` (no flags), `ashr`, `sdiv`, `and`, `or` and `trunc`. Each lemma
here says what one of them gives on values in range, as another `BitVec.ofInt 32` (or `ofNat`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

theorem R32.of_lt {z : Int} (h0 : 0 ≤ z) (h : z < 2 ^ 31) : R32 z := ⟨by omega, h⟩

theorem slt_true {x y : Int} (hx : R32 x) (hy : R32 y) (h : x < y) :
    (BitVec.ofInt 32 x <ₛ BitVec.ofInt 32 y) = true := by
  rw [slt_ofInt hx hy]; simp [h]

theorem slt_false {x y : Int} (hx : R32 x) (hy : R32 y) (h : y ≤ x) :
    (BitVec.ofInt 32 x <ₛ BitVec.ofInt 32 y) = false := by
  rw [slt_ofInt hx hy]; simp; omega

theorem sle_true {x y : Int} (hx : R32 x) (hy : R32 y) (h : x ≤ y) :
    (BitVec.ofInt 32 x ≤ₛ BitVec.ofInt 32 y) = true := by
  rw [sle_ofInt hx hy]; simp [h]

theorem sle_false {x y : Int} (hx : R32 x) (hy : R32 y) (h : y < x) :
    (BitVec.ofInt 32 x ≤ₛ BitVec.ofInt 32 y) = false := by
  rw [sle_ofInt hx hy]; simp; omega

theorem add_one_nat (i : Nat) :
    BitVec.ofInt 32 (i : Int) + BitVec.ofInt 32 1 = BitVec.ofInt 32 ((i + 1 : Nat) : Int) := by
  rw [add_ofInt]; push_cast; rfl

theorem one_add_nat (i : Nat) :
    BitVec.ofInt 32 1 + BitVec.ofInt 32 (i : Int) = BitVec.ofInt 32 ((1 + i : Nat) : Int) := by
  rw [add_ofInt]; push_cast; rfl

theorem saddOverflow_one_nat {i : Nat} (h : i + 1 < 2 ^ 31) :
    (BitVec.ofInt 32 (i : Int)).saddOverflow (BitVec.ofInt 32 1) = false :=
  saddOverflow_ofInt (R32.of_nat (by omega)) ⟨by decide, by decide⟩
    (R32.of_bounds (by omega) (by omega))

theorem saddOverflow_one_nat' {i : Nat} (h : 1 + i < 2 ^ 31) :
    (BitVec.ofInt 32 1).saddOverflow (BitVec.ofInt 32 (i : Int)) = false :=
  saddOverflow_ofInt ⟨by decide, by decide⟩ (R32.of_nat (by omega))
    (R32.of_bounds (by omega) (by omega))

theorem add_neg_one_nat (i : Nat) (h : 1 ≤ i) :
    BitVec.ofInt 32 (i : Int) + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 ((i - 1 : Nat) : Int) := by
  rw [add_ofInt]; congr 1; omega

theorem saddOverflow_neg_one_nat {i : Nat} (h : 1 ≤ i) (h' : i < 2 ^ 31) :
    (BitVec.ofInt 32 (i : Int)).saddOverflow (BitVec.ofInt 32 (-1)) = false :=
  saddOverflow_ofInt (R32.of_nat h') ⟨by decide, by decide⟩
    (R32.of_bounds (by omega) (by omega))

theorem sub_one_nat (i : Nat) (h : 1 ≤ i) :
    BitVec.ofInt 32 (i : Int) - BitVec.ofInt 32 1 = BitVec.ofInt 32 ((i - 1 : Nat) : Int) := by
  rw [sub_ofInt]; congr 1; omega

theorem ssubOverflow_one_nat {i : Nat} (h : 1 ≤ i) (h' : i < 2 ^ 31) :
    (BitVec.ofInt 32 (i : Int)).ssubOverflow (BitVec.ofInt 32 1) = false :=
  ssubOverflow_ofInt (R32.of_nat h') ⟨by decide, by decide⟩
    (R32.of_bounds (by omega) (by omega))

theorem ptradd_val (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value ({ id := p.id, offset := p.offset + x } : Pointer) := rfl

/-- `ofInt 32 (n : Nat)` is `ofNat 32 n`. -/
theorem ofInt_nat (n : Nat) : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n :=
  BitVec.ofInt_natCast 32 n

/-! ### Shifts and division -/

/-- The shift amounts `1` and `8` are below the width: `shl`/`ashr` are not poison. -/
theorem ge32_one : (BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32)) = False :=
  eq_false (by decide)
theorem ge32_eight : (BitVec.ofInt 32 8 ≥ ((32 : Nat) : BitVec 32)) = False :=
  eq_false (by decide)

/-- `shl` by 8 (no flags): multiplication by 256, modulo `2 ^ 32`. -/
theorem shl_eight (x : Int) :
    BitVec.ofInt 32 x <<< BitVec.ofInt 32 8 = BitVec.ofInt 32 (x * 256) := by
  have h1 : (BitVec.ofInt 32 8).toNat = 8 := by decide
  have h2 : BitVec.twoPow 32 8 = BitVec.ofInt 32 256 := by decide
  rw [BitVec.shiftLeft_eq', h1, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, h2]

/-- `ashr` of a nonnegative `Int32` by `k`: division by `2 ^ k`. -/
theorem ashr_nat (x k : Nat) (hx : x < 2 ^ 31) (hk : k < 32) :
    (BitVec.ofInt 32 (x : Int)).sshiftRight' (BitVec.ofInt 32 (k : Int)) =
      BitVec.ofInt 32 ((x / 2 ^ k : Nat) : Int) := by
  have hk' : (BitVec.ofInt 32 (k : Int)).toNat = k := by
    rw [ofInt_nat, BitVec.toNat_ofNat]; omega
  have hmsb : (BitVec.ofInt 32 (x : Int)).msb = false := by
    rw [ofInt_nat, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    simp; omega
  rw [BitVec.sshiftRight', hk', BitVec.sshiftRight_eq_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, ofInt_nat, ofInt_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

theorem ashr_one (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofInt 32 (x : Int)).sshiftRight' (BitVec.ofInt 32 1) =
      BitVec.ofInt 32 ((x / 2 : Nat) : Int) :=
  ashr_nat x 1 hx (by omega)

theorem ashr_eight (x : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofInt 32 (x : Int)).sshiftRight' (BitVec.ofInt 32 8) =
      BitVec.ofInt 32 ((x / 256 : Nat) : Int) :=
  ashr_nat x 8 hx (by omega)

/-- `sdiv` of nonnegative `Int32`s: `Nat` division. -/
theorem sdiv_nat (x y : Nat) (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.ofInt 32 (x : Int)).sdiv (BitVec.ofInt 32 (y : Int)) =
      BitVec.ofInt 32 ((x / y : Nat) : Int) := by
  have hmx : (BitVec.ofInt 32 (x : Int)).msb = false := by
    rw [ofInt_nat, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    simp; omega
  have hmy : (BitVec.ofInt 32 (y : Int)).msb = false := by
    rw [ofInt_nat, BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    simp; omega
  rw [BitVec.sdiv_eq, hmx, hmy]
  apply BitVec.eq_of_toNat_eq
  simp only
  rw [BitVec.udiv_eq, BitVec.toNat_udiv, ofInt_nat, ofInt_nat, ofInt_nat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)

/-- `x >> 8` is not `INT_MIN` for a nonnegative `x`: `sdiv` by 2 is not poison. -/
theorem sdiv_two_ok (x : Nat) (_hx : x < 2 ^ 31) :
    (BitVec.ofInt 32 2 = 0 ∨
      (¬32 = 1 ∧ BitVec.ofInt 32 ((x / 256 : Nat) : Int) = BitVec.intMin 32) ∧
      BitVec.ofInt 32 2 = -1) = False := by
  apply eq_false
  rintro (h | ⟨_, _, h⟩); revert h; decide

theorem two_ne_zero32 : (BitVec.ofInt 32 2 = 0#32) = False := eq_false (by decide)

/-! ### Masks -/

theorem and_ofNat (x y : Nat) :
    BitVec.ofNat 32 x &&& BitVec.ofNat 32 y = BitVec.ofNat 32 (x &&& y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [← Nat.and_mod_two_pow]

theorem or_ofNat (x y : Nat) :
    BitVec.ofNat 32 x ||| BitVec.ofNat 32 y = BitVec.ofNat 32 (x ||| y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [← Nat.or_mod_two_pow]

theorem add_ofNat (x y : Nat) : BitVec.ofNat 32 x + BitVec.ofNat 32 y = BitVec.ofNat 32 (x + y) :=
  (BitVec.ofNat_add x y).symm

theorem neg256 : BitVec.ofInt 32 (-256) = BitVec.ofNat 32 0xffffff00 := by decide
theorem c255 : BitVec.ofInt 32 255 = BitVec.ofNat 32 0xff := by decide

/-- `trunc` to `i8` of a counter. -/
theorem trunc_nat (j : Nat) : BitVec.truncate 8 (BitVec.ofInt 32 (j : Int)) = BitVec.ofNat 8 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, ofInt_nat, BitVec.toNat_ofNat]
  omega

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
