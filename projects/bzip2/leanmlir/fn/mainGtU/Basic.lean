import mainGtU.Mem

/-!
# `mainGtU`: tools for the proof

* `gtu_denote`: the track's `sllvm_denote` (`Bzip2LeanMLIR/CFG.lean`), which also unfolds
  `select` and `xor`. Upstream, `InstCombine.LLVM.Op.select` and `.xor` are compositions, like
  `icmp`, and the denotation's `match` does not reduce until they are unfolded (the same as
  `bsW`'s `bsw_denote` and `BZ2_hbAssignCodes`'s `hb_denote`; a candidate for the shared library).
* `args`: the six arguments `(i1, i2, block, quadrant, nblock, budget)` of `mainGtU`
  (`blocksort.c:347-352`) as the values of the parameters of `fn`.
* What the memory holds: `Blk s p B` (the bytes from `p` are `B`, the C's `UChar* block`),
  `Quad s p Q` (the 16-bit words from `p` are `Q`, the C's `UInt16* quadrant`), `Bud s p b` (the
  `Int32` at `p` is `b`, the C's `*budget`).
* Loads of a byte of the block and of a quadrant value, in the forms the nodes produce
  (`getelementptr` of `zext` indices, `ir.ll`), and the 32-bit arithmetic the nodes do.
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Unfold a node's denotation into `EffectM` code (`sllvm_denote`, plus `select` and `xor`). -/
macro "gtu_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-- The slots of `fn`. -/
abbrev St := State fn.tys

/-- A 32-bit slot value: the natural number `x`, modulo `2^32`. -/
abbrev v32 (x : Nat) : LLVM.IntW 32 := PoisonOr.value (BitVec.ofNat 32 x)

/-- The byte `mainGtU` returns for the C `Bool` `c` (`True` is 1, `False` 0). -/
def rv (c : Bool) : BitVec 8 := if c then 1#8 else 0#8

/-- The arguments `(i1, i2, block, quadrant, nblock, budget)` of `mainGtU`: the `UInt32`s `a`,
`b` and `n`, and the pointers `pB`, `pQ` and `pU`. -/
def args (a b : Nat) (pB pQ : Pointer) (n : Nat) (pU : Pointer) :
    HVector TyDenote.toType fn.argTys :=
  (show LLVM.IntW 32 from v32 a) ::ₕ (show LLVM.IntW 32 from v32 b) ::ₕ
  (show SLLVM.Ptr from .value pB) ::ₕ (show SLLVM.Ptr from .value pQ) ::ₕ
  (show LLVM.IntW 32 from v32 n) ::ₕ (show SLLVM.Ptr from .value pU) ::ₕ .nil

/-! ### What the memory holds -/

/-- The bytes from `p` hold `B`: byte `i < B.size` is `B.get! i`, in a live block. -/
def Blk (s : GlobalState) (p : Pointer) (B : ByteArray) : Prop :=
  ∀ i, i < B.size → Bits s p.id (8 * (p.offset.toNat + i)) 8 (B.get! i).toBitVec

/-- The 16-bit words from `p` hold `Q`: word `i < Q.size` (bytes `2 i`, `2 i + 1`, little-endian)
is `Q[i]!` modulo `2^16`, in a live block. -/
def Quad (s : GlobalState) (p : Pointer) (Q : Array Nat) : Prop :=
  ∀ i, i < Q.size → Bits s p.id (8 * (p.offset.toNat + 2 * i)) 16 (BitVec.ofNat 16 Q[i]!)

/-- The `Int32` at `p` is `b`. -/
def Bud (s : GlobalState) (p : Pointer) (b : Int) : Prop :=
  Bits s p.id (8 * p.offset.toNat) 32 (BitVec.ofInt 32 b)

/-! ### Pointers and loads -/

theorem ptradd_val (p : Pointer) (x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value p) (PoisonOr.value x) =
      PoisonOr.value ({ id := p.id, offset := p.offset + x } : Pointer) := rfl

theorem zext64 (i : Nat) (h : i < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 i) = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem off_add (o : BitVec 64) (i : Nat) (h : o.toNat + i < 2 ^ 64) :
    (o + BitVec.ofNat 64 i).toNat = o.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- `block[i]` (`ir.ll`: `zext i32 %i to i64`, `getelementptr inbounds i8, ptr %arg6, i64`,
`load i8`). -/
theorem load_byte {s : GlobalState} {p : Pointer} {B : ByteArray} (hB : Blk s p B) {i : Nat}
    (hi : i < B.size) (h32 : i < 2 ^ 32) (hp : p.offset.toNat + B.size ≤ 2 ^ 64) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value p)
        (PoisonOr.value (BitVec.zeroExtend 64 (BitVec.ofNat 32 i)))) 8) : EffectM (LLVM.IntW 8)) s =
      .value (.value (B.get! i).toBitVec, s) := by
  rw [zext64 i h32, ptradd_val]
  exact load_at s p.id _ _ 8 _ (off_add p.offset i (by omega)) (hB i hi)

/-- `quadrant[i]` (`ir.ll`: `zext i32 %i to i64`, `getelementptr inbounds i16, ptr %arg7, i64`,
which the importer makes a multiplication by 2, `load i16`). -/
theorem load_quad {s : GlobalState} {p : Pointer} {Q : Array Nat} (hQ : Quad s p Q) {i : Nat}
    (hi : i < Q.size) (h32 : i < 2 ^ 32) (hp : p.offset.toNat + 2 * Q.size ≤ 2 ^ 64) :
    (liftM (SLLVM.load (SLLVM.ptradd (PoisonOr.value p)
        (PoisonOr.value (BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 2))) 16) :
        EffectM (LLVM.IntW 16)) s =
      .value (.value (BitVec.ofNat 16 Q[i]!), s) := by
  have hm : BitVec.zeroExtend 64 (BitVec.ofNat 32 i) * BitVec.ofInt 64 2 =
      BitVec.ofNat 64 (2 * i) := by
    rw [zext64 i h32]
    apply BitVec.eq_of_toNat_eq
    have h2 : (BitVec.ofInt 64 2).toNat = 2 := by decide
    rw [BitVec.toNat_mul, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [hm, ptradd_val]
  exact load_at s p.id _ _ 16 _ (off_add p.offset (2 * i) (by omega)) (hQ i hi)

/-! ### 32-bit arithmetic -/

/-- `i1++` (`add i32 %x, 1`). -/
theorem add_one32 (i : Nat) : BitVec.ofNat 32 i + BitVec.ofInt 32 1 = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Zero-extended bytes (or 16-bit words) are equal iff they are. -/
theorem zext_eq_iff {w : Nat} (h : w ≤ 32) (x y : BitVec w) :
    BitVec.zeroExtend 32 x = BitVec.zeroExtend 32 y ↔ x = y := by
  constructor
  · intro e
    apply BitVec.eq_of_toNat_eq
    have he := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth] at he
    have hx := x.isLt
    have hy := y.isLt
    have hw : 2 ^ w ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
  · rintro rfl
    rfl

/-- The signed `>` of zero-extended bytes (or 16-bit words) is their order. -/
theorem zext_slt {w : Nat} (h : w ≤ 16) (x y : BitVec w) :
    (BitVec.zeroExtend 32 y <ₛ BitVec.zeroExtend 32 x) = decide (x.toNat > y.toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  have : 2 ^ w ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) h
  have ex : (BitVec.zeroExtend 32 x).toInt = x.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  have ey : (BitVec.zeroExtend 32 y).toInt = y.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [BitVec.slt, ex, ey]
  by_cases hc : y.toNat < x.toNat <;> simp [hc] <;> omega

/-- `trunc i32 (zext i1 c) to i8` is the returned `Bool`. -/
theorem trunc_ofBool (c : Bool) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.ofBool c)) = rv c := by
  cases c <;> rfl

theorem toNat_ofInt32 (k : Nat) (h : k < 2 ^ 31) : (BitVec.ofInt 32 (k : Int)).toNat = k := by
  rw [BitVec.toNat_ofInt]
  omega

/-- The node a two-way branch picks, as a number. -/
theorem toNat_ite (c : Prop) [Decidable c] (t f : Nat) (ht : t < 2 ^ 31) (hf : f < 2 ^ 31) :
    (if c then BitVec.ofInt 32 (t : Int) else BitVec.ofInt 32 (f : Int)).toNat =
      if c then t else f := by
  split
  · exact toNat_ofInt32 t ht
  · exact toNat_ofInt32 f hf

/-- `pure` in `EffectM`, run. -/
theorem effect_pure {α : Type} (a : α) (s : GlobalState) :
    (pure a : EffectM α) s = PoisonOr.value (a, s) := rfl

/-- `k = nblock + 8` (`add i32 %arg8, 8`, `blocksort.c:408`). -/
theorem add_eight32 (i : Nat) :
    BitVec.ofNat 32 i + BitVec.ofInt 32 8 = BitVec.ofNat 32 (i + 8) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofInt 32 8).toNat = 8 := by decide
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- `k -= 8` (`sub nsw i32 %.04, 8`, `blocksort.c:463`) does not overflow for `0 ≤ k < 2^31`. -/
theorem ssub8 (k : Nat) (hk : k < 2 ^ 31) :
    (BitVec.ofNat 32 k).ssubOverflow (BitVec.ofInt 32 8) = false := by
  have h8 : (BitVec.ofInt 32 8).toInt = 8 := by decide
  simp only [BitVec.ssubOverflow, toInt_ofNat32 k hk, h8]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem sub8 (k : Nat) (hk : 8 ≤ k) :
    BitVec.ofNat 32 k - BitVec.ofInt 32 8 = BitVec.ofNat 32 (k - 8) := by
  apply BitVec.eq_of_toNat_eq
  have h8 : (BitVec.ofInt 32 8).toNat = 8 := by decide
  rw [BitVec.toNat_sub, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `k >= 0` (`icmp sge i32 %i507, 0`, `blocksort.c:466`) for a `k` below `2^31`. -/
theorem sle0 (m : Nat) (hm : m < 2 ^ 31) : (BitVec.ofInt 32 0 ≤ₛ BitVec.ofNat 32 m) = true := by
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  rw [BitVec.sle, h0, toInt_ofNat32 m hm]
  simp

/-- `k - 8 >= 0`, for `0 ≤ k < 2^31`. -/
theorem sle_sub8 (k : Nat) (hk : k < 2 ^ 31) :
    (BitVec.ofInt 32 0 ≤ₛ BitVec.ofNat 32 k - BitVec.ofInt 32 8) = decide (8 ≤ k) := by
  have h0 : (BitVec.ofInt 32 0).toInt = 0 := by decide
  by_cases h : 8 ≤ k
  · rw [sub8 k h, BitVec.sle, h0, toInt_ofNat32 (k - 8) (by omega)]
    simp only [h, decide_true, decide_eq_true_eq]
    omega
  · have e : BitVec.ofNat 32 k - BitVec.ofInt 32 8 = BitVec.ofInt 32 ((k : Int) - 8) := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, toInt_ofNat32 k hk, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      rfl
    rw [e, BitVec.sle, h0, BitVec.toInt_ofInt]
    simp only [h, decide_false, decide_eq_false_iff_not]
    rw [Int.bmod_eq_of_le (by omega) (by omega)]
    omega

/-- `i1 >= nblock` (`icmp uge`, `blocksort.c:460-461`). -/
theorem ule32 (n x : Nat) (hn : n < 2 ^ 32) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 n ≤ᵤ BitVec.ofNat 32 x) = decide (n ≤ x) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hx]

/-- `if (i1 >= nblock) i1 -= nblock;` (`blocksort.c:460-461`, a `select`). -/
theorem wrap32 (n x : Nat) (hn : n < 2 ^ 32) (hx : x < 2 ^ 32) :
    (if (BitVec.ofNat 32 n ≤ᵤ BitVec.ofNat 32 x) = true then
        BitVec.ofNat 32 x - BitVec.ofNat 32 n
      else BitVec.ofNat 32 x) = BitVec.ofNat 32 (if n ≤ x then x - n else x) := by
  rw [ule32 n x hn hx]
  by_cases h : n ≤ x
  · simp only [h, decide_true, ite_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-- `(*budget)--` (`add nsw i32 %i508, -1`, `blocksort.c:464`) does not overflow above `-2^31`. -/
theorem sadd_m1 (b : Int) (h1 : -2 ^ 31 < b) (h2 : b < 2 ^ 31) :
    (BitVec.ofInt 32 b).saddOverflow (-1#32) = false := by
  have hm : (-1#32).toInt = -1 := by decide
  simp only [BitVec.saddOverflow, hm, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem add_m1 (b : Int) : BitVec.ofInt 32 b + -1#32 = BitVec.ofInt 32 (b - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  have hm : (-1#32).toInt = -1 := by decide
  rw [hm, Int.bmod_add_bmod]
  rfl

/-- The negated branch condition (`xor i1 %c, true`) of the phi on the edge out of the loop. -/
theorem ofBool_xor_one (c : Bool) :
    (BitVec.ofBool c ^^^ BitVec.ofInt 1 1 = 1#1) ↔ c = false := by
  cases c <;> decide

end Bzip2LeanMLIR.Fn.mainGtU
