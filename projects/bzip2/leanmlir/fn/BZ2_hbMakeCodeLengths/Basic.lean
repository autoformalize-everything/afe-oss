import BZ2_hbMakeCodeLengths.Program
import Bzip2LeanMLIR.Bits

/-!
# `BZ2_hbMakeCodeLengths`: tools for the proof

* `mcl_denote`: the track's `sllvm_denote` (`Bzip2LeanMLIR/CFG.lean`), which also unfolds
  `select`, `xor` and `and`. Upstream, `InstCombine.LLVM.Op.select`, `.xor` and `.and` are
  compositions (`MOp.select ∘ .concrete`), like `icmp`, and the denotation's `match` does not reduce
  until they are unfolded. (A candidate for the shared library.)
* 32-bit arithmetic on values `BitVec.ofInt 32 z`: comparisons, `nsw` overflow, shifts, and the
  64-bit byte offsets of `getelementptr`.
* `Steps`: from one node and state, some fuel reaches another node and state, with no UB.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG

/-- Unfold a node's denotation into `EffectM` code (`sllvm_denote`, plus `select`, `xor` and
`and`). -/
macro "mcl_denote" : tactic => `(tactic|(
  simp -failIfUnchanged only [SLLVM.Op.icmp, InstCombine.LLVM.Op.icmp, SLLVM.Op.select,
    InstCombine.LLVM.Op.select, SLLVM.Op.xor, InstCombine.LLVM.Op.xor, SLLVM.Op.and,
    InstCombine.LLVM.Op.and, Function.comp_apply]
  simp_peephole
  simp -failIfUnchanged only [bind_map_left, map_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil]
  simp_sllvm))

/-! ### 32-bit values -/

/-- The 32-bit value of the integer `z` (two's complement). -/
abbrev v32 (z : Int) : LLVM.IntW 32 := PoisonOr.value (BitVec.ofInt 32 z)

/-- `z` fits in a C `int` (`Int32`). -/
def R32 (z : Int) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

theorem R32.of_nat {n : Nat} (h : n < 2 ^ 31) : R32 (n : Int) := ⟨by omega, by omega⟩

theorem R32.of_bounds {z : Int} (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : R32 z := ⟨h1, h2⟩

theorem toInt_ofInt32 {z : Int} (h : R32 z) : (BitVec.ofInt 32 z).toInt = z :=
  BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2

theorem slt_ofInt {x y : Int} (hx : R32 x) (hy : R32 y) :
    (BitVec.ofInt 32 x <ₛ BitVec.ofInt 32 y) = decide (x < y) := by
  simp only [BitVec.slt, toInt_ofInt32 hx, toInt_ofInt32 hy]

theorem sle_ofInt {x y : Int} (hx : R32 x) (hy : R32 y) :
    (BitVec.ofInt 32 x ≤ₛ BitVec.ofInt 32 y) = decide (x ≤ y) := by
  simp only [BitVec.sle, toInt_ofInt32 hx, toInt_ofInt32 hy]

theorem ofInt_eq_ofInt_iff {x y : Int} (hx : R32 x) (hy : R32 y) :
    BitVec.ofInt 32 x = BitVec.ofInt 32 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [toInt_ofInt32 hx, toInt_ofInt32 hy] at this
  · intro h; rw [h]

theorem saddOverflow_ofInt {x y : Int} (hx : R32 x) (hy : R32 y) (hxy : R32 (x + y)) :
    (BitVec.ofInt 32 x).saddOverflow (BitVec.ofInt 32 y) = false := by
  have h1 := toInt_ofInt32 hx
  have h2 := toInt_ofInt32 hy
  simp only [BitVec.saddOverflow, h1, h2, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  unfold R32 at hxy
  constructor <;> omega

theorem ssubOverflow_ofInt {x y : Int} (hx : R32 x) (hy : R32 y) (hxy : R32 (x - y)) :
    (BitVec.ofInt 32 x).ssubOverflow (BitVec.ofInt 32 y) = false := by
  have h1 := toInt_ofInt32 hx
  have h2 := toInt_ofInt32 hy
  simp only [BitVec.ssubOverflow, h1, h2, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  unfold R32 at hxy
  constructor <;> omega

theorem add_ofInt (x y : Int) : BitVec.ofInt 32 x + BitVec.ofInt 32 y = BitVec.ofInt 32 (x + y) :=
  (BitVec.ofInt_add x y).symm

theorem sub_ofInt (x y : Int) :
    BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem shl_ofInt_one (x : Int) :
    BitVec.ofInt 32 x <<< BitVec.ofInt 32 1 = BitVec.ofInt 32 (x * 2) := by
  have h1 : (BitVec.ofInt 32 1).toNat = 1 := by decide
  have h2 : BitVec.twoPow 32 1 = BitVec.ofInt 32 2 := by decide
  rw [BitVec.shiftLeft_eq', h1, BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul, h2]

/-- The shift amount `1` of `vec <<= 1` is below the width: `shl` is not poison. -/
theorem shl_one_ok : ¬ (BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32)) := by decide

theorem zext_byte (b : BitVec 8) : BitVec.zeroExtend 32 b = BitVec.ofInt 32 (b.toNat : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem sext_nat (i : Nat) (h : i < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) = BitVec.ofNat 64 i := by
  rw [BitVec.ofInt_natCast, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    simp; omega

/-- The byte offset of `getelementptr i8, p, (sext i)`. -/
theorem offset_byte (o : BitVec 64) (i : Nat) (h : i < 2 ^ 31) (ho : o.toNat + i < 2 ^ 64) :
    (o + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int))).toNat = o.toNat + i := by
  have hs := sext_nat i h
  rw [hs, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt ho]

/-- The byte offset of `getelementptr i32, p, (sext i)`. -/
theorem offset_word (o : BitVec 64) (i : Nat) (h : i < 2 ^ 31) (ho : o.toNat + 4 * i < 2 ^ 64) :
    (o + BitVec.signExtend 64 (BitVec.ofInt 32 (i : Int)) * BitVec.ofInt 64 4).toNat =
      o.toNat + 4 * i := by
  have hs := sext_nat i h
  have h4 : (BitVec.ofInt 64 4).toNat = 4 := by decide
  rw [hs, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h4,
    Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := i * 4) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-! ### Runs of the function: `Steps` -/

variable (X : Env)

/-- From node `pc` with slots `st` and memory `s`, the function reaches node `pc'` with slots `st'`
and memory `s'`, with no UB on the way: some fuel `n` turns every run from the first into the
same run from the second. -/
def Steps (pc : Nat) (st : State tys) (s : GlobalState) (pc' : Nat) (st' : State tys)
    (s' : GlobalState) : Prop :=
  ∃ n, ∀ k, (fn.runFuel (env X) (n + k) pc st : StateT GlobalState PoisonOr _) s =
    (fn.runFuel (env X) k pc' st' : StateT GlobalState PoisonOr _) s'

variable {X}

theorem Steps.refl (pc : Nat) (st : State tys) (s : GlobalState) : Steps X pc st s pc st s :=
  ⟨0, fun k => by rw [Nat.zero_add]⟩

theorem Steps.trans {pc1 pc2 pc3 : Nat} {st1 st2 st3 : State tys} {s1 s2 s3 : GlobalState}
    (h1 : Steps X pc1 st1 s1 pc2 st2 s2) (h2 : Steps X pc2 st2 s2 pc3 st3 s3) :
    Steps X pc1 st1 s1 pc3 st3 s3 := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  exact ⟨n1 + n2, fun k => by rw [Nat.add_assoc, h1, h2]⟩

/-- One node that goes on to another. -/
theorem Steps.of_step {pc pc' : Nat} {st st' : State tys} {s s' : GlobalState}
    (h : (Fn.step (env X) fn pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (pc', st'), s')) : Steps X pc st s pc' st' s' := by
  refine ⟨1, fun k => ?_⟩
  rw [Nat.add_comm, Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [h]
  rfl

/-- A code node: its denotation's result, read as the next node and the new slot values. -/
theorem step_code_value {pc : Nat} {ins outs : List Nat}
    {body : Com SLLVM ⟨ins.map (slotTy tys)⟩ .impure (SLLVM.Ty.bitvec 32 :: outs.map (slotTy tys))}
    (hn : fn.nodes[pc]? = some (.code ins outs body)) (st : State tys) (s s' : GlobalState)
    (next : BitVec 32) (vals : HVector TyDenote.toType (outs.map (slotTy tys)))
    (h : (body.denote (Ctxt.Valuation.ofHVector (pick st ins)) : StateT GlobalState PoisonOr _) s =
      .value (.cons (PoisonOr.value next) vals, s')) :
    (Fn.step (env X) fn pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (next.toNat, write st outs vals), s') := by
  rw [Fn.step_code (env X) fn hn]
  simp only [EffectM.bind_eq]
  rw [h]
  rfl

/-- A code node whose denotation goes on to node `pc'` (its first result, as `i32`). -/
theorem Steps.code {pc pc' : Nat} {ins outs : List Nat}
    {body : Com SLLVM ⟨ins.map (slotTy tys)⟩ .impure (SLLVM.Ty.bitvec 32 :: outs.map (slotTy tys))}
    (hn : fn.nodes[pc]? = some (.code ins outs body)) (st : State tys) (s s' : GlobalState)
    (next : BitVec 32) (hnext : next.toNat = pc')
    (vals : HVector TyDenote.toType (outs.map (slotTy tys)))
    (h : (body.denote (Ctxt.Valuation.ofHVector (pick st ins)) : StateT GlobalState PoisonOr _) s =
      .value (.cons (PoisonOr.value next) vals, s')) :
    Steps X pc st s pc' (write st outs vals) s' := by
  have := step_code_value (X := X) hn st s s' next vals h
  rw [hnext] at this
  exact Steps.of_step this

/-! ### Small facts for `simp` -/

theorem ptradd_value (b : BlockId) (o x : BitVec 64) :
    SLLVM.ptradd (PoisonOr.value ⟨b, o⟩) (PoisonOr.value x) = PoisonOr.value ⟨b, o + x⟩ := rfl

theorem not_true1 : (BitVec.ofBool true ^^^ BitVec.ofInt 1 1 = 1#1) = False :=
  eq_false (by decide)
theorem not_false1 : (BitVec.ofBool false ^^^ BitVec.ofInt 1 1 = 1#1) = True :=
  eq_true (by decide)

theorem ofBool_decide_xor_one (p : Prop) [Decidable p] :
    (BitVec.ofBool (decide p) ^^^ BitVec.ofInt 1 1 = 1#1) = ¬ p := by
  by_cases h : p <;> simp [h]

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
