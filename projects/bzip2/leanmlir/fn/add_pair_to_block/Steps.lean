import add_pair_to_block.Mem
import Bzip2.Oracle.Crc

/-!
# `add_pair_to_block`: one step of each node of the imported program

Lemmas about `Fn.step` on `Bzip2LeanMLIR.Fn.add_pair_to_block.fn` (`Program.lean`, imported from
`ir.ll`, `bzlib.c:215-247`): for each node, what one step does when the slots it reads and the
memory it loads hold known values. `Refines.lean` is proved from these, never from the nodes'
code.

The slots: 0 `%arg` (the `EState*` `s`), 1 `%.0` (`i`), 2 `%i2` (`ch`), 3 `%i128` (`&s->nblock`,
carried from node 7 to node 8), 4 the address of `BZ2_crc32Table`. The nodes are the IR's basic
blocks:
* 0 `bb`: `ch = (UChar)(s->state_in_ch); i = 0` (`bzlib.c:219-220`);
* 1 `bb3`: `i < s->state_in_len` (`bzlib.c:220`);
* 2 `bb7`: `BZ_UPDATE_CRC(s->blockCRC, ch); i++` (`bzlib.c:221`, `bzlib_private.h:167-172`);
* 3 `bb23`: `s->inUse[s->state_in_ch] = True`, then `switch (s->state_in_len)`
  (`bzlib.c:223-224`);
* 4 `bb31`, 5 `bb41`, 6 `bb60`: cases 1, 2, 3, that many `s->block[s->nblock] = ch; s->nblock++`
  (`bzlib.c:225-236`);
* 7 and 8 `bb88` (cut in two at 48 instructions): the default case,
  `s->inUse[s->state_in_len-4] = True`, four `ch`s and the byte `state_in_len-4`
  (`bzlib.c:237-245`);
* 9 `bb144`: `ret void`, through node 10 (`.ret`).

The fields, at byte offsets from `s` (`%struct.EState` in `ir.ll`, the x86-64 layout of
`bzlib_private.h:196-266`): `block` 64 (a pointer, 8 bytes), `state_in_ch` 92, `state_in_len`
96, `nblock` 108, `inUse` 128 (256 bytes), `blockCRC` 648.

`runFuel` is then composed with `Reach`: some number of steps from one node and state to another.
-/

namespace Bzip2LeanMLIR.Fn.add_pair_to_block

open LeanMLIR Bzip2LeanMLIR.CFG

/-- The slots of `fn`. -/
abbrev St := State fn.tys

theorem nodes0 : fn.nodes[0]? = some (.code [0] [1, 2] node0) := rfl
theorem nodes1 : fn.nodes[1]? = some (.code [0, 1] [] node1) := rfl
theorem nodes2 : fn.nodes[2]? = some (.code [0, 2, 4, 1] [1] node2) := rfl
theorem nodes3 : fn.nodes[3]? = some (.code [0] [] node3) := rfl
theorem nodes4 : fn.nodes[4]? = some (.code [0, 2] [] node4) := rfl
theorem nodes5 : fn.nodes[5]? = some (.code [0, 2] [] node5) := rfl
theorem nodes6 : fn.nodes[6]? = some (.code [0, 2] [] node6) := rfl
theorem nodes7 : fn.nodes[7]? = some (.code [0, 2] [3] node7) := rfl
theorem nodes8 : fn.nodes[8]? = some (.code [3, 0] [] node8) := rfl
theorem nodes9 : fn.nodes[9]? = some (.code [] [] node9) := rfl
theorem nodes10 : fn.nodes[10]? = some .ret := rfl

/-! ### Byte offsets and 32-bit arithmetic -/

/-- The byte offset of a field `k` bytes into the `EState` at offset `o`. -/
theorem off_field (o : BitVec 64) (k : Nat) (x : BitVec 64) (hx : x.toNat = k)
    (h : o.toNat + k < 2 ^ 64) : (o + x).toNat = o.toNat + k := by
  rw [BitVec.toNat_add, hx, Nat.mod_eq_of_lt h]

theorem toNat_ofInt64_64 : (BitVec.ofInt 64 64).toNat = 64 := by decide
theorem toNat_ofInt64_92 : (BitVec.ofInt 64 92).toNat = 92 := by decide
theorem toNat_ofInt64_96 : (BitVec.ofInt 64 96).toNat = 96 := by decide
theorem toNat_ofInt64_108 : (BitVec.ofInt 64 108).toNat = 108 := by decide
theorem toNat_ofInt64_128 : (BitVec.ofInt 64 128).toNat = 128 := by decide
theorem toNat_ofInt64_648 : (BitVec.ofInt 64 648).toNat = 648 := by decide

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (x y : Nat) (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    (BitVec.ofNat 32 x <ₛ BitVec.ofNat 32 y) = decide (x < y) := by
  rw [BitVec.slt_eq_decide, toInt_ofNat32 x hx, toInt_ofNat32 y hy]
  simp

theorem saddOverflow_one (x : Nat) (h : x + 1 < 2 ^ 31) :
    (BitVec.ofNat 32 x).saddOverflow (BitVec.ofInt 32 1) = false := by
  have h1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := by decide
  rw [h1, BitVec.saddOverflow, toInt_ofNat32 x (by omega), toInt_ofNat32 1 (by omega)]
  simp; omega

theorem add_one32 (x : Nat) :
    BitVec.ofNat 32 x + BitVec.ofInt 32 1 = BitVec.ofNat 32 (x + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ssubOverflow_four (x : Nat) (h4 : 4 ≤ x) (h : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).ssubOverflow (BitVec.ofInt 32 4) = false := by
  have h1 : BitVec.ofInt 32 4 = BitVec.ofNat 32 4 := by decide
  rw [h1, BitVec.ssubOverflow, toInt_ofNat32 x h, toInt_ofNat32 4 (by omega)]
  simp; omega

theorem sub_four32 (x : Nat) (h4 : 4 ≤ x) :
    BitVec.ofNat 32 x - BitVec.ofInt 32 4 = BitVec.ofNat 32 (x - 4) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : BitVec.ofInt 32 4 = BitVec.ofNat 32 4 := by decide
  rw [h1, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

theorem toNat_sext64 (j : Nat) (h : j < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 j)).toNat = j := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem truncate_ofNat_byte (c : UInt8) :
    BitVec.truncate 8 (BitVec.ofNat 32 c.toNat) = c.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec]
  have := c.toNat_lt
  omega

theorem truncate_ofNat8 (x : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 32 x) = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofInt32_eq_ofNat (x : Nat) (k : Int) (hk0 : 0 ≤ k) (hk : k < 2 ^ 31) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x = BitVec.ofInt 32 k) ↔ (x : Int) = k := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [toInt_ofNat32 x hx, BitVec.toInt_ofInt] at this
    rw [this, Int.bmod_eq_of_le (by omega) (by omega)]
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [toInt_ofNat32 x hx, BitVec.toInt_ofInt, ← h, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ### `BZ_UPDATE_CRC`: the table lookup is the Oracle's `Crc.updateByte` -/

/-- The index `BZ_UPDATE_CRC` computes, `(crc >> 24) ^ ch` (`bzlib_private.h:167-172`), as the IR
computes it, is a byte, and it is the one `Crc.updateByte` looks up. -/
theorem crc_idx (crc : UInt32) (c : UInt8) :
    ((crc >>> 24) ^^^ c.toUInt32).toNat &&& 0xff =
      (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat ∧
    (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat < 256 := by
  have h24 : (BitVec.ofInt 32 24).toNat = 24 := by decide
  have h24' : (UInt32.toBitVec 24 % 32).toNat = 24 := by decide
  have hlt : (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
      BitVec.zeroExtend 32 c.toBitVec).toNat < 256 := by
    rw [BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, h24]
    simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have h1 : crc.toBitVec.toNat >>> 24 < 2 ^ 8 := by
      rw [Nat.shiftRight_eq_div_pow]; have := crc.toBitVec.isLt; omega
    have h2 : c.toNat % 2 ^ 32 < 2 ^ 8 := by have := c.toNat_lt; omega
    exact Nat.xor_lt_two_pow h1 h2
  refine ⟨?_, hlt⟩
  rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have e : ((crc >>> 24) ^^^ c.toUInt32).toNat =
      (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^ BitVec.zeroExtend 32 c.toBitVec).toNat := by
    show ((crc >>> 24) ^^^ c.toUInt32).toBitVec.toNat = _
    rw [UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32]
    rw [BitVec.toNat_xor, BitVec.toNat_xor, BitVec.ushiftRight_eq', BitVec.ushiftRight_eq',
      h24, h24']
  rw [e, Nat.mod_eq_of_lt hlt]

/-- One `BZ_UPDATE_CRC` as the IR computes it (`%i10` to `%i19` in `ir.ll`) is the Oracle's
`Crc.updateByte`. -/
theorem updateByte_bits (crc : UInt32) (c : UInt8) :
    (Bzip2.Oracle.Crc.updateByte crc c).toBitVec =
      crc.toBitVec <<< BitVec.ofInt 32 8 ^^^ (Bzip2.Oracle.Crc.table[
        (crc.toBitVec >>> BitVec.ofInt 32 24 ^^^
          BitVec.zeroExtend 32 c.toBitVec).toNat]!).toBitVec := by
  unfold Bzip2.Oracle.Crc.updateByte
  rw [(crc_idx crc c).1, UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft]
  congr 1

/-- The byte offset of entry `x` of a table of 32-bit words at offset `o`. -/
theorem off_table (o : BitVec 64) (x : BitVec 32) (hx : x.toNat < 256)
    (h : o.toNat + 1024 ≤ 2 ^ 64) :
    (o + BitVec.zeroExtend 64 x * BitVec.ofInt 64 4).toNat = o.toNat + 4 * x.toNat := by
  have h4 : (BitVec.ofInt 64 4).toNat = 4 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_mul, h4, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x.toNat * 4 < 2 ^ 64), Nat.mul_comm x.toNat 4,
    Nat.mod_eq_of_lt (by omega)]

/-! ### One step of each node -/

section
variable (env : Env)

/-- `bb`: `ch = (UChar)(s->state_in_ch)`, and `i = 0` on the way to `bb3`. -/
theorem step0 (st : St) (s : GlobalState) (p : Pointer) (c : UInt8)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr)) (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hch : Bits s p.id (8 * (p.offset.toNat + 92)) 32 (BitVec.ofNat 32 c.toNat)) :
    (fn.step env 0 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update (Function.update st 1
        (PoisonOr.value (BitVec.ofNat 32 0) : LLVM.IntW 32)) 2
        (PoisonOr.value c.toBitVec : LLVM.IntW 8)), s) := by
  rw [Fn.step_code env fn nodes0]
  simp only [pick_cons, pick_nil]
  rw [h0]
  simp only [node0, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_92 (by omega)) hch]
  simp only [PoisonOr.value_bind, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons,
    write_nil, EffectM.pure_eq, truncate_ofNat_byte]
  rfl

/-- `bb3` when `i < s->state_in_len`: on to `bb7`. -/
theorem step1_lt (st : St) (s : GlobalState) (p : Pointer) (i len : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h1 : st 1 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32))
    (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hlen : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (hi : i < 2 ^ 31) (hl : len < 2 ^ 31) (hlt : i < len) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (2, st), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h0, h1]
  simp only [node1, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_96 (by omega)) hlen]
  simp only [PoisonOr.value_bind, slt_ofNat32 i len hi hl, hlt, decide_true, ite_true,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, EffectM.pure_eq]
  rfl

/-- `bb3` when `i >= s->state_in_len`: on to `bb23`. -/
theorem step1_ge (st : St) (s : GlobalState) (p : Pointer) (i len : Nat)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h1 : st 1 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32))
    (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hlen : Bits s p.id (8 * (p.offset.toNat + 96)) 32 (BitVec.ofNat 32 len))
    (hi : i < 2 ^ 31) (hl : len < 2 ^ 31) (hge : len ≤ i) :
    (fn.step env 1 st : StateT GlobalState PoisonOr _) s = .value (.inl (3, st), s) := by
  rw [Fn.step_code env fn nodes1]
  simp only [pick_cons, pick_nil]
  rw [h0, h1]
  simp only [node1, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_96 (by omega)) hlen]
  simp only [PoisonOr.value_bind, slt_ofNat32 i len hi hl, show ¬ i < len by omega, decide_false,
    Bool.false_eq_true, ite_false, hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil,
    EffectM.pure_eq]
  rfl

/-- `bb7`: `BZ_UPDATE_CRC(s->blockCRC, ch)` (`bzlib.c:221`) is the Oracle's `Crc.updateByte`, read
from `BZ2_crc32Table` at `tbl`; then `i++`, back to `bb3`. -/
theorem step2 (st : St) (s : GlobalState) (p tbl : Pointer) (c : UInt8) (i : Nat) (crc : UInt32)
    (h0 : st 0 = (PoisonOr.value p : SLLVM.Ptr))
    (h2 : st 2 = (PoisonOr.value c.toBitVec : LLVM.IntW 8))
    (h4 : st 4 = (PoisonOr.value tbl : SLLVM.Ptr))
    (h1 : st 1 = (PoisonOr.value (BitVec.ofNat 32 i) : LLVM.IntW 32)) (hi : i + 1 < 2 ^ 31)
    (h64 : p.offset.toNat + 652 ≤ 2 ^ 64)
    (hcrc : Bits s p.id (8 * (p.offset.toNat + 648)) 32 crc.toBitVec)
    (hT64 : tbl.offset.toNat + 1024 ≤ 2 ^ 64)
    (hT : ∀ j < 256, Bits s tbl.id (8 * (tbl.offset.toNat + 4 * j)) 32
      (Bzip2.Oracle.Crc.table[j]!).toBitVec) :
    ∃ s', (fn.step env 2 st : StateT GlobalState PoisonOr _) s =
      .value (.inl (1, Function.update st 1
        (PoisonOr.value (BitVec.ofNat 32 (i + 1)) : LLVM.IntW 32)), s') ∧
      Stored s s' p.id (8 * (p.offset.toNat + 648)) 32
        (Bzip2.Oracle.Crc.updateByte crc c).toBitVec := by
  rw [Fn.step_code env fn nodes2]
  simp only [pick_cons, pick_nil]
  rw [h0, h2, h4, h1]
  simp only [node2, op]; apb_denote
  simp only [ptradd_value]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_648 (by omega)) hcrc]
  simp only [PoisonOr.value_bind]
  rw [load_at s p.id _ _ 32 _ (off_field _ _ _ toNat_ofInt64_648 (by omega)) hcrc]
  have hsh24 : ¬ (BitVec.ofInt 32 24 ≥ ((32 : Nat) : BitVec 32)) := by decide
  have hsh8 : ¬ (BitVec.ofInt 32 8 ≥ ((32 : Nat) : BitVec 32)) := by decide
  simp only [PoisonOr.value_bind, hsh24, hsh8, ite_false, ptradd_value]
  obtain ⟨-, hlt⟩ := crc_idx crc c
  rw [load_at s tbl.id _ _ 32 _ (off_table _ _ hlt hT64) (hT _ hlt)]
  simp only [PoisonOr.value_bind, ← updateByte_bits]
  obtain ⟨s', e, hS⟩ := store_at s p.id _ _ 32 (Bzip2.Oracle.Crc.updateByte crc c).toBitVec
    crc.toBitVec (off_field _ _ _ toNat_ofInt64_648 (by omega)) hcrc
  rw [e]
  refine ⟨s', ?_, hS⟩
  simp only [PoisonOr.value_bind, saddOverflow_one i hi, add_one32, Bool.false_eq_true, ite_false,
    hvector_head_cons, hvector_tail_cons, getOrUB_value, write_cons, write_nil, EffectM.pure_eq]
  rfl

/-- `bb144`: on to the `ret` node. -/
theorem step9 (st : St) (s : GlobalState) :
    (fn.step env 9 st : StateT GlobalState PoisonOr _) s = .value (.inl (10, st), s) := by
  rw [Fn.step_code env fn nodes9]
  simp only [pick_nil]
  simp only [node9, op]; apb_denote
  simp only [hvector_head_cons, hvector_tail_cons, getOrUB_value, write_nil, EffectM.pure_eq]
  rfl

theorem step10 (st : St) (s : GlobalState) :
    (fn.step env 10 st : StateT GlobalState PoisonOr _) s = .value (.inr .nil, s) := by
  rw [Fn.step_ret env fn nodes10]
  rfl

end

end Bzip2LeanMLIR.Fn.add_pair_to_block
