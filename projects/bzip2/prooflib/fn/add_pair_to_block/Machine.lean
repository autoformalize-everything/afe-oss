module

public import fn.add_pair_to_block.Model
public import Bzip2ProofLib.Atoms.Bzlib
public import ProofLib.VDec.V2
public import fn.add_pair_to_block.Decomp
import ProofLib.IPM
import ProofLib.VDec.IR.BV

/-!
# `add_pair_to_block` over its AArch64 machine code

`add_pair_to_block_model`: the 312 bytes clang emits for `add_pair_to_block`
(`add_pair_to_blockAtom`, the 78 instructions of `.text.add_pair_to_block` in `bzlib.o`, lifted
to twelve blocks in `Decomp.lean`), called by AAPCS64 at any placement, meet `Model.modelSpec`
with the values the C code leaves. The blocks, in the order the code runs them:

* block 0 (`b0`; `bzlib.c:219-220`): `ldp w8, w9, [x0, #0x5c]` (`state_in_ch`, `state_in_len`
  in one 8-byte load: `pair_join`, `pair_split`), `cmp w9, #1; b.lt`: whether the loop runs (it
  does: `len ≥ 1`);
* block 1 (`b1`): loads `blockCRC`, `ch & 0xff` and the address of `BZ2_crc32Table` (`adrp`/`add`
  with relocations; `cfg_sym`); block 2 (`crc_loop`; `bzlib.c:220-222`): one `BZ_UPDATE_CRC` and
  `str w11, [x0, #0x288]` per pass, `len` passes (`crcRun`);
* block 3 (`b3`; `bzlib.c:223-224`): `inUse[ch] = 1` (`strb w11, [x10, x8]`), and the `switch`
  through blocks 4 and 5 (`b4`, `b5`: `cmp w9, #2`, `cmp w9, #1`);
* blocks 6 (`case 1`), 7 then 9 (`case 2`), 8 then 9 (`case 3`) and 10 (`default`, with
  `inUse[len - 4] = 1` by `sturb w10, [x9, #-0x4]` and the count byte from `ldrb w9, [x0, #0x60]`),
  which store the run's bytes at `block[nblock]`, `block[nblock + 1]`, ... and store `nblock + 1`
  to `nblock` between two stores (`b6` to `b10`);
* block 11 (`b11`; the last `s->nblock++`): `ldr w8, [x0, #0x6c]; add; str`, `ret`.

`case1` to `case4` and `from3` put blocks 3 to 11 together, `whole` the whole function,
`add_pair_to_block_fnV2Ok` is it over the blocks, and `add_pair_to_block_model` lifts it to
`AbiCallOk` with `liftFn_abiCallOk_decompiled_noCallRelocs` (the atom's only relocations are the
two to `BZ2_crc32Table`, data, `Decomp.lean`: `SymId 0`).

The block buffer is `W.take m ++ runBytes c len ++ W.drop (m + runLen len)` after the run
(`chain1` to `chain4`): one `List.set` per byte stored. Words are `BitVec.ofNat 32 n` for
`n < 2 ^ 31` (`slt_ofNat32`, `sext_ofNat32` for the `ldrsw` of `nblock`). This is a `module`
file: the IPM tactics fail in a plain one (`Model.lean`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.add_pair_to_block

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.add_pair_to_block

/-! ## Machine words -/

theorem word64_pair (a b : BitVec 32) :
    word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = b ++ a := by
  have ha := AtomSep.word32OfBytesLE_leBytes32 a
  have hb := AtomSep.word32OfBytesLE_leBytes32 b
  simp only [word64OfBytesLE, word32OfBytesLE, leBytes32, List.cons_append, List.nil_append,
    List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd, Nat.zero_add] at ha hb ⊢
  rw [ha, hb]

theorem trunc_append (y x : BitVec 32) : BitVec.truncate 32 (y ++ x) = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_append_eq_right]

theorem trunc_append_shift (y x : BitVec 32) : BitVec.truncate 32 ((y ++ x) >>> 32) = y := by
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_ushiftRight_eq_extractLsb,
    BitVec.extractLsb'_append_eq_left]

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem trunc_zext (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
  have := v.isLt
  omega

theorem trunc_ofNat64 (j : Nat) : BitVec.truncate 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem zext_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem sext_ofNat32 (m : Nat) (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 m) = BitVec.ofNat 64 m := by
  have hmsb : (BitVec.ofNat 32 m).msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat64_succ (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add]

theorem ofNat32_succ (n : Nat) : BitVec.ofNat 32 n + 1#32 = BitVec.ofNat 32 (n + 1) := by
  rw [BitVec.ofNat_add]

theorem ofNat32_pred (n : Nat) (h : 1 ≤ n) :
    BitVec.ofNat 32 n - 1#32 = BitVec.ofNat 32 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem ofNat32_sub4 (n : Nat) (h : 4 ≤ n) (h' : n < 2 ^ 32) :
    BitVec.ofNat 32 n - 4#32 = BitVec.ofNat 32 (n - 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem and_ff (ch : Nat) (hch : ch < 256) :
    BitVec.ofNat 32 ch &&& 255#32 = BitVec.ofNat 32 ch := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (255#32).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ofNat32_eq_iff (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a = BitVec.ofNat 32 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro h; rw [h]

theorem idx_lt (ch : Nat) (hch : ch < 256) (crc : BitVec 32) :
    (BitVec.ofNat 32 ch ^^^ crc >>> 24).toNat < 256 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have hc := crc.isLt
  apply Nat.xor_lt_two_pow (n := 8)
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.shiftRight_eq_div_pow]; omega

theorem addr_idx (tbl : BitVec 64) (w : BitVec 32) (_h : w.toNat < 256) :
    tbl + BitVec.zeroExtend 64 w <<< 2 = tbl + BitVec.ofNat 64 (4 * w.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    BitVec.truncate_eq_setWidth]
  omega

/-- `0xfffffffffffffffc` is `-4`. -/
theorem neg4 : (18446744073709551612#64 : BitVec 64) = -(4#64) := by decide

/-- `&inUse[state_in_len - 4]` as `sturb w10, [x9, #-0x4]` forms it, `x9 = &inUse + len`. -/
theorem addr_back4 (a : BitVec 64) (len : Nat) (h : 4 ≤ len) :
    a + BitVec.ofNat 64 len + 18446744073709551612#64 = a + BitVec.ofNat 64 (len - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, len = k + 4 := ⟨len - 4, by omega⟩
  rw [neg4, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
    show BitVec.ofNat 64 4 = 4#64 from rfl, BitVec.add_sub_cancel]

/-- The first byte of a 32-bit word holding a byte value, zero-extended (`ldrb`). -/
theorem byte0_zext (n : Nat) (h : n < 256) :
    BitVec.zeroExtend 32 ((BitVec.ofNat 32 n).extractLsb' 0 8) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_zero]
  omega

theorem trunc8_ofNat32 (n : Nat) : BitVec.truncate 8 (BitVec.ofNat 32 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem trunc8_one : BitVec.truncate 8 (1#32) = 1#8 := by decide

theorem take1_leBytes32 (x : BitVec 32) :
    (List.take 1 (leBytes32 x)).headD 0#8 = x.extractLsb' 0 8 := rfl

theorem trunc8_ofNat64 (n : Nat) : BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-! ## Byte lists -/

theorem leBytes32_length (w : BitVec 32) : (leBytes32 w).length = 4 := rfl

@[simp] theorem wordsBytes_cons (w : BitVec 32) (ws : List (BitVec 32)) :
    wordsBytes (w :: ws) = leBytes32 w ++ wordsBytes ws := by
  simp [wordsBytes]

theorem wordsBytes_length (ws : List (BitVec 32)) : (wordsBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [wordsBytes_cons, List.length_append, ih, leBytes32_length,
      List.length_cons]; omega

theorem wordsBytes_drop (ws : List (BitVec 32)) :
    ∀ k, (wordsBytes ws).drop (4 * k) = wordsBytes (ws.drop k) := by
  induction ws with
  | nil => intro k; simp [wordsBytes]
  | cons w ws ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [wordsBytes_cons, List.drop_succ_cons]
      rw [show 4 * (k + 1) = (leBytes32 w).length + 4 * k by rw [leBytes32_length]; omega]
      rw [List.drop_length_add_append, ih]

theorem wordsBytes_getD (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ((wordsBytes ws).drop (4 * k)).take 4 = leBytes32 (ws.getD k 0) := by
  rw [wordsBytes_drop, List.drop_eq_getElem_cons hk, wordsBytes_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.take_left' (leBytes32_length _)

theorem set_eq (W : List (BitVec 8)) (i : Nat) (x : BitVec 8) (h : i < W.length) :
    W.take i ++ [x] ++ W.drop (i + 1) = W.set i x := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr (fun h' => absurd h h')]
  simp

theorem addr_5c_60 (a0 : BitVec 64) : a0 + 0x5c#64 + BitVec.ofNat 64 4 = a0 + 0x60#64 := by
  rw [BitVec.add_assoc]; rfl

theorem pair_eq (a0 : BitVec 64) (dq : Dfrac) (x y : BitVec 32) :
    ptsTo (a0 + 0x5c#64) dq (leBytes32 x ++ leBytes32 y) =
      (ptsTo (a0 + 0x5c#64) dq (leBytes32 x) ∗ ptsTo (a0 + 0x60#64) dq (leBytes32 y)) := by
  rw [ptsTo_append (by simp), leBytes32_length, addr_5c_60]

/-- `state_in_ch` and `state_in_len`, joined for `ldp w8, w9, [x0, #0x5c]`. -/
theorem pair_join (a0 : BitVec 64) (dq : Dfrac) (x y : BitVec 32) :
    (ptsTo (a0 + 0x5c#64) dq (leBytes32 x) ∗ ptsTo (a0 + 0x60#64) dq (leBytes32 y)) ⊢
      ptsTo (a0 + 0x5c#64) dq (leBytes32 x ++ leBytes32 y) := by
  rw [pair_eq]; exact Entails.rfl

theorem pair_split (a0 : BitVec 64) (dq : Dfrac) (x y : BitVec 32) :
    ptsTo (a0 + 0x5c#64) dq (leBytes32 x ++ leBytes32 y) ⊢
      (ptsTo (a0 + 0x5c#64) dq (leBytes32 x) ∗ ptsTo (a0 + 0x60#64) dq (leBytes32 y)) := by
  rw [pair_eq]; exact Entails.rfl

/-- Writing `x` just after the bytes `D` written from `m` on. -/
theorem set_take_drop (W D : List (BitVec 8)) (m i : Nat) (x : BitVec 8) (hi : i = m + D.length)
    (h : i < W.length) :
    (W.take m ++ D ++ W.drop i).set i x = W.take m ++ (D ++ [x]) ++ W.drop (i + 1) := by
  subst hi
  have hm : (W.take m ++ D).length = m + D.length := by simp; omega
  rw [List.set_append_right _ _ (by omega), hm, Nat.sub_self, List.drop_eq_getElem_cons h,
    List.set_cons_zero]
  simp

theorem chain1 (W : List (BitVec 8)) (m : Nat) (c : BitVec 8) (h : m + 1 ≤ W.length) :
    W.set m c = W.take m ++ runBytes c 1 ++ W.drop (m + runLen 1) := by
  rw [← set_eq W m c (by omega)]
  simp [runBytes, runLen]

theorem chain2 (W : List (BitVec 8)) (m : Nat) (c : BitVec 8) (h : m + 2 ≤ W.length) :
    (W.set m c).set (m + 1) c = W.take m ++ runBytes c 2 ++ W.drop (m + runLen 2) := by
  rw [← set_eq W m c (by omega), set_take_drop W [c] m (m + 1) c rfl (by omega)]
  simp [runBytes, runLen]

theorem chain3 (W : List (BitVec 8)) (m : Nat) (c : BitVec 8) (h : m + 3 ≤ W.length) :
    ((W.set m c).set (m + 1) c).set (m + 1 + 1) c =
      W.take m ++ runBytes c 3 ++ W.drop (m + runLen 3) := by
  rw [← set_eq W m c (by omega), set_take_drop W [c] m (m + 1) c rfl (by omega),
    set_take_drop W ([c] ++ [c]) m (m + 1 + 1) c rfl (by omega)]
  simp [runBytes, runLen]

theorem chain4 (W : List (BitVec 8)) (m len : Nat) (c : BitVec 8) (h4 : 4 ≤ len)
    (h : m + 5 ≤ W.length) :
    ((((W.set m c).set (m + 1) c).set (m + 1 + 1) c).set (m + 1 + 1 + 1) c).set (m + 1 + 1 + 1 + 1)
        (BitVec.ofNat 8 (len - 4)) =
      W.take m ++ runBytes c len ++ W.drop (m + runLen len) := by
  rw [← set_eq W m c (by omega), set_take_drop W [c] m (m + 1) c rfl (by omega),
    set_take_drop W ([c] ++ [c]) m (m + 1 + 1) c rfl (by omega),
    set_take_drop W ([c] ++ [c] ++ [c]) m (m + 1 + 1 + 1) c rfl (by omega),
    set_take_drop W ([c] ++ [c] ++ [c] ++ [c]) m (m + 1 + 1 + 1 + 1) _ rfl (by omega)]
  have h3 : ¬ len ≤ 3 := by omega
  simp [runBytes, runLen, h3]

/-! ## The blocks -/

section blocks
variable {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}

/-- Block 11 (`0x128`): the last `nblock++` of each case (`bzlib.c:226`, `230`, `235`, `244`),
then `ret`. -/
theorem b11 (a0 bp : BitVec 64) (dq : Dfrac) (m : Nat) (W : List (BitVec 8)) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + 1))) ∗
        ptsTo bp .full W ∗ Q) ⊢ post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 11 [.i64 a0] tailPost := by
  iStart as ⟨hbp, hnb, hW, hQ⟩
  wp_steps
  rw [ofNat32_succ]
  wp_ret_raw
  iApply (hpost)
  iFrame

/-- Block 9 (`0x9c`): `nblock++; block[nblock] = ch` (`bzlib.c:229-230`, `233-235`), on to 11. -/
theorem b9 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m + 1 < 2 ^ 31) (hW : m + 1 < W.length) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + 1))) ∗
        ptsTo bp .full (W.set (m + 1) (BitVec.ofNat 8 ch)) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 11 [.i64 a0] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 9
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  iStart as ⟨hbp, hnb, hW, hQ⟩
  wp_steps
  rw [sext_ofNat32 m (by omega), ofNat64_succ, trunc_ofNat64, trunc_ofNat64]
  iFocus hW at m + 1, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq W (m + 1) _ hW]
  wp_jump
  iApply (hk)
  iFrame

/-- Blocks 6 and 7 (`0x5c`, `0x6c`): `block[nblock] = ch` (`bzlib.c:226`, `229`); block 6 goes
on to 11 (`nblock++`), block 7 to 9. -/
theorem b6 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m < 2 ^ 31) (hW : m < W.length) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full (W.set m (BitVec.ofNat 8 ch)) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 11 [.i64 a0] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 6
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  iStart as ⟨hbp, hnb, hW, hQ⟩
  wp_steps
  rw [sext_ofNat32 m hm, trunc_ofNat64]
  iFocus hW at m, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq W m _ hW]
  wp_jump
  iApply (hk)
  iFrame

theorem b7 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m < 2 ^ 31) (hW : m < W.length) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full (W.set m (BitVec.ofNat 8 ch)) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 9
        [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 7
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  iStart as ⟨hbp, hnb, hW, hQ⟩
  wp_steps
  rw [sext_ofNat32 m hm, trunc_ofNat64]
  iFocus hW at m, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq W m _ hW]
  wp_jump
  iApply (hk)
  iFrame

/-- Block 8 (`0x7c`): `block[nblock] = ch; nblock++; block[nblock] = ch` (`bzlib.c:233-234`), on
to 9. -/
theorem b8 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m + 1 < 2 ^ 31) (hW : m + 1 < W.length) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + 1))) ∗
        ptsTo bp .full ((W.set m (BitVec.ofNat 8 ch)).set (m + 1) (BitVec.ofNat 8 ch)) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 9
        [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 8
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  iStart as ⟨hbp, hnb, hW, hQ⟩
  wp_steps
  rw [sext_ofNat32 m (by omega), trunc_ofNat64]
  iFocus hW at m, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq W m _ (by omega)]
  wp_steps
  rw [sext_ofNat32 m (by omega), ofNat64_succ, trunc_ofNat64]
  iFocus hback at m + 1, 1 as [hb2 hback2]
  wp_steps
  simp only [trunc8_ofNat64]
  iSpecialize hback2 with [BitVec.ofNat 8 ch] %(rfl) hb2
  rw [set_eq _ (m + 1) _ (by rw [List.length_set]; omega)]
  wp_jump
  iApply (hk)
  iFrame

/-- Block 10 (`0xb4`, the `default` case, `bzlib.c:237-245`): `inUse[state_in_len - 4] = True`,
four times `block[nblock] = ch` with `nblock++` between them, then `nblock++` and
`block[nblock] = (UChar)(state_in_len - 4)` (with `ldrb w9, [x0, #0x60]`, the low byte of
`state_in_len`), on to 11 for the last `nblock++`. -/
theorem b10 (a0 bp : BitVec 64) (dq : Dfrac) (ch len m : Nat) (U W : List (BitVec 8))
    (hlen : 4 ≤ len) (hlen' : len ≤ 255) (hU : U.length = 256)
    (hm : m + 4 < 2 ^ 31) (hW : m + 4 < W.length) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + 1 + 1 + 1 + 1))) ∗
        ptsTo bp .full (((((W.set m (BitVec.ofNat 8 ch)).set (m + 1) (BitVec.ofNat 8 ch)).set
          (m + 1 + 1) (BitVec.ofNat 8 ch)).set (m + 1 + 1 + 1) (BitVec.ofNat 8 ch)).set
          (m + 1 + 1 + 1 + 1) (BitVec.ofNat 8 (len - 4))) ∗
        (ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
          ptsTo (a0 + 0x80#64) .full (U.set (len - 4) 1#8) ∗ Q)) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 11 [.i64 a0] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full U ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 10
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 (a0 + 0x80#64), .i64 a0,
       .i64 (BitVec.ofNat 64 ch)] tailPost := by
  iStart as ⟨hbp, hlen, hnb, hU, hW, hQ⟩
  wp_steps
  rw [VDec.IR.evalBitfield_w64_sbfm_sxtw, trunc_zext, sext_ofNat32 len (by omega),
    addr_back4 _ len hlen]
  -- `inUse[state_in_len - 4] = True`
  iFocus hU at len - 4, 1 as [hu hbackU]
  wp_steps
  iSpecialize hbackU with [BitVec.truncate 8 (1#32)] %(rfl) hu
  rw [set_eq U (len - 4) _ (by omega), trunc8_one]
  -- `block[nblock] = ch`
  rw [sext_ofNat32 m (by omega), trunc_ofNat64]
  iFocus hW at m, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq W m _ (by omega)]
  -- `nblock++; block[nblock] = ch`, three times
  wp_steps
  rw [sext_ofNat32 m (by omega), ofNat64_succ, trunc_ofNat64]
  iFocus hback at m + 1, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat64]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq _ (m + 1) _ (by simp only [List.length_set]; omega)]
  wp_steps
  rw [sext_ofNat32 (m + 1) (by omega), ofNat64_succ, trunc_ofNat64]
  iFocus hback at m + 1 + 1, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat64]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq _ (m + 1 + 1) _ (by simp only [List.length_set]; omega)]
  wp_steps
  rw [sext_ofNat32 (m + 1 + 1) (by omega), ofNat64_succ, trunc_ofNat64]
  iFocus hback at m + 1 + 1 + 1, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat64]
  iSpecialize hback with [BitVec.ofNat 8 ch] %(rfl) hb
  rw [set_eq _ (m + 1 + 1 + 1) _ (by simp only [List.length_set]; omega)]
  -- `nblock++; block[nblock] = (UChar)(state_in_len - 4)`
  wp_steps
  iFocusRo hlen at 0, 1 as [hl hbackL]
  wp_steps
  iApplyWand hbackL hl as hlen
  rw [sext_ofNat32 (m + 1 + 1 + 1) (by omega), ofNat64_succ, trunc_ofNat64, take1_leBytes32,
    byte0_zext len (by omega), ofNat32_sub4 len hlen (by omega)]
  iFocus hback at m + 1 + 1 + 1 + 1, 1 as [hb hback]
  wp_steps
  simp only [trunc8_ofNat32]
  iSpecialize hback with [BitVec.ofNat 8 (len - 4)] %(rfl) hb
  rw [set_eq _ (m + 1 + 1 + 1 + 1) _ (by simp only [List.length_set]; omega)]
  wp_jump
  iApply (hk)
  iFrame

/-- Block 5 (`0x54`): `cmp w9, #1; b.ne` — `case 1` (block 6) or `default` (block 10). -/
theorem b5 (a0 x8 : BitVec 64) (len : Nat) (hlen : len < 2 ^ 31) (P : SepProp)
    (h1 : len = 1 → P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 6
      [.i64 a0, .i64 x8] tailPost)
    (hn1 : len ≠ 1 → P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 10
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 (a0 + 0x80#64), .i64 a0, .i64 x8]
      tailPost) :
    P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 5
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 (a0 + 0x80#64), .i64 a0, .i64 x8]
      tailPost := by
  iStart as hP
  wp_steps
  rw [trunc_zext]
  wp_branch hbr
  · have h : len ≠ 1 := by
      simp only [AtomSep.conditionHolds_NE_subPState] at hbr
      intro h; subst h; simp at hbr
    iApply (hn1 h)
    iFrame
  · have h : len = 1 := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr
      exact (ofNat32_eq_iff len 1 (by omega) (by omega)).mp hbr
    iApply (h1 h)
    iFrame

/-- Block 4 (`0x4c`): `cmp w9, #2; b.eq` — `case 2` (block 7) or block 5. -/
theorem b4 (a0 x8 : BitVec 64) (len : Nat) (hlen : len < 2 ^ 31) (P : SepProp)
    (h2 : len = 2 → P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 7
      [.i64 a0, .i64 x8] tailPost)
    (hn2 : len ≠ 2 → P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 5
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 (a0 + 0x80#64), .i64 a0, .i64 x8]
      tailPost) :
    P ⊢ wpBlock onExit cfg add_pair_to_blockIR allocaBase post 4
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 a0, .i64 x8, .i64 (a0 + 0x80#64)]
      tailPost := by
  iStart as hP
  wp_steps
  rw [trunc_zext]
  wp_branch hbr
  · have h : len = 2 := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr
      exact (ofNat32_eq_iff len 2 (by omega) (by omega)).mp hbr
    iApply (h2 h)
    iFrame
  · have h : len ≠ 2 := by
      simp only [AtomSep.conditionHolds_EQ_subPState] at hbr
      intro h; subst h; simp at hbr
    iApply (hn2 h)
    iFrame

/-- Block 3 (`0x38`): `inUse[state_in_ch] = True` (`bzlib.c:223`), then `cmp w9, #3; b.eq` —
`case 3` (block 8) or block 4. -/
theorem b3 (a0 bp : BitVec 64) (dq : Dfrac) (ch len m : Nat) (hch : ch < 256) (hlen : len < 2 ^ 31)
    (U W : List (BitVec 8)) (hU : U.length = 256) (Q : SepProp)
    (h3 : len = 3 → (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full (U.set ch 1#8) ∗ ptsTo bp .full W ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 8
        [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost)
    (hn3 : len ≠ 3 → (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full (U.set ch 1#8) ∗ ptsTo bp .full W ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 4
        [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 a0, .i64 (BitVec.ofNat 64 ch),
         .i64 (a0 + 0x80#64)] tailPost) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full U ∗ ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 3
      [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)),
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch))] tailPost := by
  iStart as ⟨hbp, hlen, hnb, hU, hW, hQ⟩
  wp_steps
  rw [zext_ofNat32 ch (by omega)]
  iFocus hU at ch, 1 as [hu hback]
  wp_steps
  iSpecialize hback with [BitVec.truncate 8 (1#32)] %(rfl) hu
  rw [set_eq U ch _ (by omega), trunc8_one, trunc_zext]
  wp_branch hbr
  · have h : len = 3 := by
      simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at hbr
      exact (ofNat32_eq_iff len 3 (by omega) (by omega)).mp hbr
    iApply (h3 h)
    iFrame
  · have h : len ≠ 3 := by
      simp only [AtomSep.conditionHolds_EQ_subPState] at hbr
      intro h; subst h; simp at hbr
    iApply (hn3 h)
    iFrame

/-- One pass of the CRC loop (block 2, `0x20`; `bzlib.c:220-222`), the `i`-th of `len`:
`crc = BZ2_crc32Table[ch ^ (crc >> 24)] ^ (crc << 8)` (`BZ_UPDATE_CRC`,
`bzlib_private.h:167-172`), stored to `s->blockCRC` at every pass (clang keeps `crc` in `w11`
but must store it before the next table load, which might alias it in C); loop again while the
count `w13` is not zero. -/
theorem crc_loop (a0 tbl : BitVec 64) (T : List (BitVec 32)) (hT : T.length = 256) (dqT : Dfrac)
    (ch len : Nat) (hch : ch < 256) (hlen : len < 2 ^ 31) (crc : BitVec 32) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x288#64) .full (leBytes32 (crcRun T (BitVec.ofNat 32 ch) len crc)) ∗
        ptsTo tbl dqT (wordsBytes T) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 3
        [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)),
         .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch))] tailPost) :
    ∀ j i, i + j + 1 = len →
    (ptsTo (a0 + 0x288#64) .full (leBytes32 (crcRun T (BitVec.ofNat 32 ch) i crc)) ∗
        ptsTo tbl dqT (wordsBytes T) ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 2
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch)),
       .i64 (BitVec.zeroExtend 64 (crcRun T (BitVec.ofNat 32 ch) i crc)),
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 (len - i))), .i64 tbl, .i64 a0,
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)),
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch))] tailPost := by
  intro j
  induction j with
  | zero =>
    intro i hi
    iStart as ⟨hc, ht, hQ⟩
    wp_steps
    simp only [trunc_zext]
    have hidx := idx_lt ch hch (crcRun T (BitVec.ofNat 32 ch) i crc)
    rw [addr_idx tbl _ hidx]
    iFocusRo ht at 4 * (BitVec.ofNat 32 ch ^^^ crcRun T (BitVec.ofNat 32 ch) i crc >>> 24).toNat, 4
      as [he hback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_getD T _ (by omega)]
    wp_steps
    iApplyWand hback he as ht
    simp only [trunc_zext]
    rw [show T[(BitVec.ofNat 32 ch ^^^
          crcRun T (BitVec.ofNat 32 ch) i crc >>> 24).toNat]?.getD 0 ^^^
        crcRun T (BitVec.ofNat 32 ch) i crc <<< 8 =
        crcRun T (BitVec.ofNat 32 ch) (i + 1) crc from rfl]
    wp_branch hbr
    · exfalso
      simp only [AtomSep.conditionHolds_NE_subPState] at hbr
      have : len - i = 1 := by omega
      rw [this] at hbr
      simp at hbr
    · have : i + 1 = len := by omega
      rw [this] at *
      iApply (hk)
      iFrame
  | succ j ih =>
    intro i hi
    iStart as ⟨hc, ht, hQ⟩
    wp_steps
    simp only [trunc_zext]
    have hidx := idx_lt ch hch (crcRun T (BitVec.ofNat 32 ch) i crc)
    rw [addr_idx tbl _ hidx]
    iFocusRo ht at 4 * (BitVec.ofNat 32 ch ^^^ crcRun T (BitVec.ofNat 32 ch) i crc >>> 24).toNat, 4
      as [he hback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_getD T _ (by omega)]
    wp_steps
    iApplyWand hback he as ht
    simp only [trunc_zext]
    rw [show T[(BitVec.ofNat 32 ch ^^^
          crcRun T (BitVec.ofNat 32 ch) i crc >>> 24).toNat]?.getD 0 ^^^
        crcRun T (BitVec.ofNat 32 ch) i crc <<< 8 =
        crcRun T (BitVec.ofNat 32 ch) (i + 1) crc from rfl]
    wp_branch hbr
    · rw [ofNat32_pred (len - i) (by omega), show len - i - 1 = len - (i + 1) by omega]
      iApply (ih (i + 1) (by omega))
      iFrame
    · exfalso
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hbr
      have := (ofNat32_eq_iff (len - i) 1 (by omega) (by omega)).mp hbr
      omega

/-- Block 1 (`0xc`): load `s->blockCRC` (`w11`), `ch = state_in_ch & 0xff` (`w10`), the table's
address (`adrp`/`add`, `x12`) and the count (`w13 = state_in_len`); on to the loop. -/
theorem b1 (a0 tbl : BitVec 64) (hsym : cfg.symAddr 0 = tbl) (ch len : Nat) (hch : ch < 256)
    (crc : BitVec 32) (Q : SepProp)
    (hk : (ptsTo (a0 + 0x288#64) .full (leBytes32 crc) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 2
        [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch)), .i64 (BitVec.zeroExtend 64 crc),
         .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 tbl, .i64 a0,
         .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)),
         .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch))] tailPost) :
    (ptsTo (a0 + 0x288#64) .full (leBytes32 crc) ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 1
      [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch)),
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len))] tailPost := by
  iStart as ⟨hc, hQ⟩
  wp_steps
  simp only [trunc_zext, and_ff ch hch, hsym]
  wp_jump
  iApply (hk)
  iFrame

/-- Block 0 (`0x0`): `ldp w8, w9, [x0, #0x5c]` loads `state_in_ch` and `state_in_len` (one 8-byte
load in LowIR, so the two fields are joined for it); `cmp w9, #1; b.lt` skips the CRC loop when
`state_in_len < 1`, which `1 ≤ len` rules out. -/
theorem b0 (a0 : BitVec 64) (dq : Dfrac) (ch len : Nat) (hlen1 : 1 ≤ len) (hlen : len < 2 ^ 31)
    (Q : SepProp)
    (hk : (ptsTo (a0 + 0x5c#64) dq (leBytes32 (BitVec.ofNat 32 ch)) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗ Q) ⊢
      wpBlock onExit cfg add_pair_to_blockIR allocaBase post 1
        [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch)),
         .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len))] tailPost) :
    (ptsTo (a0 + 0x5c#64) dq (leBytes32 (BitVec.ofNat 32 ch)) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 0 [.i64 a0] tailPost := by
  iStart as ⟨hc, hl, hQ⟩
  iDestruct (pair_join a0 dq (BitVec.ofNat 32 ch) (BitVec.ofNat 32 len)) with [hc hl] as hcl
  wp_steps
  simp only [word64_pair, trunc_append, trunc_append_shift]
  iDestruct (pair_split a0 dq (BitVec.ofNat 32 ch) (BitVec.ofNat 32 len)) with [hcl] as [hc hl]
  wp_branch hbr
  · exfalso
    simp only [AtomSep.conditionHolds_LT_subPState] at hbr
    rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      slt_ofNat32 len 1 (by omega) (by omega)] at hbr
    simp at hbr
    omega
  · iApply (hk)
    iFrame

/-- `case 1` (`bzlib.c:225-227`): blocks 6 and 11. -/
theorem case1 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m + 1 < 2 ^ 31) (hW : m + 1 ≤ W.length) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + runLen 1))) ∗
        ptsTo bp .full (W.take m ++ runBytes (BitVec.ofNat 8 ch) 1 ++ W.drop (m + runLen 1)) ∗ Q) ⊢
      post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 6
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  rw [← chain1 W m _ hW, show m + runLen 1 = m + 1 by simp [runLen]] at hpost
  exact b6 a0 bp dq ch m W (by omega) (by omega) Q (b11 a0 bp dq m _ Q hpost)

/-- `case 2` (`bzlib.c:228-231`): blocks 7, 9 and 11. -/
theorem case2 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m + 2 < 2 ^ 31) (hW : m + 2 ≤ W.length) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + runLen 2))) ∗
        ptsTo bp .full (W.take m ++ runBytes (BitVec.ofNat 8 ch) 2 ++ W.drop (m + runLen 2)) ∗ Q) ⊢
      post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 7
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  rw [← chain2 W m _ hW, show m + runLen 2 = m + 1 + 1 by simp [runLen]] at hpost
  exact b7 a0 bp dq ch m W (by omega) (by omega) Q
    (b9 a0 bp dq ch m _ (by omega) (by simp; omega) Q (b11 a0 bp dq (m + 1) _ Q hpost))

/-- `case 3` (`bzlib.c:232-236`): blocks 8, 9 and 11. -/
theorem case3 (a0 bp : BitVec 64) (dq : Dfrac) (ch m : Nat) (W : List (BitVec 8))
    (hm : m + 3 < 2 ^ 31) (hW : m + 3 ≤ W.length) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + runLen 3))) ∗
        ptsTo bp .full (W.take m ++ runBytes (BitVec.ofNat 8 ch) 3 ++ W.drop (m + runLen 3)) ∗ Q) ⊢
      post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 8
      [.i64 a0, .i64 (BitVec.ofNat 64 ch)] tailPost := by
  rw [← chain3 W m _ hW, show m + runLen 3 = m + 1 + 1 + 1 by simp [runLen]] at hpost
  exact b8 a0 bp dq ch m W (by omega) (by omega) Q
    (b9 a0 bp dq ch (m + 1) _ (by omega) (by simp; omega) Q (b11 a0 bp dq (m + 1 + 1) _ Q hpost))

/-- `default` (`bzlib.c:237-245`): blocks 10 and 11. Here `U` is `inUse` after
`inUse[state_in_ch] = True`. -/
theorem case4 (a0 bp : BitVec 64) (dq : Dfrac) (ch len m : Nat) (U W : List (BitVec 8))
    (hlen : 4 ≤ len) (hlen' : len ≤ 255) (hU : U.length = 256)
    (hm : m + 5 < 2 ^ 31) (hW : m + 5 ≤ W.length) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + runLen len))) ∗
        ptsTo bp .full (W.take m ++ runBytes (BitVec.ofNat 8 ch) len ++ W.drop (m + runLen len)) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x80#64) .full (U.set (len - 4) 1#8) ∗ Q) ⊢ post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full U ∗ ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 10
      [.i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)), .i64 (a0 + 0x80#64), .i64 a0,
       .i64 (BitVec.ofNat 64 ch)] tailPost := by
  have h3 : ¬ len ≤ 3 := by omega
  rw [← chain4 W m len _ hlen hW, show m + runLen len = m + 1 + 1 + 1 + 1 + 1 by
    simp [runLen, h3]] at hpost
  exact b10 a0 bp dq ch len m U W hlen hlen' hU (by omega) (by omega) Q
    (b11 a0 bp dq (m + 1 + 1 + 1 + 1) _ _ hpost)

/-- From block 3 on (`bzlib.c:223-246`): `inUse[state_in_ch] = True` and the `switch`. -/
theorem from3 (a0 bp : BitVec 64) (dq : Dfrac) (ch len m : Nat) (U W : List (BitVec 8))
    (hch : ch < 256) (hlen1 : 1 ≤ len) (hlen : len ≤ 255) (hU : U.length = 256)
    (hm : m + runLen len < 2 ^ 31) (hW : m + runLen len ≤ W.length) (Q : SepProp)
    (hpost : (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 (m + runLen len))) ∗
        ptsTo (a0 + 0x80#64) .full (useBytes U ch len) ∗
        ptsTo bp .full (W.take m ++ runBytes (BitVec.ofNat 8 ch) len ++ W.drop (m + runLen len)) ∗
        Q) ⊢ post []) :
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
        ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
        ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 m)) ∗
        ptsTo (a0 + 0x80#64) .full U ∗ ptsTo bp .full W ∗ Q) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 3
      [.i64 a0, .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 len)),
       .i64 (BitVec.zeroExtend 64 (BitVec.ofNat 32 ch))] tailPost := by
  apply b3 a0 bp dq ch len m hch (by omega) U W hU Q
  · intro h3
    subst h3
    have hu : useBytes U ch 3 = U.set ch 1#8 := by simp [useBytes]
    rw [hu] at hpost
    have hrl : runLen 3 = 3 := by simp [runLen]
    refine Entails.trans ?_ (case3 a0 bp dq ch m W (by omega) (by omega)
      (ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 3)) ∗
        ptsTo (a0 + 0x80#64) .full (U.set ch 1#8) ∗ Q) ?_)
    · iStart as ⟨hbp, hlen, hnb, hU, hW, hQ⟩
      iFrame
    · iStart as ⟨hbp, hnb, hW, hlen, hU, hQ⟩
      iApply (hpost)
      iFrame
  · intro hn3
    apply b4 a0 (BitVec.ofNat 64 ch) len (by omega)
    · intro h2
      subst h2
      have hu : useBytes U ch 2 = U.set ch 1#8 := by simp [useBytes]
      rw [hu] at hpost
      have hrl : runLen 2 = 2 := by simp [runLen]
      refine Entails.trans ?_ (case2 a0 bp dq ch m W (by omega) (by omega)
        (ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 2)) ∗
          ptsTo (a0 + 0x80#64) .full (U.set ch 1#8) ∗ Q) ?_)
      · iStart as ⟨hbp, hlen, hnb, hU, hW, hQ⟩
        iFrame
      · iStart as ⟨hbp, hnb, hW, hlen, hU, hQ⟩
        iApply (hpost)
        iFrame
    · intro hn2
      apply b5 a0 (BitVec.ofNat 64 ch) len (by omega)
      · intro h1
        subst h1
        have hu : useBytes U ch 1 = U.set ch 1#8 := by simp [useBytes]
        rw [hu] at hpost
        have hrl : runLen 1 = 1 := by simp [runLen]
        refine Entails.trans ?_ (case1 a0 bp dq ch m W (by omega) (by omega)
          (ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 1)) ∗
            ptsTo (a0 + 0x80#64) .full (U.set ch 1#8) ∗ Q) ?_)
        · iStart as ⟨hbp, hlen, hnb, hU, hW, hQ⟩
          iFrame
        · iStart as ⟨hbp, hnb, hW, hlen, hU, hQ⟩
          iApply (hpost)
          iFrame
      · intro hn1
        have h4 : 4 ≤ len := by omega
        have h3 : ¬ len ≤ 3 := by omega
        have hu : useBytes U ch len = (U.set ch 1#8).set (len - 4) 1#8 := by
          simp [useBytes, h3]
        rw [hu] at hpost
        have hrl : runLen len = 5 := by simp [runLen, h3]
        apply case4 a0 bp dq ch len m (U.set ch 1#8) W h4 hlen (by simp [hU]) (by omega)
          (by omega) Q
        iStart as ⟨hbp, hnb, hW, hlen, hU, hQ⟩
        iApply (hpost)
        iFrame

end blocks

theorem cfg_sym (pl : LinkPlacement) :
    (CallCfg.ofFn pl add_pair_to_blockMachCFG add_pair_to_blockHints 0 .sysv).symAddr 0 =
      pl.symAddr "BZ2_crc32Table" := by
  simp [CallCfg.ofFn, symAddrOfSigs, add_pair_to_blockMachCFG, LinkPlacement.targetBase]

theorem buf_final (B R X : List (BitVec 8)) (k : Nat) :
    (B ++ R).take B.length ++ X ++ (B ++ R).drop (B.length + k) = B ++ X ++ R.drop k := by
  simp [List.drop_append]

theorem crcRun_zero (T : List (BitVec 32)) (chw crc : BitVec 32) : crcRun T chw 0 crc = crc := rfl

/-- The whole function from block 0, for every `post` the final state entails. -/
theorem whole {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 bp tbl : BitVec 64) (hsym : cfg.symAddr 0 = tbl) (T : List (BitVec 32)) (ch len : Nat)
    (B R U : List (BitVec 8)) (crc : BitVec 32) (dq dqT : Dfrac) (hT : T.length = 256)
    (hch : ch < 256) (hlen1 : 1 ≤ len) (hlen : len ≤ 255) (hU : U.length = 256)
    (hm : B.length + runLen len < 2 ^ 31) (hR : runLen len ≤ R.length)
    (hpost : (modelFields a0 bp (BitVec.ofNat 32 ch) (BitVec.ofNat 32 len) (B.length + runLen len)
        (useBytes U ch len) (crcRun T (BitVec.ofNat 32 ch) len crc) dq ∗
      ptsTo bp .full (B ++ runBytes (BitVec.ofNat 8 ch) len ++ R.drop (runLen len)) ∗
      ptsTo tbl dqT (wordsBytes T)) ⊢ post []) :
    (modelFields a0 bp (BitVec.ofNat 32 ch) (BitVec.ofNat 32 len) B.length U crc dq ∗
      ptsTo bp .full (B ++ R) ∗ ptsTo tbl dqT (wordsBytes T)) ⊢
    wpBlock onExit cfg add_pair_to_blockIR allocaBase post 0 [.i64 a0] tailPost := by
  have hW : B.length + runLen len ≤ (B ++ R).length := by simp; omega
  have k3 := from3 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 bp dq ch len B.length U (B ++ R) hch hlen1 hlen hU hm hW
    (ptsTo (a0 + 0x5c#64) dq (leBytes32 (BitVec.ofNat 32 ch)) ∗
      ptsTo (a0 + 0x288#64) .full (leBytes32 (crcRun T (BitVec.ofNat 32 ch) len crc)) ∗
      ptsTo tbl dqT (wordsBytes T))
    (by
      rw [buf_final]
      iStart as ⟨hbp, hlen, hnb, hU, hW, hch, hcrc, hT⟩
      iApply (hpost)
      unfold modelFields
      iFrame)
  have k2 := crc_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 tbl T hT dqT ch len hch (by omega) crc
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
      ptsTo (a0 + 0x5c#64) dq (leBytes32 (BitVec.ofNat 32 ch)) ∗
      ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
      ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 B.length)) ∗
      ptsTo (a0 + 0x80#64) .full U ∗ ptsTo bp .full (B ++ R))
    (by
      iStart as ⟨hcrc, hT, hbp, hch, hlen, hnb, hU, hW⟩
      iApply (k3)
      iFrame)
    (len - 1) 0 (by omega)
  rw [crcRun_zero, Nat.sub_zero] at k2
  have k1 := b1 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 tbl hsym ch len hch crc
    (ptsTo tbl dqT (wordsBytes T) ∗
      ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
      ptsTo (a0 + 0x5c#64) dq (leBytes32 (BitVec.ofNat 32 ch)) ∗
      ptsTo (a0 + 0x60#64) dq (leBytes32 (BitVec.ofNat 32 len)) ∗
      ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 B.length)) ∗
      ptsTo (a0 + 0x80#64) .full U ∗ ptsTo bp .full (B ++ R)) k2
  have k0 := b0 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 dq ch len hlen1 (by omega)
    (ptsTo (a0 + 0x40#64) dq (leBytes64 bp) ∗
      ptsTo (a0 + 0x6c#64) .full (leBytes32 (BitVec.ofNat 32 B.length)) ∗
      ptsTo (a0 + 0x80#64) .full U ∗ ptsTo (a0 + 0x288#64) .full (leBytes32 crc) ∗
      ptsTo bp .full (B ++ R) ∗ ptsTo tbl dqT (wordsBytes T))
    (by
      iStart as ⟨hch, hlen, hbp, hnb, hU, hcrc, hW, hT⟩
      iApply (k1)
      iFrame)
  unfold modelFields
  iStart as ⟨⟨hbp, hch, hlen, hnb, hU, hcrc⟩, hW, hT⟩
  iApply (k0)
  iFrame

/-- The whole function over its blocks: `FnV2Ok` for `modelSpec` with the values the C code
leaves, at any placement `pl` (the table at `pl.symAddr "BZ2_crc32Table"`, `cfg_sym`). -/
theorem add_pair_to_block_fnV2Ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bp : BitVec 64)
    (T : List (BitVec 32)) (ch len : Nat) (B R U : List (BitVec 8)) (crc : BitVec 32)
    (dq dqT : Dfrac) (hT : T.length = 256) (hch : ch < 256) (hlen1 : 1 ≤ len) (hlen : len ≤ 255)
    (hU : U.length = 256) (hm : B.length + runLen len < 2 ^ 31) (hR : runLen len ≤ R.length) :
    FnV2Ok onExit (CallCfg.ofFn pl add_pair_to_blockMachCFG add_pair_to_blockHints 0 .sysv)
      (CodeAtomLoaded add_pair_to_blockAtom pl) add_pair_to_blockIR
      (modelSpec (pl.symAddr "BZ2_crc32Table") bp (wordsBytes T) (BitVec.ofNat 32 ch)
        (BitVec.ofNat 32 len) B.length U crc (B ++ R) (B.length + runLen len) (useBytes U ch len)
        (crcRun T (BitVec.ofNat 32 ch) len crc)
        (B ++ runBytes (BitVec.ofNat 8 ch) len ++ R.drop (runLen len)) dq dqT) := by
  unfold modelSpec
  v2_start as [#hctx [hf [hW hT]]]
  iApply (whole a0 bp (pl.symAddr "BZ2_crc32Table") (cfg_sym pl) T ch len B R U crc dq dqT hT hch
    hlen1 hlen hU hm hR (by iStart as ⟨hf, hW, hT⟩; iFrame))
  iFrame

/-- **The machine code of `add_pair_to_block` meets `modelSpec`.** Called by AAPCS64 at any
placement, with `state_in_ch = ch < 256`, `state_in_len = len` in `1 ..= 255`, `nblock = B.length`,
256 bytes of `inUse`, the block buffer `B ++ R` with room for the run's bytes
(`runLen len ≤ R.length`, `B.length + runLen len < 2 ^ 31`) and 256 words `T` at
`BZ2_crc32Table`, it returns, with `nblock = B.length + runLen len`, `inUse = useBytes U ch len`,
`blockCRC = crcRun T ch len crc` and the buffer `B ++ runBytes ch len ++ R.drop (runLen len)`. -/
theorem add_pair_to_block_model (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (bp : BitVec 64) (T : List (BitVec 32)) (ch len : Nat) (B R U : List (BitVec 8))
    (crc : BitVec 32) (dq dqT : Dfrac) (hT : T.length = 256) (hch : ch < 256) (hlen1 : 1 ≤ len)
    (hlen : len ≤ 255) (hU : U.length = 256) (hm : B.length + runLen len < 2 ^ 31)
    (hR : runLen len ≤ R.length) :
    AbiCallOk onExit (pl.atomAddr add_pair_to_blockAtom.id)
      (CodeAtomLoaded add_pair_to_blockAtom pl)
      (modelSpec (pl.symAddr "BZ2_crc32Table") bp (wordsBytes T) (BitVec.ofNat 32 ch)
        (BitVec.ofNat 32 len) B.length U crc (B ++ R) (B.length + runLen len) (useBytes U ch len)
        (crcRun T (BitVec.ofNat 32 ch) len crc)
        (B ++ runBytes (BitVec.ofNat 8 ch) len ++ R.drop (runLen len)) dq dqT).toAbiSpec :=
  liftFn_abiCallOk_decompiled_noCallRelocs add_pair_to_blockAtom add_pair_to_blockMachCFG
    add_pair_to_blockHints add_pair_to_blockIR _ Entails.rfl add_pair_to_block_decompiled
    (add_pair_to_block_fnV2Ok onExit pl bp T ch len B R U crc dq dqT hT hch hlen1 hlen hU hm hR)
    (hchkSpec := by dsimp only [modelSpec, CallSpec.fn1_void]; decide)

end Bzip2ProofLib.Fn.add_pair_to_block
