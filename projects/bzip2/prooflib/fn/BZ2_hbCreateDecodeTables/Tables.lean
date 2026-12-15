module

public import fn.BZ2_hbCreateDecodeTables.Model
public import fn.BZ2_hbCreateDecodeTables.Tail
public import Bzip2ProofLib.Atoms.Huffman
public import ProofLib.VDec.V2
public import fn.BZ2_hbCreateDecodeTables.Decomp
import fn.BZ2_hbCreateDecodeTables.Arith
import fn.BZ2_hbCreateDecodeTables.Mem
import ProofLib.IPM

/-!
# `BZ2_hbCreateDecodeTables` block 13: `huffman.c:188-190`, then blocks 14 to 19

Block 13 (`0x11c`..`0x1b4`) receives `base[1..20]` in registers (`w22`, `w23`, `w21`, `w20`, `w19`,
`w7`, `w6`, `w3`, `w2`, `w18`, ..., `w8`, loaded by block 4 or zero from block 12), forms the prefix
sums of `huffman.c:188` in registers and stores them in pairs from `base + 4`, loads
`base[21..22]` (`ldp w10, w11, [x1, #0x54]`), stores their sums, and zeroes `limit` with four
stores of `q0 = 0` (`huffman.c:190`; `Mem.lean`). clang does not read `base[0]`: no length is `-1`,
so `huffman.c:186` never increments it and it is still 0 (`hC0`). `cmp w4, w5; b.gt` then skips
the loop of `huffman.c:193-197` when `minLen > maxLen`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

set_option maxHeartbeats 8000000 in
/-- Block 13 and the rest of the function, from the counts `C` (`base` after `huffman.c:186`) and
`base[1..20]` in registers: `limit` ends as `limitOf C minLen maxLen`, `base` as
`baseOf C minLen maxLen`. -/
theorem from13 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21)
    (C : Array Int) (hC : C.size = 23) (hC0 : C[0]! = 0)
    (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 : BitVec 64)
    (hr1 : r1.setWidth 32 = BitVec.ofInt 32 C[1]!)
    (hr2 : r2.setWidth 32 = BitVec.ofInt 32 C[2]!)
    (hr3 : r3.setWidth 32 = BitVec.ofInt 32 C[3]!)
    (hr4 : r4.setWidth 32 = BitVec.ofInt 32 C[4]!)
    (hr5 : r5.setWidth 32 = BitVec.ofInt 32 C[5]!)
    (hr6 : r6.setWidth 32 = BitVec.ofInt 32 C[6]!)
    (hr7 : r7.setWidth 32 = BitVec.ofInt 32 C[7]!)
    (hr8 : r8.setWidth 32 = BitVec.ofInt 32 C[8]!)
    (hr9 : r9.setWidth 32 = BitVec.ofInt 32 C[9]!)
    (hr10 : r10.setWidth 32 = BitVec.ofInt 32 C[10]!)
    (hr11 : r11.setWidth 32 = BitVec.ofInt 32 C[11]!)
    (hr12 : r12.setWidth 32 = BitVec.ofInt 32 C[12]!)
    (hr13 : r13.setWidth 32 = BitVec.ofInt 32 C[13]!)
    (hr14 : r14.setWidth 32 = BitVec.ofInt 32 C[14]!)
    (hr15 : r15.setWidth 32 = BitVec.ofInt 32 C[15]!)
    (hr16 : r16.setWidth 32 = BitVec.ofInt 32 C[16]!)
    (hr17 : r17.setWidth 32 = BitVec.ofInt 32 C[17]!)
    (hr18 : r18.setWidth 32 = BitVec.ofInt 32 C[18]!)
    (hr19 : r19.setWidth 32 = BitVec.ofInt 32 C[19]!)
    (hr20 : r20.setWidth 32 = BitVec.ofInt 32 C[20]!)
    (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes (limitOf C mn mx)) ∗
        ptsTo a1 .full (intBytes (baseOf C mn mx)) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsToUninit a0 92 ∗ ptsTo a1 .full (intBytes C) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 13
          [.i64 r2, .i64 r1, .i64 a4, .i64 a5, .i64 r3, .i64 a1, .i64 r4, .i64 r5, .i64
           r6, .i64 r7, .i64 r8, .i64 r9, .i64 r10, .i64 r11, .i64 r12, .i64 r13, .i64
           r14, .i64 r15, .i64 r16, .i64 r17, .i64 r18, .i64 r19, .i64 r20, .i64 a0,
           .v128 0#128] tailPost := by
  have hP := prefixFold_size C hC
  have e0 : BitVec.ofInt 32 (prefixFold C)[0]! = BitVec.ofInt 32 C[0]! := by
    rw [prefixFold_zero C hC]
  have e1 : BitVec.ofInt 32 (prefixFold C)[1]! = BitVec.ofInt 32 C[1]! := by
    simp only [prefixFold_succ C hC 1 (by omega) (by omega), Nat.reduceSub, prefixFold_zero C hC,
      hC0, Int.add_zero]
  have e2 : BitVec.ofInt 32 (prefixFold C)[2]! =
      BitVec.ofInt 32 C[2]! + BitVec.ofInt 32 (prefixFold C)[1]! := by
    simp only [prefixFold_succ C hC 2 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e3 : BitVec.ofInt 32 (prefixFold C)[3]! =
      BitVec.ofInt 32 C[3]! + BitVec.ofInt 32 (prefixFold C)[2]! := by
    simp only [prefixFold_succ C hC 3 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e4 : BitVec.ofInt 32 (prefixFold C)[4]! =
      BitVec.ofInt 32 C[4]! + BitVec.ofInt 32 (prefixFold C)[3]! := by
    simp only [prefixFold_succ C hC 4 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e5 : BitVec.ofInt 32 (prefixFold C)[5]! =
      BitVec.ofInt 32 C[5]! + BitVec.ofInt 32 (prefixFold C)[4]! := by
    simp only [prefixFold_succ C hC 5 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e6 : BitVec.ofInt 32 (prefixFold C)[6]! =
      BitVec.ofInt 32 C[6]! + BitVec.ofInt 32 (prefixFold C)[5]! := by
    simp only [prefixFold_succ C hC 6 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e7 : BitVec.ofInt 32 (prefixFold C)[7]! =
      BitVec.ofInt 32 C[7]! + BitVec.ofInt 32 (prefixFold C)[6]! := by
    simp only [prefixFold_succ C hC 7 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e8 : BitVec.ofInt 32 (prefixFold C)[8]! =
      BitVec.ofInt 32 C[8]! + BitVec.ofInt 32 (prefixFold C)[7]! := by
    simp only [prefixFold_succ C hC 8 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e9 : BitVec.ofInt 32 (prefixFold C)[9]! =
      BitVec.ofInt 32 C[9]! + BitVec.ofInt 32 (prefixFold C)[8]! := by
    simp only [prefixFold_succ C hC 9 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e10 : BitVec.ofInt 32 (prefixFold C)[10]! =
      BitVec.ofInt 32 C[10]! + BitVec.ofInt 32 (prefixFold C)[9]! := by
    simp only [prefixFold_succ C hC 10 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e11 : BitVec.ofInt 32 (prefixFold C)[11]! =
      BitVec.ofInt 32 C[11]! + BitVec.ofInt 32 (prefixFold C)[10]! := by
    simp only [prefixFold_succ C hC 11 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e12 : BitVec.ofInt 32 (prefixFold C)[12]! =
      BitVec.ofInt 32 C[12]! + BitVec.ofInt 32 (prefixFold C)[11]! := by
    simp only [prefixFold_succ C hC 12 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e13 : BitVec.ofInt 32 (prefixFold C)[13]! =
      BitVec.ofInt 32 C[13]! + BitVec.ofInt 32 (prefixFold C)[12]! := by
    simp only [prefixFold_succ C hC 13 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e14 : BitVec.ofInt 32 (prefixFold C)[14]! =
      BitVec.ofInt 32 C[14]! + BitVec.ofInt 32 (prefixFold C)[13]! := by
    simp only [prefixFold_succ C hC 14 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e15 : BitVec.ofInt 32 (prefixFold C)[15]! =
      BitVec.ofInt 32 C[15]! + BitVec.ofInt 32 (prefixFold C)[14]! := by
    simp only [prefixFold_succ C hC 15 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e16 : BitVec.ofInt 32 (prefixFold C)[16]! =
      BitVec.ofInt 32 C[16]! + BitVec.ofInt 32 (prefixFold C)[15]! := by
    simp only [prefixFold_succ C hC 16 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e17 : BitVec.ofInt 32 (prefixFold C)[17]! =
      BitVec.ofInt 32 C[17]! + BitVec.ofInt 32 (prefixFold C)[16]! := by
    simp only [prefixFold_succ C hC 17 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e18 : BitVec.ofInt 32 (prefixFold C)[18]! =
      BitVec.ofInt 32 C[18]! + BitVec.ofInt 32 (prefixFold C)[17]! := by
    simp only [prefixFold_succ C hC 18 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e19 : BitVec.ofInt 32 (prefixFold C)[19]! =
      BitVec.ofInt 32 C[19]! + BitVec.ofInt 32 (prefixFold C)[18]! := by
    simp only [prefixFold_succ C hC 19 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e20 : BitVec.ofInt 32 (prefixFold C)[20]! =
      BitVec.ofInt 32 C[20]! + BitVec.ofInt 32 (prefixFold C)[19]! := by
    simp only [prefixFold_succ C hC 20 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e21 : BitVec.ofInt 32 (prefixFold C)[21]! =
      BitVec.ofInt 32 C[21]! + BitVec.ofInt 32 (prefixFold C)[20]! := by
    simp only [prefixFold_succ C hC 21 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  have e22 : BitVec.ofInt 32 (prefixFold C)[22]! =
      BitVec.ofInt 32 C[22]! + BitVec.ofInt 32 (prefixFold C)[21]! := by
    simp only [prefixFold_succ C hC 22 (by omega) (by omega), Nat.reduceSub, BitVec.ofInt_add]
  rw [ptsTo_intBytes23 a1 C hC]
  iStart as ⟨hlim, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, hR⟩
  wp_steps
  iMod (limit_mid a0) with [hlim_pre_suf hlim] as ⟨hu, hz⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, h4, h5,
    word64_pair, trunc_append, trunc_append_shift, leBytes64_pair]
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11, ← e12, ← e13, ← e14, ← e15, ← e16, ← e17, ← e18, ← e19, ← e20, ← e21, ← e22]
  have hmerge := sepConj_mono (limit_merge a0)
    (sepConj_mono_left R (Entails.of_eq (ptsTo_intBytes23 a1 (prefixFold C) hP).symm))
  wp_branch hbr
  · -- `minLen > maxLen`: no length, `limit` stays zero
    have hgt : mx < mn := by
      simp only [AtomSep.conditionHolds_GT_subPState] at hbr
      rw [slt_ofNat32 mx mn (by omega) hmn] at hbr
      simpa using hbr
    have hL : limitOf C mn mx = Array.replicate 23 0 := by
      simp only [limitOf, show mx + 1 - mn = 0 by omega]; rfl
    simp only [baseOf] at hk
    rw [hL] at hk
    have h16 := from16 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx (Array.replicate 23 0)
      (prefixFold C) (by simp) hP R hk
    iApply (Entails.trans hmerge h16)
    iFrame
  · have hle : mn ≤ mx := by
      simp only [AtomSep.conditionHolds_GT_subPState] at hbr
      rw [slt_ofNat32 mx mn (by omega) hmn] at hbr
      simpa using hbr
    simp only [baseOf, limitOf] at hk
    rw [show mx + 1 - mn = mx - mn + 1 by omega] at hk
    have h16 := from16 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx
      (limitFold (prefixFold C) mn (mx - mn + 1) (Array.replicate 23 0, 0)).1 (prefixFold C)
      (by rw [limitFold_size]; simp) hP R hk
    have h14 := from14 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hle hmx (Array.replicate 23 0) (prefixFold C)
      (by simp) hP R h16
    iApply (Entails.trans hmerge h14)
    iFrame

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
