module

public import fn.BZ2_hbCreateDecodeTables.Model
public import fn.BZ2_hbCreateDecodeTables.Tables
public import Bzip2ProofLib.Atoms.Huffman
public import ProofLib.VDec.V2
public import fn.BZ2_hbCreateDecodeTables.Decomp
import fn.BZ2_hbCreateDecodeTables.Arith
import fn.BZ2_hbCreateDecodeTables.Mem
import ProofLib.IPM

/-!
# `BZ2_hbCreateDecodeTables` blocks 1 to 4 and 12: `huffman.c:185-186`

* 1 (`0x8`): `v0 = 0`, `base` zeroed by four 16-byte stores (`huffman.c:185`), then
  `cmp w6, #0; b.le` (no symbol) to 12, else 2 (`mov w8, w6`) and
* 3 (`0x34`, the loop of `huffman.c:186`): `ldrb w9, [x3], #1`, `base[w9 + 1]++` through
  `x9 = base + (w9 << 2)` and `[x9, #4]`, until `x8` reaches 0; `count_loop`;
* 4 (`0x50`): `ldp` of `base[1..20]` into registers, then block 13; `from4`;
* 12 (`0xcc`): the same registers zero (`alphaSize <= 0`), then block 13; `from12`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbCreateDecodeTables

/-- The address of `base[length[j] + 1]` as block 3 forms it (`huffman.c:186`). -/
theorem addr_count (a : BitVec 64) (u : UInt8) :
    a + BitVec.zeroExtend 64 (BitVec.zeroExtend 32 u.toBitVec) <<< 2 + 4#64 =
      a + BitVec.ofNat 64 (4 * (u.toNat + 1)) := by
  have hu : u.toNat < 256 := u.toNat_lt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec, Nat.shiftLeft_eq]
  omega

theorem modify_succ_eq (b : Array Int) (k : Nat) (hk : k < b.size) :
    b.modify k (· + 1) = b.setIfInBounds k (b[k]! + 1) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_modify, Array.getElem_setIfInBounds (by simpa using h1)]
    by_cases hik : k = i
    · subst hik; simp [getElem!_pos b k hk]
    · simp [hik]

/-- `huffman.c:186` mod `2 ^ 32`. -/
theorem ofInt_succ32 (x : Int) : BitVec.ofInt 32 x + 1#32 = BitVec.ofInt 32 (x + 1) := by
  rw [BitVec.ofInt_add]; rfl

/-- `huffman.c:186` never increments `base[0]` (`length[i] + 1 >= 1`). -/
theorem countFold_zero (L : Array UInt8) :
    ∀ r j (b : Array Int), (countFold L j r b)[0]! = b[0]! := by
  intro r
  induction r with
  | zero => intro j b; rfl
  | succ r ih =>
    intro j b
    rw [countFold_succ, ih]
    simp [countStep, getElem!_def, Array.getElem?_modify]

/-- Zero-extending a small `Int32` count (`mov w8, w6`). -/
theorem zext_ofNat32 (n : Nat) (hn : n < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem reorder_uab (A B U R : SepProp) : (A ∗ B ∗ U ∗ R) ⊢ (U ∗ A ∗ B ∗ R) := by
  iStart as ⟨ha, hb, hu, hr⟩
  iFrame

/-- The loop of `huffman.c:186` (block 3) for the symbols `j ..< j + r + 1`: `x3` walks `length`,
`x8` counts the symbols left. -/
theorem count_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a3 a4 a5 : BitVec 64) (L : Array UInt8) (hLs : L.size < 2 ^ 31)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (dq : Dfrac) (R : SepProp) :
    ∀ r j (b : Array Int), j + r + 1 = L.size → b.size = 23 →
      ((ptsTo a1 .full (intBytes (countFold L j (r + 1) b)) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 4
          [.i64 a1, .i64 a4, .i64 a5, .i64 a0, .v128 0#128] tailPost) →
      (ptsTo a1 .full (intBytes b) ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
        wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 3
          [.i64 (a3 + BitVec.ofNat 64 j), .i64 (BitVec.ofNat 64 (r + 1)), .i64 a1, .i64 a4, .i64 a5,
           .i64 a0, .v128 0#128] tailPost := by
  intro r
  induction r with
  | zero =>
    intro j b hj hb hk
    have hLj := hL j (by omega)
    iStart as ⟨hbase, hlen, hR⟩
    iFocusRo hlen at j, 1 as [hl hlenBack]
    · rw [lenBytes_length]; omega
    iFocus hbase at 4 * (L[j]!.toNat + 1), 4 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    rw [lenBytes_get L j (by omega), intBytes_get b (L[j]!.toNat + 1) (by omega)]
    wp_steps
    rw [addr_count]
    wp_steps
    rw [addr_count]
    wp_steps
    iApplyWand hlenBack hl as hlen
    rw [ofInt_succ32]
    iSpecialize hbaseBack with (leBytes32 (BitVec.ofInt 32 (b[L[j]!.toNat + 1]! + 1)))
      %(leBytes32_length _) hb
    rw [intBytes_set b _ _ (by omega)]
    wp_branch hbr
    · exfalso
      simp at hbr
    · have hf : countFold L j (0 + 1) b =
          b.setIfInBounds (L[j]!.toNat + 1) (b[L[j]!.toNat + 1]! + 1) := by
        rw [countFold_succ]
        exact modify_succ_eq b _ (by omega)
      rw [hf] at hk
      iApply (hk)
      iFrame
  | succ r ih =>
    intro j b hj hb hk
    have hLj := hL j (by omega)
    iStart as ⟨hbase, hlen, hR⟩
    iFocusRo hlen at j, 1 as [hl hlenBack]
    · rw [lenBytes_length]; omega
    iFocus hbase at 4 * (L[j]!.toNat + 1), 4 as [hb hbaseBack]
    · rw [intBytes_length]; omega
    rw [lenBytes_get L j (by omega), intBytes_get b (L[j]!.toNat + 1) (by omega)]
    wp_steps
    rw [addr_count]
    wp_steps
    rw [addr_count]
    wp_steps
    iApplyWand hlenBack hl as hlen
    rw [ofInt_succ32]
    iSpecialize hbaseBack with (leBytes32 (BitVec.ofInt 32 (b[L[j]!.toNat + 1]! + 1)))
      %(leBytes32_length _) hb
    rw [intBytes_set b _ _ (by omega)]
    wp_branch hbr
    · have hf : countFold L j (r + 1 + 1) b =
          countFold L (j + 1) (r + 1) (b.setIfInBounds (L[j]!.toNat + 1) (b[L[j]!.toNat + 1]! + 1)) := by
        rw [countFold_succ, countStep, modify_succ_eq b _ (by omega)]
      rw [hf] at hk
      rw [ofNat64_succ_sub_one]
      have hnext := ih (j + 1) (b.setIfInBounds (L[j]!.toNat + 1) (b[L[j]!.toNat + 1]! + 1))
        (by omega) (by simp [hb]) hk
      iApply (hnext)
      iFrame
    · exfalso
      simp at hbr
      have := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
      omega

/-- Block 4: `base[1..20]` loaded in pairs, then block 13 and the rest. -/
theorem from4 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21)
    (C : Array Int) (hC : C.size = 23) (hC0 : C[0]! = 0) (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes (limitOf C mn mx)) ∗
        ptsTo a1 .full (intBytes (baseOf C mn mx)) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsToUninit a0 92 ∗ ptsTo a1 .full (intBytes C) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 4
        [.i64 a1, .i64 a4, .i64 a5, .i64 a0, .v128 0#128] tailPost := by
  have h13 := from13 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx C hC hC0
    (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[1]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[2]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[3]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[4]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[5]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[6]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[7]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[8]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[9]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[10]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[11]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[12]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[13]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[14]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[15]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[16]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[17]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[18]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[19]!)) (BitVec.zeroExtend 64 (BitVec.ofInt 32 C[20]!))
    (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _) (setWidth_zeroExtend _)
    R hk
  have h13' := Entails.trans (sepConj_mono_right _ (sepConj_mono_left R
    (Entails.of_eq (ptsTo_intBytes23 a1 C hC).symm))) h13
  rw [ptsTo_intBytes23 a1 C hC]
  iStart as ⟨hlim, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, hR⟩
  wp_steps
  simp only [word64_pair, trunc_append, trunc_append_shift]
  wp_jump
  iApply (h13')
  iFrame

/-- Block 12 (`alphaSize <= 0`): the registers of `base[1..20]` are zero, then block 13. -/
theorem from12 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a4 a5 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21) (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes (limitOf (Array.replicate 23 0) mn mx)) ∗
        ptsTo a1 .full (intBytes (baseOf (Array.replicate 23 0) mn mx)) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsToUninit a0 92 ∗ ptsTo a1 .full (intBytes (Array.replicate 23 0)) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 12
        [.i64 a4, .i64 a5, .i64 a1, .i64 a0, .v128 0#128] tailPost := by
  have h13 := from13 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
    (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx (Array.replicate 23 0) (by simp) (by simp)
    (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32) (BitVec.zeroExtend 64 0#32)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    R hk
  iStart as ⟨hlim, hbase, hR⟩
  wp_steps
  wp_jump
  iApply (h13)
  iFrame

/-- Block 1 (`huffman.c:185`, `base` zeroed), then blocks 2 and 3 (`huffman.c:186`) or 12, and the
rest of the function: `C` is `countFold length 0 alphaSize 0`. -/
theorem from1 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 a3 a4 a5 a6 : BitVec 64) (mn mx : Nat)
    (h4 : a4.setWidth 32 = BitVec.ofNat 32 mn) (h5 : a5.setWidth 32 = BitVec.ofNat 32 mx)
    (hmn : mn < 2 ^ 31) (hmx : mx ≤ 21)
    (L : Array UInt8) (h6 : a6.setWidth 32 = BitVec.ofNat 32 L.size) (hLs : L.size < 2 ^ 31)
    (hL : ∀ i < L.size, L[i]!.toNat ≤ 21) (dq : Dfrac) (R : SepProp)
    (hk : (ptsTo a0 .full (intBytes (limitOf (countFold L 0 L.size (Array.replicate 23 0)) mn mx)) ∗
        ptsTo a1 .full (intBytes (baseOf (countFold L 0 L.size (Array.replicate 23 0)) mn mx)) ∗
        ptsTo a3 dq (lenBytes L) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 19 [] tailPost) :
    (ptsToUninit a0 92 ∗ ptsToUninit a1 92 ∗ ptsTo a3 dq (lenBytes L) ∗ R) ⊢
      wpBlock onExit cfg hbCreateDecodeTablesIR allocaBase post 1
        [.i64 a6, .i64 a1, .i64 a4, .i64 a5, .i64 a0, .i64 a3] tailPost := by
  iStart as ⟨hlim, hbase, hlen, hR⟩
  wp_steps
  iMod (limit_mid a1) with [hbase_pre_suf hbase] as ⟨hu, hz⟩
  wp_steps
  simp only [BitVec.truncate_eq_setWidth, h6]
  wp_branch hbr
  · -- `alphaSize <= 0`: no symbol to count
    have h0 : L.size = 0 := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        sle_ofNat32 L.size 0 hLs (by omega)] at hbr
      simpa using hbr
    have hc0 : countFold L 0 L.size (Array.replicate 23 0) = Array.replicate 23 0 := by
      rw [h0]; rfl
    rw [hc0] at hk
    have h12 := from12 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx (ptsTo a3 dq (lenBytes L) ∗ R) hk
    iApply (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (limit_merge a1))) h12)
    iFrame
  · have h1 : 1 ≤ L.size := by
      simp only [AtomSep.conditionHolds_LE_subPState] at hbr
      rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
        sle_ofNat32 L.size 0 hLs (by omega)] at hbr
      simp only [decide_eq_false_iff_not, Nat.not_le] at hbr
      omega
    wp_steps
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 a6) = BitVec.ofNat 64 L.size by
      rw [show BitVec.truncate 32 a6 = BitVec.ofNat 32 L.size from h6, zext_ofNat32 _ (by omega)]]
    wp_jump
    have h4' := from4 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a4 a5 mn mx h4 h5 hmn hmx
      (countFold L 0 L.size (Array.replicate 23 0)) (by rw [countFold_size]; simp)
      (by rw [countFold_zero]; simp) (ptsTo a3 dq (lenBytes L) ∗ R) hk
    have hc := count_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) a0 a1 a3 a4 a5 L hLs hL dq (ptsToUninit a0 92 ∗ R) (L.size - 1) 0
      (Array.replicate 23 0) (by omega) (by simp)
      (by rw [Nat.sub_add_cancel h1]; exact Entails.trans (reorder_uab _ _ _ _) h4')
    rw [show a3 + BitVec.ofNat 64 0 = a3 by simp, Nat.sub_add_cancel h1] at hc
    iApply (Entails.trans (sepConj_mono_left _ (limit_merge a1)) hc)
    iFrame

end Bzip2ProofLib.Fn.BZ2_hbCreateDecodeTables
