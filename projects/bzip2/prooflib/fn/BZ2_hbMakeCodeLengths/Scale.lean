module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
public import fn.BZ2_hbMakeCodeLengths.Model
public import fn.BZ2_hbMakeCodeLengths.Arith
public import fn.BZ2_hbMakeCodeLengths.Build
import ProofLib.IPM
import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# `BZ2_hbMakeCodeLengths`: the scaling of the leaf weights (`huffman.c:142-146`)

Block 51 of `Decomp.lean`: for `i = 1 .. alphaSize`, `weight[i] = (1 + (weight[i] >> 8) / 2) << 8`,
with `x8 = 4 i` the byte offset, against the model's `flattenStep` (the body of `flatten`).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

theorem scale_bv (x : BitVec 32) (hx : x.msb = false) :
    (((x.sshiftRight 8 + x >>> 31) <<< 7) &&& 4294967040#32) + 256#32 = ((x >>> 9) + 1#32) <<< 8 := by
  have hlt : x.toNat < 2 ^ 31 := by
    rw [BitVec.msb_eq_decide] at hx
    simp only [decide_eq_false_iff_not, Nat.not_le] at hx
    exact hx
  have h31 : x >>> 31 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl
  have hmask : (4294967040#32 : BitVec 32) = BitVec.allOnes 32 <<< 8 := by decide
  have h9 : ((x >>> 8) <<< 7) >>> 8 = x >>> 9 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have e : x.toNat / 2 ^ 8 * 2 ^ 7 < 2 ^ 32 := by
      have : x.toNat / 2 ^ 8 * 2 ^ 7 ≤ x.toNat := by
        have := Nat.div_mul_le_self x.toNat (2 ^ 8)
        have : x.toNat / 2 ^ 8 * 2 ^ 7 ≤ x.toNat / 2 ^ 8 * 2 ^ 8 :=
          Nat.mul_le_mul_left _ (by decide)
        omega
      omega
    rw [Nat.mod_eq_of_lt e]
    simp only [Nat.reducePow]
    omega
  rw [BitVec.sshiftRight_eq_of_msb_false hx, h31, BitVec.add_zero, hmask,
    ← BitVec.shiftLeft_ushiftRight, h9, BitVec.shiftLeft_add_distrib]
  rfl

theorem msb_ofNat32 (w : Nat) (hw : w < 2 ^ 31) : (BitVec.ofNat 32 w).msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
  omega

theorem scale_nat (w : Nat) (hw : w < 2 ^ 31) :
    ((BitVec.ofNat 32 w >>> 9) + 1#32) <<< 8 = BitVec.ofNat 32 ((1 + (w >>> 8) / 2) <<< 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `asr w9, w9, #8; add w9, w9, w9, lsr #31; lsl w9, w9, #7; and w9, w9, #0xffffff00;
add w9, w9, #0x100`: `j = weight[i] >> 8; j = 1 + (j / 2); weight[i] = j << 8`
(`huffman.c:143-145`) on a weight below `2 ^ 31`. -/
theorem scale_word (w : Nat) (hw : w < 2 ^ 31) :
    ((((BitVec.ofNat 32 w).sshiftRight 8 + BitVec.ofNat 32 w >>> 31) <<< 7 &&& 4294967040#32) + 256#32)
      = BitVec.ofNat 32 ((1 + (w >>> 8) / 2) <<< 8) := by
  rw [scale_bv _ (msb_ofNat32 w hw), scale_nat w hw]

theorem scale_lt (w : Nat) (hw : w < 2 ^ 31) : (1 + (w >>> 8) / 2) <<< 8 < 2 ^ 31 := by
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Block 51 from leaf `i` with `r` leaves left, to block 52: the weight words hold the model's
weights after `flattenStep` on the leaves `i .. alphaSize` (positions `0 .. alphaSize`). -/
theorem scale_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (s1 x23 x20 s0 x21 x19 x26 x22 : BitVec 64) (α : Nat) (hα : α ≤ 258) (R : SepProp) :
    ∀ r i (W : Array Nat) (Wm : List (BitVec 32)), i + r = α + 1 → 1 ≤ i → 0 < r →
      Wm.length = 516 → α < W.size → Rel Wm W α → (∀ k, k ≤ α → W[k]! < 2 ^ 31) →
      (∀ Wm' : List (BitVec 32), Wm'.length = 516 →
        Rel Wm' ((List.range' i r).foldl flattenStep W) α →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 52
            [.i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 x21, .i64 x19, .i64 x26, .i64 x22,
             .i64 (BitVec.ofNat 64 (4 * (α + 1)))] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 51
          [.i64 (BitVec.ofNat 64 (4 * i)), .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 s1, .i64 x23,
           .i64 x20, .i64 s0, .i64 x21, .i64 x19, .i64 x26, .i64 x22] tailPost := by
  intro r
  induction r with
  | zero => intro i W Wm _ _ h0; omega
  | succ r ih =>
    intro i W Wm hir hi1 _ hWm hWs hrel hWlt hk
    iStart as ⟨hWr, hR⟩
    wp_steps
    have hiα : i ≤ α := by omega
    iFocus hWr at 4 * i, 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm i (by omega), hrel i hiα]
    simp only [addr_merge]
    wp_steps
    rw [scale_word _ (hWlt i hiα)]
    iSpecialize hwback with (leBytes32 (BitVec.ofNat 32 ((1 + (W[i]! >>> 8) / 2) <<< 8)))
      %(leBytes32_length _) hw
    rw [wordsBytes_set Wm i _ (by omega)]
    have hrel' : Rel (Wm.set i (BitVec.ofNat 32 ((1 + (W[i]! >>> 8) / 2) <<< 8))) (flattenStep W i) α :=
      hrel.set i _ (by omega) (by omega)
    have hfold : (List.range' i (r + 1)).foldl flattenStep W =
        (List.range' (i + 1) r).foldl flattenStep (flattenStep W i) := by
      rw [List.range'_succ, List.foldl_cons]
    have hWlt' : ∀ k, k ≤ α → (flattenStep W i)[k]! < 2 ^ 31 := by
      intro k hk'
      unfold flattenStep
      rw [getElem!_set!]
      split
      · exact scale_lt _ (hWlt i hiα)
      · exact hWlt k hk'
    have hs' : α < (flattenStep W i).size := by unfold flattenStep; simp; omega
    rw [show BitVec.ofNat 64 (4 * i) + 4#64 = BitVec.ofNat 64 (4 * (i + 1)) by
      rw [ofNat_add]; congr 1]
    wp_branch hbr
    · rw [conditionHolds_NE_subPState] at hbr
      have hne : i + 1 ≠ α + 1 := by
        intro he; rw [he] at hbr; simp at hbr
      iApply (ih (i + 1) (flattenStep W i) (Wm.set i (BitVec.ofNat 32 ((1 + (W[i]! >>> 8) / 2) <<< 8)))
        (by omega) (by omega) (by omega) (by simp [hWm]) hs' hrel' hWlt' ?_)
      · iFrame
      · intro Wm' hWm' hrel2
        apply hk Wm' hWm'
        rw [hfold]; exact hrel2
    · rw [conditionHolds_NE_subPState] at hbr
      have he : i = α := by
        have := congrArg BitVec.toNat (by simpa using hbr : BitVec.ofNat 64 (4 * (α + 1)) = BitVec.ofNat 64 (4 * (i + 1)))
        simp only [BitVec.toNat_ofNat] at this
        omega
      have hr0 : r = 0 := by omega
      subst hr0
      iApply (hk (Wm.set i (BitVec.ofNat 32 ((1 + (W[i]! >>> 8) / 2) <<< 8))) (by simp [hWm])
        (by rw [hfold]; exact hrel'))
      iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
