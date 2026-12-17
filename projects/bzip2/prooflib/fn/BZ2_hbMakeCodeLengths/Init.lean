module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
import ProofLib.IPM

/-!
# `BZ2_hbMakeCodeLengths`: the leaf weights (`huffman.c:79-80`), blocks 1-2

Block 2 (`0x4c-0x64`) is the loop `for (i = 0; i < alphaSize; i++) weight[i+1] = (freq[i] == 0 ?
1 : freq[i]) << 8;`: `ldr w11, [x1], #4` reads `freq[i]`, `csel` picks `256` or `freq[i] << 8`,
`str w11, [x8], #4` writes `weight[i + 1]`, and `x10` counts the leaves left. `init_loop` runs it
to the end: the words `1 .. alphaSize` of `weight` hold `wt freq[k - 1]`.
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- The weight of a leaf with count `f` (`huffman.c:80`). -/
@[expose] def wt (f : Nat) : Nat := (if f == 0 then 1 else f) <<< 8

theorem wt_word (f : Nat) (hf : f < 2 ^ 23) :
    (if ConditionHolds CondCode.EQ (subPState (BitVec.ofNat 32 f) 0#32) = true then
        BitVec.truncate 32 (BitVec.zeroExtend 64 256#32)
      else BitVec.ofNat 32 f <<< 8) = BitVec.ofNat 32 (wt f) := by
  simp only [AtomSep.conditionHolds_EQ_subPState, wt]
  by_cases h0 : f = 0
  · subst h0; decide
  · have hne : (BitVec.ofNat 32 f == 0#32) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, h0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : f < 2 ^ 32)]

theorem ofNat64_succ_sub_one (r : Nat) : BitVec.ofNat 64 (r + 1) - 1#64 = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem init_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (a0 a1 x19 xA : BitVec 64) (F : Array Nat) (dq : Dfrac) (hF : ∀ i < F.size, F[i]! < 2 ^ 23)
    (hFs : F.size ≤ 258) (R : SepProp) :
    ∀ r i (Wm : List (BitVec 32)), i + r + 1 = F.size → Wm.length = 516 →
      (∀ k, 1 ≤ k → k ≤ i → Wm[k]! = BitVec.ofNat 32 (wt F[k - 1]!)) →
      (∀ Wm' : List (BitVec 32), Wm'.length = 516 →
          (∀ k, 1 ≤ k → k ≤ F.size → Wm'[k]! = BitVec.ofNat 32 (wt F[k - 1]!)) →
          (ptsTo a1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗ R) ⊢
            VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 3
              [.i64 xA, .i64 xA, .i64 a0, .i64 x19] tailPost) →
      (ptsTo a1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 2
          [.i64 (a1 + BitVec.ofNat 64 (4 * i)), .i64 (BitVec.zeroExtend 64 256#32),
           .i64 (BitVec.ofNat 64 (r + 1)),
           .i64 (allocaBase 0 + BitVec.ofNat 64 (2064 + 4 * (i + 1))), .i64 xA, .i64 xA,
           .i64 a0, .i64 x19] tailPost := by
  intro r
  induction r with
  | zero =>
    intro i Wm hi hWl hWi hk
    iStart as ⟨hfreq, hW, hR⟩
    iFocusRo hfreq at 4 * i, 4 as [hf hfback]
    · rw [natBytes_length]; omega
    rw [natBytes_get F i (by omega)]
    iFocus hW at 4 * (i + 1), 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm (i + 1) (by omega)]
    wp_steps
    rw [wt_word F[i]! (hF i (by omega))]
    iApplyWand hfback hf as hfreq
    iSpecialize hwback with (leBytes32 (BitVec.ofNat 32 (wt F[i]!))) %(leBytes32_length _) hw
    rw [wordsBytes_set Wm (i + 1) _ (by omega)]
    wp_branch hbr
    · exfalso
      simp at hbr
    · iApply (hk (Wm.set (i + 1) (BitVec.ofNat 32 (wt F[i]!))) (by simp [hWl]) ?_)
      · iFrame
      · intro k hk1 hk2
        by_cases hki : k = i + 1
        · subst hki
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
          simp
        · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega),
            ← getElem!_pos _ _ (by omega)]
          exact hWi k hk1 (by omega)
  | succ r ih =>
    intro i Wm hi hWl hWi hk
    iStart as ⟨hfreq, hW, hR⟩
    iFocusRo hfreq at 4 * i, 4 as [hf hfback]
    · rw [natBytes_length]; omega
    rw [natBytes_get F i (by omega)]
    iFocus hW at 4 * (i + 1), 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm (i + 1) (by omega)]
    wp_steps
    rw [wt_word F[i]! (hF i (by omega))]
    iApplyWand hfback hf as hfreq
    iSpecialize hwback with (leBytes32 (BitVec.ofNat 32 (wt F[i]!))) %(leBytes32_length _) hw
    rw [wordsBytes_set Wm (i + 1) _ (by omega)]
    wp_branch hbr
    · rw [ofNat64_succ_sub_one, show 4 * i + 4 = 4 * (i + 1) by omega,
        show 2064 + 4 * (i + 1) + 4 = 2064 + 4 * (i + 1 + 1) by omega]
      iApply (ih (i + 1) (Wm.set (i + 1) (BitVec.ofNat 32 (wt F[i]!))) (by omega) (by simp [hWl])
        ?_ hk)
      · iFrame
      · intro k hk1 hk2
        by_cases hki : k = i + 1
        · subst hki
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
          simp
        · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega),
            ← getElem!_pos _ _ (by omega)]
          exact hWi k hk1 (by omega)
    · exfalso
      simp at hbr
      have := congrArg BitVec.toNat hbr
      simp only [BitVec.toNat_ofNat] at this
      omega

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
