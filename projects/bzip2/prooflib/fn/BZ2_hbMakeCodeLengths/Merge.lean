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
public import fn.BZ2_hbMakeCodeLengths.Lengths
public import fn.BZ2_hbMakeCodeLengths.Tree
import ProofLib.IPM
import ProofLib.VDec.High.Norm
import Std.Tactic.BVDecide
public meta import Std.Tactic.BVDecide.Reflect

/-!
# `BZ2_hbMakeCodeLengths`: the merge loop (`huffman.c:100-110`)

The two `DOWNHEAP(1)`s of a pass (`huffman.c:101-102`; blocks 19-25 and 27, 30-38 of
`Decomp.lean`), the `UPHEAP(nHeap)` (`huffman.c:109`; blocks 39-42 and 16), and the pass as a
whole (blocks 17-18, 26, 28-29, 39), against the model's `mergeStep`.
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- The loop of `DOWNHEAP` from the heap `H` and the hole `zz`, carrying `tmp`. -/
abbrev downLoop (W : Array Nat) (n tmp : Nat) (H : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk ((H, zz) : Array Nat × Nat) (downStep W n tmp)

theorem sbfm_sxtw (src : BitVec 64) :
    Arm64.evalBitfield .W64 .SBFM 0#64 src 0 31 = (src.truncate 32).signExtend 64 := by
  vdec_norm

/-- `sxtw` of a 64-bit register holding a number below `2 ^ 31`. -/
theorem sbfm_ofNat (k : Nat) (hk : k < 2 ^ 31) :
    Arm64.evalBitfield .W64 .SBFM 0#64 (BitVec.ofNat 64 k) 0 31 = BitVec.ofNat 64 k := by
  rw [sbfm_sxtw, trunc_ofNat64, sext_ofNat32 k hk]

theorem or_one_of_even (x : BitVec 64) (h : x &&& 1#64 = 0#64) : x ||| 1#64 = x + 1#64 :=
  (BitVec.add_eq_or_of_and_eq_zero x 1#64 h).symm

theorem ofNat_or_one (z : Nat) (hz : 2 * z + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (2 * z) ||| 1#64 = BitVec.ofNat 64 (2 * z + 1) := by
  rw [or_one_of_even, ofNat_add_one]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]
  omega

theorem toInt_ofNat64 (j : Nat) (h : j < 2 ^ 63) : (BitVec.ofNat 64 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-- Signed `<` of two 64-bit values below `2 ^ 63` is `<` of the naturals. -/
theorem slt_ofNat64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt, toInt_ofNat64 a ha, toInt_ofNat64 b hb]
  simp

/-- Signed `≤` of two 64-bit values below `2 ^ 63` is `≤` of the naturals. -/
theorem sle_ofNat64 (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.sle (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat64 a ha, toInt_ofNat64 b hb]
  simp

theorem ofNat32_shl1 (m : Nat) : BitVec.ofNat 32 m <<< 1 = BitVec.ofNat 32 (2 * m) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  omega

/-- The child that `DOWNHEAP` moves up is `2 zz` or `2 zz + 1`, within `1 .. n`. -/
theorem minChild_bounds (H W : Array Nat) (n zz : Nat) (h : 2 * zz ≤ n) :
    2 * zz ≤ minChild H W n zz ∧ minChild H W n zz ≤ 2 * zz + 1 ∧ minChild H W n zz ≤ n := by
  unfold minChild
  split <;> omega

/-- Blocks 20-24, the loop of the first `DOWNHEAP(1)` (`huffman.c:48-57`), from the hole `zz`
with `2 zz ≤ n`, to block 28 through block 25 or 27 with the final hole. -/
theorem down1_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x13 x11 x9 x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64) (W : Array Nat)
    (Wm : List (BitVec 32)) (n N tmp : Nat) (hWm : Wm.length = 516) (hN : N < 516)
    (hWlt : ∀ k, k ≤ N → W[k]! < 2 ^ 31) (hWrel : Rel Wm W N) (htmp : tmp ≤ N) (hn : n < 259)
    (R : SepProp) :
    ∀ zz (H : Array Nat) (Hm : List (BitVec 32)),
      1 ≤ zz → 2 * zz ≤ n → n < H.size → Hm.length = 260 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (downLoop W n tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 28
            [.i64 (BitVec.ofNat 64 (downLoop W n tmp H zz).2), .i64 (BitVec.ofNat 64 tmp),
             .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 n), .i64 x13, .i64 x11, .i64 x9,
             .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20,
             .i64 s0] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 20
          [.i64 (BitVec.ofNat 64 (2 * zz)), .i64 (BitVec.ofNat 64 n),
           .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz),
           .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 tmp), .i64 x13, .i64 x11,
           .i64 x9, .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20,
           .i64 s0] tailPost := by
  suffices hs : ∀ d zz, n - zz = d → ∀ (H : Array Nat) (Hm : List (BitVec 32)),
      1 ≤ zz → 2 * zz ≤ n → n < H.size → Hm.length = 260 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (downLoop W n tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 28
            [.i64 (BitVec.ofNat 64 (downLoop W n tmp H zz).2), .i64 (BitVec.ofNat 64 tmp),
             .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 n), .i64 x13, .i64 x11, .i64 x9,
             .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20,
             .i64 s0] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 20
          [.i64 (BitVec.ofNat 64 (2 * zz)), .i64 (BitVec.ofNat 64 n),
           .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz),
           .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 tmp), .i64 x13, .i64 x11,
           .i64 x9, .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20,
           .i64 s0] tailPost by
    intro zz
    exact hs (n - zz) zz rfl
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro zz hd H Hm hz1 hzn hnH hHm hHN hrel hk
    obtain ⟨m1, m2, m3⟩ := minChild_bounds H W n zz hzn
    -- block 23: `tmp`'s weight against the moved-up child's (`huffman.c:54`)
    have h23 : ∀ mc, mc = minChild H W n zz →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 23
            [.i64 (BitVec.ofNat 64 mc), .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz),
             .i64 (BitVec.ofNat 64 mc), .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 tmp),
             .i64 (BitVec.ofNat 64 n), .i64 x13, .i64 x11, .i64 x9, .i64 x22, .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
      intro mc hmc
      rw [← hmc] at m1 m2 m3
      have hq := hHN mc m3
      iStart as ⟨hWr, hHr, hR⟩
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * mc, 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm mc (by omega), hrel mc m3]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 _ (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[mc]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      simp only [trunc_ofNat64]
      have hWa := hWlt tmp htmp
      have hWb := hWlt (H[mc]!) hq
      wp_branch hbr
      · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
        have hlt : W[tmp]! < W[H[mc]!]! := of_decide_eq_true hbr
        have hdone : downLoop W n tmp H zz = (H, zz) :=
          forIn_loop_done _ _ _ (by
            rw [downStep_eq]
            simp only [show ¬ (zz * 2 > n) by omega, ↓reduceIte, ← hmc, hlt])
        wp_steps
        simp only [trunc_ofNat64, zext_ofNat32 zz (by omega)]
        wp_jump
        simp only [hdone] at hk
        iApply (hk Hm hHm hrel)
        iFrame
      · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
        have hge : ¬ W[tmp]! < W[H[mc]!]! := of_decide_eq_false hbr
        have hstep : downLoop W n tmp H zz = downLoop W n tmp (H.set! zz H[mc]!) mc :=
          forIn_loop_yield _ _ _ (by
            rw [downStep_eq]
            simp only [show ¬ (zz * 2 > n) by omega, ↓reduceIte, ← hmc, hge])
        wp_steps
        simp only [trunc_ofNat64, sext_ofNat32 zz (by omega), ofNat_shl2, addr_merge]
        iFocus hHr at 4 * zz, 4 as [hh hhback]
        · rw [wordsBytes_length]; omega
        rw [wordsBytes_get! Hm zz (by omega)]
        simp only [addr_merge]
        wp_steps
        iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[mc]!)) %(leBytes32_length _) hh
        rw [wordsBytes_set Hm zz _ (by omega)]
        simp only [ofNat32_shl1, sext_ofNat32 (2 * mc) (by omega), BitVec.zero_or,
          zext_ofNat32 (2 * mc) (by omega), zext_ofNat32 mc (by omega)]
        have hrel' : Rel (Hm.set zz (BitVec.ofNat 32 H[mc]!)) (H.set! zz H[mc]!) n :=
          hrel.set zz H[mc]! (by omega) (by omega)
        have hHs : ∀ k, k ≤ n → (H.set! zz H[mc]!)[k]! ≤ N := by
          intro k hk'
          rw [getElem!_set!]
          split
          · exact hq
          · exact hHN _ hk'
        wp_branch hbr2
        · rw [conditionHolds_GT_subPState, slt_ofNat64 _ _ (by omega) (by omega)] at hbr2
          have hgt : 2 * mc < n + 1 := of_decide_eq_true hbr2
          rw [hstep] at hk
          simp only [trunc_ofNat64, zext_ofNat32 mc (by omega)]
          iApply (ih (n - mc) (by omega) mc rfl (H.set! zz H[mc]!)
            (Hm.set zz (BitVec.ofNat 32 H[mc]!)) (by omega) (by omega) (by simp; omega)
            (by simp [hHm]) hHs hrel' hk)
          iFrame
        · rw [conditionHolds_GT_subPState, slt_ofNat64 _ _ (by omega) (by omega)] at hbr2
          have hle : ¬ 2 * mc < n + 1 := of_decide_eq_false hbr2
          have hdone : downLoop W n tmp (H.set! zz H[mc]!) mc = (H.set! zz H[mc]!, mc) :=
            forIn_loop_done _ _ _ (by
              rw [downStep_eq]
              simp only [show mc * 2 > n by omega, ↓reduceIte])
          rw [hstep] at hk
          simp only [hdone] at hk
          wp_steps
          wp_jump
          iApply (hk _ (by simp [hHm]) hrel')
          iFrame
    have hq0 := hHN (2 * zz) (by omega)
    iStart as ⟨hWr, hHr, hR⟩
    wp_steps
    simp only [sbfm_ofNat (2 * zz) (by omega)]
    wp_branch hbr
    · -- `n ≤ 2 zz`: no right child (block 22)
      rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hle : n ≤ 2 * zz := of_decide_eq_true hbr
      have hmc : 2 * zz = minChild H W n zz := by
        unfold minChild
        rw [if_neg (fun h => by omega)]
        omega
      wp_steps
      simp only [trunc_ofNat64, BitVec.zero_or, zext_ofNat32 (2 * zz) (by omega)]
      wp_jump
      iApply (h23 (2 * zz) hmc)
      iFrame
    · -- `2 zz < n`: the lighter of the two children (block 21)
      rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hgt : ¬ n ≤ 2 * zz := of_decide_eq_false hbr
      have hq1 := hHN (2 * zz + 1) (by omega)
      wp_steps
      simp only [ofNat_or_one zz (by omega), ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * (2 * zz), 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm (2 * zz) (by omega), hrel (2 * zz) (by omega)]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 _ (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * (2 * zz + 1), 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm (2 * zz + 1) (by omega), hrel (2 * zz + 1) (by omega)]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 H[2 * zz + 1]! (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[2 * zz]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq0]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[2 * zz + 1]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq1]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      have hWa := hWlt _ hq0
      have hWb := hWlt _ hq1
      simp only [conditionHolds_LT_subPState, slt_ofNat32 _ _ hWb hWa]
      by_cases hlt : W[H[2 * zz + 1]!]! < W[H[2 * zz]!]!
      · simp only [hlt, decide_true, ↓reduceIte, trunc_ofNat64,
          zext_ofNat32 (2 * zz + 1) (by omega)]
        simp only [sbfm_ofNat (2 * zz + 1) (by omega)]
        wp_jump
        iApply (h23 (2 * zz + 1) (by
          unfold minChild
          rw [show zz * 2 = 2 * zz from Nat.mul_comm _ _, if_pos ⟨by omega, hlt⟩]))
        iFrame
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, trunc_ofNat64,
          zext_ofNat32 (2 * zz) (by omega)]
        simp only [sbfm_ofNat (2 * zz) (by omega)]
        wp_jump
        iApply (h23 (2 * zz) (by
          unfold minChild
          rw [show zz * 2 = 2 * zz from Nat.mul_comm _ _, if_neg (fun h => hlt h.2)]))
        iFrame

/-- Blocks 31-35, the loop of the second `DOWNHEAP(1)` (`huffman.c:48-57`), from the hole `zz`
with `2 zz ≤ n`, to block 38 through block 36 or 37 with the final hole. -/
theorem down2_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x11 x12 x10 x9 x22 x8 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64) (W : Array Nat)
    (Wm : List (BitVec 32)) (n N tmp : Nat) (hWm : Wm.length = 516) (hN : N < 516)
    (hWlt : ∀ k, k ≤ N → W[k]! < 2 ^ 31) (hWrel : Rel Wm W N) (htmp : tmp ≤ N) (hn : n < 259)
    (R : SepProp) :
    ∀ zz (H : Array Nat) (Hm : List (BitVec 32)),
      1 ≤ zz → 2 * zz ≤ n → n < H.size → Hm.length = 260 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (downLoop W n tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 38
            [.i64 (BitVec.ofNat 64 (downLoop W n tmp H zz).2), .i64 x11, .i64 x12,
             .i64 (BitVec.ofNat 64 tmp), .i64 x10, .i64 x9, .i64 x22, .i64 x8, .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 31
          [.i64 (BitVec.ofNat 64 (2 * zz)), .i64 (BitVec.ofNat 64 n),
           .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz), .i64 x11, .i64 x12,
           .i64 (BitVec.ofNat 64 tmp), .i64 x10, .i64 x9, .i64 x22, .i64 x8, .i64 x21, .i64 x19,
           .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
  suffices hs : ∀ d zz, n - zz = d → ∀ (H : Array Nat) (Hm : List (BitVec 32)),
      1 ≤ zz → 2 * zz ≤ n → n < H.size → Hm.length = 260 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (downLoop W n tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 38
            [.i64 (BitVec.ofNat 64 (downLoop W n tmp H zz).2), .i64 x11, .i64 x12,
             .i64 (BitVec.ofNat 64 tmp), .i64 x10, .i64 x9, .i64 x22, .i64 x8, .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 31
          [.i64 (BitVec.ofNat 64 (2 * zz)), .i64 (BitVec.ofNat 64 n),
           .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz), .i64 x11, .i64 x12,
           .i64 (BitVec.ofNat 64 tmp), .i64 x10, .i64 x9, .i64 x22, .i64 x8, .i64 x21, .i64 x19,
           .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost by
    intro zz
    exact hs (n - zz) zz rfl
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro zz hd H Hm hz1 hzn hnH hHm hHN hrel hk
    obtain ⟨m1, m2, m3⟩ := minChild_bounds H W n zz hzn
    -- block 34: `tmp`'s weight against the moved-up child's (`huffman.c:54`)
    have h34 : ∀ mc, mc = minChild H W n zz →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 34
            [.i64 (BitVec.ofNat 64 mc), .i64 (BitVec.ofNat 64 W[tmp]!), .i64 (BitVec.ofNat 64 zz),
             .i64 (BitVec.ofNat 64 mc), .i64 (BitVec.ofNat 64 n), .i64 x11, .i64 x12,
             .i64 (BitVec.ofNat 64 tmp), .i64 x10, .i64 x9, .i64 x22, .i64 x8, .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
      intro mc hmc
      rw [← hmc] at m1 m2 m3
      have hq := hHN mc m3
      iStart as ⟨hWr, hHr, hR⟩
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * mc, 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm mc (by omega), hrel mc m3]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 _ (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[mc]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      simp only [trunc_ofNat64]
      have hWa := hWlt tmp htmp
      have hWb := hWlt (H[mc]!) hq
      wp_branch hbr
      · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
        have hlt : W[tmp]! < W[H[mc]!]! := of_decide_eq_true hbr
        have hdone : downLoop W n tmp H zz = (H, zz) :=
          forIn_loop_done _ _ _ (by
            rw [downStep_eq]
            simp only [show ¬ (zz * 2 > n) by omega, ↓reduceIte, ← hmc, hlt])
        wp_steps
        simp only [trunc_ofNat64, zext_ofNat32 zz (by omega)]
        wp_jump
        simp only [hdone] at hk
        iApply (hk Hm hHm hrel)
        iFrame
      · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
        have hge : ¬ W[tmp]! < W[H[mc]!]! := of_decide_eq_false hbr
        have hstep : downLoop W n tmp H zz = downLoop W n tmp (H.set! zz H[mc]!) mc :=
          forIn_loop_yield _ _ _ (by
            rw [downStep_eq]
            simp only [show ¬ (zz * 2 > n) by omega, ↓reduceIte, ← hmc, hge])
        wp_steps
        simp only [trunc_ofNat64, sext_ofNat32 zz (by omega), ofNat_shl2, addr_merge]
        iFocus hHr at 4 * zz, 4 as [hh hhback]
        · rw [wordsBytes_length]; omega
        rw [wordsBytes_get! Hm zz (by omega)]
        simp only [addr_merge]
        wp_steps
        iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[mc]!)) %(leBytes32_length _) hh
        rw [wordsBytes_set Hm zz _ (by omega)]
        simp only [ofNat32_shl1, sext_ofNat32 (2 * mc) (by omega), BitVec.zero_or,
          zext_ofNat32 (2 * mc) (by omega), zext_ofNat32 mc (by omega)]
        have hrel' : Rel (Hm.set zz (BitVec.ofNat 32 H[mc]!)) (H.set! zz H[mc]!) n :=
          hrel.set zz H[mc]! (by omega) (by omega)
        have hHs : ∀ k, k ≤ n → (H.set! zz H[mc]!)[k]! ≤ N := by
          intro k hk'
          rw [getElem!_set!]
          split
          · exact hq
          · exact hHN _ hk'
        wp_branch hbr2
        · rw [conditionHolds_GE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr2
          have hgt : 2 * mc ≤ n := of_decide_eq_true hbr2
          rw [hstep] at hk
          simp only [trunc_ofNat64, zext_ofNat32 mc (by omega)]
          iApply (ih (n - mc) (by omega) mc rfl (H.set! zz H[mc]!)
            (Hm.set zz (BitVec.ofNat 32 H[mc]!)) (by omega) (by omega) (by simp; omega)
            (by simp [hHm]) hHs hrel' hk)
          iFrame
        · rw [conditionHolds_GE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr2
          have hle : ¬ 2 * mc ≤ n := of_decide_eq_false hbr2
          have hdone : downLoop W n tmp (H.set! zz H[mc]!) mc = (H.set! zz H[mc]!, mc) :=
            forIn_loop_done _ _ _ (by
              rw [downStep_eq]
              simp only [show mc * 2 > n by omega, ↓reduceIte])
          rw [hstep] at hk
          simp only [hdone] at hk
          wp_steps
          wp_jump
          iApply (hk _ (by simp [hHm]) hrel')
          iFrame
    have hq0 := hHN (2 * zz) (by omega)
    iStart as ⟨hWr, hHr, hR⟩
    wp_steps
    simp only [sbfm_ofNat (2 * zz) (by omega)]
    wp_branch hbr
    · -- `n ≤ 2 zz`: no right child (block 33)
      rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hle : n ≤ 2 * zz := of_decide_eq_true hbr
      have hmc : 2 * zz = minChild H W n zz := by
        unfold minChild
        rw [if_neg (fun h => by omega)]
        omega
      wp_steps
      simp only [trunc_ofNat64, BitVec.zero_or, zext_ofNat32 (2 * zz) (by omega)]
      wp_jump
      iApply (h34 (2 * zz) hmc)
      iFrame
    · -- `2 zz < n`: the lighter of the two children (block 32)
      rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hgt : ¬ n ≤ 2 * zz := of_decide_eq_false hbr
      have hq1 := hHN (2 * zz + 1) (by omega)
      wp_steps
      simp only [ofNat_or_one zz (by omega), ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * (2 * zz), 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm (2 * zz) (by omega), hrel (2 * zz) (by omega)]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 _ (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hHr at 4 * (2 * zz + 1), 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm (2 * zz + 1) (by omega), hrel (2 * zz + 1) (by omega)]
      simp only [addr_merge]
      wp_step
      iApplyWand hhback hh as hHr
      rw [sext_ofNat32 H[2 * zz + 1]! (by omega)]
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[2 * zz]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq0]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      simp only [ofNat_shl2, addr_merge]
      iFocusRo hWr at 4 * H[2 * zz + 1]!, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq1]
      simp only [addr_merge]
      wp_step
      iApplyWand hwback hw as hWr
      wp_steps
      have hWa := hWlt _ hq0
      have hWb := hWlt _ hq1
      simp only [conditionHolds_LT_subPState, slt_ofNat32 _ _ hWb hWa]
      by_cases hlt : W[H[2 * zz + 1]!]! < W[H[2 * zz]!]!
      · simp only [hlt, decide_true, ↓reduceIte, trunc_ofNat64,
          zext_ofNat32 (2 * zz + 1) (by omega)]
        simp only [sbfm_ofNat (2 * zz + 1) (by omega)]
        wp_jump
        iApply (h34 (2 * zz + 1) (by
          unfold minChild
          rw [show zz * 2 = 2 * zz from Nat.mul_comm _ _, if_pos ⟨by omega, hlt⟩]))
        iFrame
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, trunc_ofNat64,
          zext_ofNat32 (2 * zz) (by omega)]
        simp only [sbfm_ofNat (2 * zz) (by omega)]
        wp_jump
        iApply (h34 (2 * zz) (by
          unfold minChild
          rw [show zz * 2 = 2 * zz from Nat.mul_comm _ _, if_neg (fun h => hlt h.2)]))
        iFrame

/-- Block 41, the loop of `UPHEAP(nHeap)` in the merge loop (`huffman.c:37-40`): with the hole
at `zz` and `weight[tmp] < weight[heap[zz >> 1]]` it moves `heap[zz >> 1]` down into the hole,
halves `zz` and tests again; when the test fails it leaves for block 17 (through block 42), which
writes `tmp` into the hole. As `up1_loop` (`Build.lean`), with the merge loop's registers. -/
theorem up2_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x8 x10 x9 x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64) (W : Array Nat) (Wm : List (BitVec 32))
    (n N tmp : Nat) (hWm : Wm.length = 516) (hN : N < 516) (hWlt : ∀ k, k ≤ N → W[k]! < 2 ^ 31)
    (hW0 : W[0]! = 0) (hWrel : Rel Wm W N) (htmp : tmp ≤ N) (hn : n < 260) (R : SepProp) :
    ∀ zz (H : Array Nat) (Hm : List (BitVec 32)),
      zz ≤ n → n < H.size → Hm.length = 260 → H[0]! = 0 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n → W[tmp]! < W[H[zz / 2]!]! →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (upLoop W tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 17
            [.i64 x8, .i64 x10, .i64 (BitVec.ofNat 64 (upLoop W tmp H zz).2),
             .i64 (BitVec.ofNat 64 tmp), .i64 x9, .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28,
             .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 41
          [.i64 (BitVec.ofNat 64 zz), .i64 (BitVec.ofNat 64 (zz / 2)),
           .i64 (BitVec.ofNat 64 H[zz / 2]!), .i64 (BitVec.ofNat 64 W[tmp]!), .i64 x8, .i64 x10,
           .i64 (BitVec.ofNat 64 tmp), .i64 x9, .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28,
           .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
  intro zz
  induction zz using Nat.strongRecOn with
  | _ zz ih =>
    intro H Hm hzz hnH hHm hH0 hHN hrel hcond hk
    have hz2 : 2 ≤ zz := by
      refine Nat.le_of_not_lt (fun hlt => ?_)
      have h0 : zz / 2 = 0 := by omega
      rw [h0, hH0, hW0] at hcond
      omega
    have hstep : upLoop W tmp H zz = upLoop W tmp (H.set! zz H[zz / 2]!) (zz / 2) :=
      forIn_loop_yield _ _ _ (by simp only [upBody, hcond, ↓reduceIte]; rfl)
    iStart as ⟨hWr, hHr, hR⟩
    wp_steps
    simp only [trunc_ofNat64, ofNat_shl2, addr_merge]
    have hzn : zz < 260 := by omega
    iFocus hHr at 4 * zz, 4 as [hh hhback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Hm zz (by omega)]
    simp only [addr_merge]
    wp_steps
    iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[zz / 2]!)) %(leBytes32_length _) hh
    rw [wordsBytes_set Hm zz _ (by omega)]
    have hz4 : zz / 2 / 2 < zz := by omega
    have hrel' : Rel (Hm.set zz (BitVec.ofNat 32 H[zz / 2]!)) (H.set! zz H[zz / 2]!) n :=
      hrel.set zz H[zz / 2]! (by omega) (by omega)
    have hH4 : (H.set! zz H[zz / 2]!)[zz / 2 / 2]! = H[zz / 2 / 2]! := by
      rw [getElem!_set!]; simp only [show zz ≠ zz / 2 / 2 by omega, false_and, ↓reduceIte]
    have hm4 : (Hm.set zz (BitVec.ofNat 32 H[zz / 2]!))[zz / 2 / 2]! = BitVec.ofNat 32 H[zz / 2 / 2]! := by
      rw [hrel' (zz / 2 / 2) (by omega), hH4]
    rw [ofNat_lsr1 _ (by omega), ofNat_shl2, addr_merge]
    have hq := hHN (zz / 2 / 2) (by omega)
    iFocusRo hhback at 4 * (zz / 2 / 2), 4 as [hh2 hh2back]
    · rw [wordsBytes_length]; simp; omega
    rw [wordsBytes_get! _ (zz / 2 / 2) (by simp; omega), hm4]
    simp only [addr_merge]
    wp_step
    iApplyWand hh2back hh2 as hHr
    rw [sext_ofNat32 _ (by omega)]
    wp_steps
    simp only [ofNat_shl2, addr_merge]
    iFocusRo hWr at 4 * H[zz / 2 / 2]!, 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq]
    simp only [addr_merge]
    wp_step
    iApplyWand hwback hw as hWr
    wp_steps
    simp only [trunc_ofNat64]
    have hWa := hWlt tmp htmp
    have hWb := hWlt (H[zz / 2 / 2]!) hq
    have hHs : ∀ k, k ≤ n → (H.set! zz H[zz / 2]!)[k]! ≤ N := by
      intro k hk'
      rw [getElem!_set!]
      split
      · exact hHN _ (by omega)
      · exact hHN _ hk'
    have hH0' : (H.set! zz H[zz / 2]!)[0]! = 0 := by
      rw [getElem!_set!]; simp only [show zz ≠ 0 by omega, false_and, ↓reduceIte]; exact hH0
    wp_branch hbr
    · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
      have hlt : W[tmp]! < W[H[zz / 2 / 2]!]! := of_decide_eq_true hbr
      have hih := ih (zz / 2) (by omega) (H.set! zz H[zz / 2]!) (Hm.set zz (BitVec.ofNat 32 H[zz / 2]!))
        (by omega) (by simp; omega) (by simp [hHm]) hH0' hHs hrel' (by rw [hH4]; exact hlt)
        (by rw [← hstep]; exact hk)
      rw [hH4] at hih
      iApply (hih)
      iFrame
    · rw [conditionHolds_LT_subPState, slt_ofNat32 _ _ (by omega) (by omega)] at hbr
      have hge : ¬ W[tmp]! < W[H[zz / 2 / 2]!]! := of_decide_eq_false hbr
      have hdone : upLoop W tmp H zz = (H.set! zz H[zz / 2]!, zz / 2) := by
        rw [hstep]
        exact forIn_loop_done _ _ _ (by simp only [upBody, hH4, hge, ↓reduceIte]; rfl)
      wp_jump
      have hk' := hk (Hm.set zz (BitVec.ofNat 32 H[zz / 2]!)) (by simp [hHm]) (by rw [hdone]; exact hrel')
      rw [hdone] at hk'
      iApply (hk')
      iFrame


/-- What the loop of `DOWNHEAP` keeps: the size, `heap[0]`, entries at most `N` at `0 .. n`, and
a final hole in `zz .. n`. -/
theorem downLoop_facts (W : Array Nat) (n tmp N : Nat) :
    ∀ d zz (H : Array Nat), n - zz = d → 1 ≤ zz → zz ≤ n → n < H.size →
      (∀ k, k ≤ n → H[k]! ≤ N) →
      (downLoop W n tmp H zz).1.size = H.size ∧ (downLoop W n tmp H zz).1[0]! = H[0]! ∧
      (∀ k, k ≤ n → (downLoop W n tmp H zz).1[k]! ≤ N) ∧
      zz ≤ (downLoop W n tmp H zz).2 ∧ (downLoop W n tmp H zz).2 ≤ n := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro zz H hd hz1 hzn hnH hHN
    by_cases h1 : zz * 2 > n
    · have hdone : downLoop W n tmp H zz = (H, zz) :=
        forIn_loop_done _ _ _ (by rw [downStep_eq]; simp only [h1, ↓reduceIte])
      rw [hdone]
      exact ⟨rfl, rfl, hHN, Nat.le_refl _, hzn⟩
    · obtain ⟨m1, m2, m3⟩ := minChild_bounds H W n zz (by omega)
      by_cases h2 : W[tmp]! < W[H[minChild H W n zz]!]!
      · have hdone : downLoop W n tmp H zz = (H, zz) :=
          forIn_loop_done _ _ _ (by rw [downStep_eq]; simp only [h1, h2, ↓reduceIte])
        rw [hdone]
        exact ⟨rfl, rfl, hHN, Nat.le_refl _, hzn⟩
      · have hstep : downLoop W n tmp H zz =
            downLoop W n tmp (H.set! zz H[minChild H W n zz]!) (minChild H W n zz) :=
          forIn_loop_yield _ _ _ (by rw [downStep_eq]; simp only [h1, h2, ↓reduceIte])
        have hs : (H.set! zz H[minChild H W n zz]!).size = H.size := by simp
        have hN' : ∀ k, k ≤ n → (H.set! zz H[minChild H W n zz]!)[k]! ≤ N := by
          intro k hk
          rw [getElem!_set!]
          split
          · exact hHN _ m3
          · exact hHN _ hk
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih (n - minChild H W n zz) (by omega) (minChild H W n zz)
          (H.set! zz H[minChild H W n zz]!) rfl (by omega) m3 (by rw [hs]; exact hnH) hN'
        rw [hstep]
        refine ⟨by rw [a1, hs], ?_, a3, by omega, a5⟩
        rw [a2, getElem!_set!, if_neg (fun h => by omega)]

/-- `ParRel` after the parent stores of a pass (`huffman.c:104, 106`). -/
theorem ParRel.merge {Pm : List (BitVec 32)} {P : Array Nat} {N : Nat} (h : ParRel Pm P N)
    (n1 n2 : Nat) (h1 : 1 ≤ n1 ∧ n1 ≤ N) (h2 : 1 ≤ n2 ∧ n2 ≤ N) (hPN : P[N + 1]! = 0)
    (hPs : N + 1 < P.size) (hPm : N + 1 < Pm.length) :
    ParRel (((Pm.set n2 (BitVec.ofNat 32 (N + 1))).set n1 (BitVec.ofNat 32 (N + 1))).set (N + 1)
        0xffffffff#32) ((P.set! n1 (N + 1)).set! n2 (N + 1)) (N + 1) := by
  intro k hk1 hkN
  rw [list_getElem!_set, list_getElem!_set, list_getElem!_set, getElem!_set!, getElem!_set!]
  simp only [List.length_set]
  by_cases hk : k = N + 1
  · subst hk
    simp only [hPm, and_self, ↓reduceIte, show ¬ n2 = N + 1 by omega, show ¬ n1 = N + 1 by omega,
      false_and, hPN]
  · rw [if_neg (fun h' => hk h'.1.symm)]
    by_cases hk2 : k = n2
    · subst hk2
      simp only [show k < Pm.length by omega, show k < (P.set! n1 (N + 1)).size by simp; omega,
        and_self, ↓reduceIte]
      by_cases hk1' : n1 = k
      · simp only [hk1', show k < Pm.length by omega, and_self, ↓reduceIte]
        simp
      · simp only [hk1', false_and, ↓reduceIte]
        simp
    · simp only [show ¬ n2 = k from fun h' => hk2 h'.symm, false_and, ↓reduceIte]
      by_cases hk1' : n1 = k
      · subst hk1'
        simp only [show n1 < Pm.length by omega, show n1 < P.size by omega, and_self, ↓reduceIte]
        simp
      · simp only [hk1', false_and, ↓reduceIte]
        exact h k hk1 (by omega)


/-- `ADDWEIGHTS(w1, w2)` (`huffman.c:29-31`) as the code computes it (blocks 39: two `and`s per
weight, an unsigned `csel` for the larger height, `add`, `add #1`, `orr`), for weights below
`2 ^ 31`. -/
theorem addw_word (w1 w2 : Nat) (h1 : w1 < 2 ^ 31) (h2 : w2 < 2 ^ 31) :
    ((if decide ((BitVec.ofNat 32 w2 &&& 255#32) < (BitVec.ofNat 32 w1 &&& 255#32)) = true then
        BitVec.ofNat 32 w1 &&& 255#32 else BitVec.ofNat 32 w2 &&& 255#32) + 1#32) |||
      ((BitVec.ofNat 32 w2 &&& 4294967040#32) + (BitVec.ofNat 32 w1 &&& 4294967040#32)) =
    BitVec.ofNat 32 (addWeights w1 w2) := by
  have hm1 := Nat.mod_lt w1 (show 256 > 0 by decide)
  have hm2 := Nat.mod_lt w2 (show 256 > 0 by decide)
  have hA : (BitVec.ofNat 32 w1 &&& 255#32).toNat = w1 % 256 := by
    rw [BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show w1 < 2 ^ 32 by omega), show 255 % 2 ^ 32 = 255 from rfl, and_mask_lo]
  have hB : (BitVec.ofNat 32 w2 &&& 255#32).toNat = w2 % 256 := by
    rw [BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show w2 < 2 ^ 32 by omega), show 255 % 2 ^ 32 = 255 from rfl, and_mask_lo]
  have hsel : (if decide ((BitVec.ofNat 32 w2 &&& 255#32) < (BitVec.ofNat 32 w1 &&& 255#32)) = true then
        BitVec.ofNat 32 w1 &&& 255#32 else BitVec.ofNat 32 w2 &&& 255#32).toNat =
      max (w1 % 256) (w2 % 256) := by
    by_cases h : (BitVec.ofNat 32 w2 &&& 255#32) < (BitVec.ofNat 32 w1 &&& 255#32)
    · rw [if_pos (by simp [h]), hA]
      rw [BitVec.lt_def, hA, hB] at h
      rw [Nat.max_def]; split <;> omega
    · rw [if_neg (by simp [h]), hB]
      rw [BitVec.lt_def, hA, hB] at h
      rw [Nat.max_def]; split <;> omega
  have hmx : max (w1 % 256) (w2 % 256) ≤ 255 := by
    rw [Nat.max_def]; split <;> omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_add, hsel, BitVec.toNat_and,
    BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show w1 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show w2 < 2 ^ 32 by omega),
    show 4294967040 % 2 ^ 32 = 0xffffff00 from rfl, and_mask_hi w1 (by omega),
    and_mask_hi w2 (by omega)]
  unfold addWeights
  rw [and_mask_hi w1 (by omega), and_mask_hi w2 (by omega), and_mask_lo, and_mask_lo]
  have hor := or_le_add32 (256 * (w1 / 256) + 256 * (w2 / 256)) (1 + max (w1 % 256) (w2 % 256))
    (by omega) (by omega)
  rw [show 1 % 2 ^ 32 = 1 from rfl,
    Nat.mod_eq_of_lt (show max (w1 % 256) (w2 % 256) + 1 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show 256 * (w2 / 256) + 256 * (w1 / 256) < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show (256 * (w1 / 256) + 256 * (w2 / 256) ||| 1 + max (w1 % 256) (w2 % 256)) < 2 ^ 32 by omega),
    Nat.or_comm, Nat.add_comm (256 * (w2 / 256)), Nat.add_comm (max _ _) 1]

/-- Blocks 39-42, 16 and 17, the end of a pass (`huffman.c:102-110`): the last write of the second
`DOWNHEAP`, the new node `N + 1` with `ADDWEIGHTS`, its parents' stores and `parent[N+1] = -1`,
`heap[nHeap] = N + 1` and its `UPHEAP`, then the test of `nHeap > 1`. The heap words `Hm` hold the
second `DOWNHEAP`'s heap `Hd` at `0 .. n - 2`, before its last write `heap[zz] = tmp`. -/
theorem merge_tail {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64)
    (hx22 : BitVec.truncate 32 x22 = 0xffffffff#32)
    (W P Hd H4 : Array Nat) (N n n1 n2 zz tmp : Nat) (Wm Pm Hm : List (BitVec 32))
    (eH4 : H4 = Hd.set! zz tmp)
    (hn : 2 ≤ n) (hn259 : n < 259) (hN : N + 1 < 516)
    (hWs : N + 1 < W.size) (hPs : N + 1 < P.size) (hHs : n < Hd.size)
    (hWm : Wm.length = 516) (hPm : Pm.length = 516) (hHm : Hm.length = 260)
    (hWlt : ∀ k : Nat, W[k]! < 2 ^ 31) (hW0 : W[0]! = 0)
    (h1 : 1 ≤ n1 ∧ n1 ≤ N) (h2 : 1 ≤ n2 ∧ n2 ≤ N) (hPN : P[N + 1]! = 0)
    (hz1 : 1 ≤ zz) (hzn : zz ≤ n - 2 ∨ zz = 1) (htmp : tmp ≤ N)
    (hH0 : Hd[0]! = 0) (hHN : ∀ k, k ≤ n - 2 → Hd[k]! ≤ N)
    (hwc : addWeights W[n1]! W[n2]! < 2 ^ 31)
    (hWrel : Rel Wm W N) (hPrel : ParRel Pm P N) (hHrel : Rel Hm Hd (n - 2)) (R : SepProp)
    (hk18 : 2 ≤ n - 1 → ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 →
      Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (N + 1) →
      Rel Hm' (upHeap (H4.set! (n - 1) (N + 1))
        (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (n - 1)) (n - 1) →
      ParRel Pm' ((P.set! n1 (N + 1)).set! n2 (N + 1)) (N + 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
          [.i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 (N + 1)), .i64 x22, .i64 x21,
           .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost)
    (hk43 : n - 1 ≤ 1 → ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 →
      Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (N + 1) →
      Rel Hm' (upHeap (H4.set! (n - 1) (N + 1))
        (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (n - 1)) (n - 1) →
      ParRel Pm' ((P.set! n1 (N + 1)).set! n2 (N + 1)) (N + 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 43
          [.i64 (BitVec.ofNat 64 N), .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23,
           .i64 x20, .i64 s0, .i64 x22] tailPost) :
    (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 39
        [.i64 (BitVec.ofNat 64 n1), .i64 (BitVec.ofNat 64 n2), .i64 (BitVec.ofNat 64 zz),
         .i64 (BitVec.ofNat 64 tmp), .i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 N),
         .i64 x22, .i64 (BitVec.ofNat 64 n), .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1,
         .i64 x23, .i64 x20, .i64 s0] tailPost := by
  subst eH4
  have hzm : zz < 260 := by omega
  have hwl1 := hWlt n1
  have hwl2 := hWlt n2
  -- the model's arrays after the pass: `W'`, `P'`, and the heap `H5` after the push
  obtain ⟨W', hW'⟩ : ∃ W', W' = W.set! (N + 1) (addWeights W[n1]! W[n2]!) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = (P.set! n1 (N + 1)).set! n2 (N + 1) := ⟨_, rfl⟩
  obtain ⟨H5, hH5⟩ : ∃ H5, H5 = (Hd.set! zz tmp).set! (n - 1) (N + 1) := ⟨_, rfl⟩
  rw [← hW', ← hP', ← hH5] at hk18 hk43
  have hrelA : Rel (Hm.set zz (BitVec.ofNat 32 tmp)) (Hd.set! zz tmp) (n - 2) :=
    hHrel.set zz tmp (by omega) (by omega)
  have hrelB : Rel ((Hm.set zz (BitVec.ofNat 32 tmp)).set (n - 1) (BitVec.ofNat 32 (N + 1)))
      H5 (n - 1) := by
    have := hrelA.set_succ (N + 1) (by simp; omega) (by simp; omega)
    rw [show n - 2 + 1 = n - 1 by omega] at this
    rw [hH5]
    exact this
  have hH5N : ∀ k, k ≤ n - 1 → H5[k]! ≤ N + 1 := by
    intro k hk
    rw [hH5, getElem!_set!, getElem!_set!]
    split
    · omega
    · split
      · omega
      · rename_i hne1 hne2
        have : k ≤ n - 2 := by
          refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (by omega)
            (fun he => hne1 ⟨by omega, by rw [Array.size_set!]; omega⟩))
        have := hHN k this
        omega
  have hH5s : H5.size = Hd.size := by rw [hH5]; simp
  have hH50 : H5[0]! = 0 := by
    rw [hH5, getElem!_set!, getElem!_set!, if_neg (fun h => by omega), if_neg (fun h => by omega)]
    exact hH0
  have hH5n : H5[n - 1]! = N + 1 := by
    rw [hH5, getElem!_set!, if_pos ⟨rfl, by rw [Array.size_set!]; omega⟩]
  have hWrel' : Rel (Wm.set (N + 1) (BitVec.ofNat 32 (addWeights W[n1]! W[n2]!))) W' (N + 1) := by
    rw [hW']; exact hWrel.set_succ _ (by omega) (by omega)
  have hW'get : ∀ k : Nat, W'[k]! = if k = N + 1 then addWeights W[n1]! W[n2]! else W[k]! := by
    intro k
    rw [hW', getElem!_set!]
    by_cases hk : k = N + 1
    · rw [if_pos ⟨hk.symm, hWs⟩, if_pos hk]
    · rw [if_neg (fun h => hk h.1.symm), if_neg hk]
  have hW'lt : ∀ k : Nat, W'[k]! < 2 ^ 31 := by
    intro k; rw [hW'get]; split
    · exact hwc
    · exact hWlt k
  have hW'0 : W'[0]! = 0 := by rw [hW'get, if_neg (by omega)]; exact hW0
  have hW'N : W'[N + 1]! = addWeights W[n1]! W[n2]! := by rw [hW'get, if_pos rfl]
  have hPrel' : ParRel (((Pm.set n2 (BitVec.ofNat 32 (N + 1))).set n1
      (BitVec.ofNat 32 (N + 1))).set (N + 1) 0xffffffff#32) P' (N + 1) := by
    rw [hP']; exact hPrel.merge n1 n2 h1 h2 hPN hPs (by omega)
  -- block 17: `UPHEAP`'s last write, then `nHeap > 1`?
  have h17 : ∀ Hum : List (BitVec 32), Hum.length = 260 →
      Rel Hum (upLoop W' (N + 1) H5 (n - 1)).1 (n - 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full
          (wordsBytes (Wm.set (N + 1) (BitVec.ofNat 32 (addWeights W[n1]! W[n2]!)))) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hum) ∗
       ptsTo (allocaBase 0) .full (wordsBytes (((Pm.set n2 (BitVec.ofNat 32 (N + 1))).set n1
          (BitVec.ofNat 32 (N + 1))).set (N + 1) 0xffffffff#32)) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 17
          [.i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 (n - 1)),
           .i64 (BitVec.ofNat 64 (upLoop W' (N + 1) H5 (n - 1)).2),
           .i64 (BitVec.ofNat 64 (N + 1)), .i64 (BitVec.ofNat 64 N), .i64 x22, .i64 x21, .i64 x19,
           .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
    intro Hum hHum hrelU
    obtain ⟨u1, u2, u3, u4, u5⟩ := upLoop_facts W' (N + 1) (N + 1) hW'0 (n - 1) H5 (n - 1)
      (by omega) (Nat.le_refl _) (by omega) hH50 hH5N
    have hH6 : upHeap H5 W' (n - 1) = (upLoop W' (N + 1) H5 (n - 1)).1.set!
        (upLoop W' (N + 1) H5 (n - 1)).2 (N + 1) := by
      rw [upHeap_eq, hH5n]
      rfl
    have hrel6 : Rel (Hum.set (upLoop W' (N + 1) H5 (n - 1)).2 (BitVec.ofNat 32 (N + 1)))
        (upHeap H5 W' (n - 1)) (n - 1) := by
      rw [hH6]; exact hrelU.set _ _ (by omega) (by omega)
    iStart as ⟨hWr, hHr, hPr, hR⟩
    wp_steps
    simp only [ofNat_shl2, addr_merge, trunc_ofNat64]
    iFocus hHr at 4 * (upLoop W' (N + 1) H5 (n - 1)).2, 4 as [hh hhback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Hum _ (by omega)]
    simp only [addr_merge]
    wp_steps
    iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 (N + 1))) %(leBytes32_length _) hh
    rw [wordsBytes_set Hum _ _ (by omega)]
    wp_branch hbr
    · rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hle : n ≤ 2 := of_decide_eq_true hbr
      iApply (hk43 (by omega) _ _ _ (by simp [hWm]) (by simp [hHum]) (by simp [hPm]) hWrel'
        hrel6 hPrel')
      iFrame
    · rw [conditionHolds_LE_subPState, sle_ofNat64 _ _ (by omega) (by omega)] at hbr
      have hgt : ¬ n ≤ 2 := of_decide_eq_false hbr
      iApply (hk18 (by omega) _ _ _ (by simp [hWm]) (by simp [hHum]) (by simp [hPm]) hWrel'
        hrel6 hPrel')
      iFrame
  iStart as ⟨hWr, hHr, hPr, hR⟩
  wp_steps
  simp only [ofNat_shl2, addr_merge]
  iFocusRo hWr at 4 * n1, 4 as [hw hwback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Wm _ (by omega), hWrel _ h1.2]
  simp only [addr_merge]
  wp_step
  iApplyWand hwback hw as hWr
  wp_steps
  simp only [trunc_ofNat64, sext_ofNat32 n2 (by omega), ofNat_shl2, addr_merge]
  iFocusRo hWr at 4 * n2, 4 as [hw hwback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Wm _ (by omega), hWrel _ h2.2]
  simp only [addr_merge]
  wp_step
  iApplyWand hwback hw as hWr
  wp_steps
  -- the second `DOWNHEAP`'s last write, `heap[zz] = tmp`
  simp only [trunc_ofNat64, ofNat_shl2, addr_merge]
  iFocus hHr at 4 * zz, 4 as [hh hhback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Hm zz (by omega)]
  simp only [addr_merge]
  wp_steps
  iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 tmp)) %(leBytes32_length _) hh
  rw [wordsBytes_set Hm zz _ (by omega)]
  -- `heap[nHeap] = N + 1`
  simp only [ofNat_lsr1 (n - 1) (by omega), ofNat_add_one, ofNat_shl2, addr_merge, trunc_ofNat64]
  iFocus hhback at 4 * (n - 1), 4 as [hh hhback]
  · rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_get! _ (n - 1) (by simp; omega)]
  simp only [addr_merge]
  wp_steps
  iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 (N + 1))) %(leBytes32_length _) hh
  rw [wordsBytes_set _ (n - 1) _ (by simp; omega)]
  -- `parent[n2] = N + 1`
  simp only [trunc_ofNat64, sext_ofNat32 n2 (by omega), ofNat_shl2]
  iFocus hPr at 4 * n2, 4 as [hp hpback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Pm n2 (by omega)]
  wp_steps
  iSpecialize hpback with (leBytes32 (BitVec.ofNat 32 (N + 1))) %(leBytes32_length _) hp
  rw [wordsBytes_set Pm n2 _ (by omega)]
  -- `heap[nHeap / 2]`
  have hq := hH5N ((n - 1) / 2) (by omega)
  simp only [ofNat_shl2, addr_merge]
  iFocusRo hhback at 4 * ((n - 1) / 2), 4 as [hh hhback]
  · rw [wordsBytes_length, List.length_set, List.length_set]; omega
  rw [wordsBytes_get! _ ((n - 1) / 2) (by rw [List.length_set, List.length_set]; omega),
    hrelB ((n - 1) / 2) (by omega)]
  simp only [addr_merge]
  wp_step
  iApplyWand hhback hh as hHr
  rw [sext_ofNat32 _ (by omega)]
  wp_steps
  -- `parent[n1] = N + 1`
  simp only [ofNat_shl2, trunc_ofNat64]
  iFocus hpback at 4 * n1, 4 as [hp hpback]
  · rw [wordsBytes_length, List.length_set]; omega
  rw [wordsBytes_get! _ n1 (by rw [List.length_set]; omega)]
  wp_steps
  iSpecialize hpback with (leBytes32 (BitVec.ofNat 32 (N + 1))) %(leBytes32_length _) hp
  rw [wordsBytes_set _ n1 _ (by rw [List.length_set]; omega)]
  -- `weight[N + 1] = ADDWEIGHTS(weight[n1], weight[n2])`
  simp only [conditionHolds_HI_subPState, addw_word _ _ hwl1 hwl2, ofNat_shl2, addr_merge]
  iFocus hWr at 4 * (N + 1), 4 as [hw hwback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Wm (N + 1) (by omega)]
  simp only [addr_merge]
  wp_steps
  iSpecialize hwback with (leBytes32 (BitVec.ofNat 32 (addWeights W[n1]! W[n2]!)))
    %(leBytes32_length _) hw
  rw [wordsBytes_set Wm (N + 1) _ (by omega)]
  -- the weight of `heap[nHeap / 2]`
  simp only [ofNat_shl2, addr_merge]
  iFocusRo hwback at 4 * H5[(n - 1) / 2]!, 4 as [hw hwback]
  · rw [wordsBytes_length, List.length_set]; omega
  rw [wordsBytes_get! _ _ (by rw [List.length_set]; omega), hWrel' _ hq]
  simp only [addr_merge]
  wp_step
  iApplyWand hwback hw as hWr
  wp_steps
  -- `parent[N + 1] = -1`
  simp only [ofNat_shl2, hx22]
  iFocus hpback at 4 * (N + 1), 4 as [hp hpback]
  · rw [wordsBytes_length, List.length_set, List.length_set]; omega
  rw [wordsBytes_get! _ (N + 1) (by rw [List.length_set, List.length_set]; omega)]
  wp_steps
  iSpecialize hpback with (leBytes32 0xffffffff#32) %(leBytes32_length _) hp
  rw [wordsBytes_set _ (N + 1) _ (by rw [List.length_set, List.length_set]; omega)]
  have hWq := hW'lt H5[(n - 1) / 2]!
  rw [← hW'N]
  wp_branch hbr
  · -- no move: `UPHEAP` stops at once (block 16)
    rw [conditionHolds_GE_subPState, sle_ofNat32 _ _ (by omega) (hW'lt _)] at hbr
    have hge : ¬ W'[N + 1]! < W'[H5[(n - 1) / 2]!]! := by
      have := of_decide_eq_true hbr; omega
    have hdone : upLoop W' (N + 1) H5 (n - 1) = (H5, n - 1) :=
      forIn_loop_done _ _ _ (by simp only [upBody, hge, ↓reduceIte]; rfl)
    rw [hW'N]
    wp_steps
    simp only [ofNat_sub_one n (by omega) (by omega)]
    wp_jump
    have h := h17 ((Hm.set zz (BitVec.ofNat 32 tmp)).set (n - 1) (BitVec.ofNat 32 (N + 1)))
      (by simp [hHm]) (by rw [hdone]; exact hrelB)
    rw [hdone] at h
    iApply (h)
    iFrame
  · -- `UPHEAP` moves `heap[nHeap / 2]` down (blocks 40-42)
    rw [conditionHolds_GE_subPState, sle_ofNat32 _ _ (by omega) (hW'lt _)] at hbr
    have hlt : W'[N + 1]! < W'[H5[(n - 1) / 2]!]! := by
      have := of_decide_eq_false hbr; omega
    rw [hW'N]
    wp_steps
    have hwc32 : addWeights W[n1]! W[n2]! < 2 ^ 32 := by omega
    simp only [ofNat_sub_one n (by omega) (by omega), trunc_ofNat64,
      zext_ofNat32 _ (show H5[(n - 1) / 2]! < 2 ^ 32 by omega), zext_ofNat32 _ hwc32]
    wp_jump
    have hup := up2_loop (BitVec.ofNat 64 n) (BitVec.ofNat 64 (n - 1)) (BitVec.ofNat 64 N) x22 x21
      x19 x26 x28 s1 x23 x20 s0 W' (Wm.set (N + 1) (BitVec.ofNat 32 (addWeights W[n1]! W[n2]!)))
      (n - 1) (N + 1) (N + 1) (by simp [hWm]) (by omega) (fun k _ => hW'lt k) hW'0 hWrel'
      (Nat.le_refl _) (by omega)
      (ptsTo (allocaBase 0) .full (wordsBytes (((Pm.set n2 (BitVec.ofNat 32 (N + 1))).set n1
          (BitVec.ofNat 32 (N + 1))).set (N + 1) 0xffffffff#32)) ∗ R)
      (n - 1) H5 ((Hm.set zz (BitVec.ofNat 32 tmp)).set (n - 1) (BitVec.ofNat 32 (N + 1)))
      (Nat.le_refl _) (by omega) (by simp [hHm]) hH50 hH5N hrelB hlt
      (fun Hm' hHm' hrel' => h17 Hm' hHm' hrel')
    rw [hW'N] at hup
    iApply (hup)
    iFrame


/-- `downHeap` from the hole 1 is its loop and the final write. -/
theorem downHeap_loop (H W : Array Nat) (n : Nat) :
    downHeap H W n 1 = (downLoop W n H[1]! H 1).1.set! (downLoop W n H[1]! H 1).2 H[1]! := by
  rw [downHeap_eq]
  rfl

/-- `downHeap` of a heap of at most one element, from the hole 1, writes the hole back. -/
theorem downHeap_small (H W : Array Nat) (n : Nat) (hn : n ≤ 1) :
    downHeap H W n 1 = H.set! 1 H[1]! := by
  rw [downHeap_loop]
  have hdone : downLoop W n H[1]! H 1 = (H, 1) :=
    forIn_loop_done _ _ _ (by rw [downStep_eq]; simp only [show 1 * 2 > n by omega, ↓reduceIte])
  rw [hdone]

/-- Block 28 and what follows it up to block 39 (`huffman.c:101-102`): the first `DOWNHEAP`'s
last write `heap[zz1] = tmp1`, the second root `n2 = heap[1]` taken out with
`heap[1] = heap[nHeap]`, and the second `DOWNHEAP` (blocks 29, or 30-38 through `down2_loop`),
for `nHeap = n ≥ 3`; then `merge_tail`. -/
theorem merge_mid {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64)
    (hx22 : BitVec.truncate 32 x22 = 0xffffffff#32)
    (W P Hd1 H2 H3 : Array Nat) (N n n1 n2 zz1 tmp1 : Nat) (Wm Pm Hm : List (BitVec 32))
    (eH2 : H2 = Hd1.set! zz1 tmp1) (en2 : n2 = H2[1]!) (eH3 : H3 = H2.set! 1 H2[n - 1]!)
    (hn : 3 ≤ n) (hn259 : n < 259) (hN : N + 1 < 516)
    (hWs : N + 1 < W.size) (hPs : N + 1 < P.size) (hHs : n < Hd1.size)
    (hWm : Wm.length = 516) (hPm : Pm.length = 516) (hHm : Hm.length = 260)
    (hWlt : ∀ k : Nat, W[k]! < 2 ^ 31) (hW0 : W[0]! = 0)
    (h1 : 1 ≤ n1 ∧ n1 ≤ N) (h2 : 1 ≤ n2 ∧ n2 ≤ N) (hPN : P[N + 1]! = 0)
    (hz1 : 1 ≤ zz1) (hzn : zz1 ≤ n - 1) (htmp : tmp1 ≤ N)
    (hH0 : Hd1[0]! = 0) (hHN : ∀ k, k ≤ n - 1 → Hd1[k]! ≤ N)
    (hwc : addWeights W[n1]! W[n2]! < 2 ^ 31)
    (hWrel : Rel Wm W N) (hPrel : ParRel Pm P N) (hHrel : Rel Hm Hd1 (n - 1)) (R : SepProp)
    (hk18 : ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 →
      Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (N + 1) →
      Rel Hm' (upHeap ((downHeap H3 W (n - 2) 1).set!  (n - 1) (N + 1))
        (W.set! (N + 1) (addWeights W[n1]! W[n2]!)) (n - 1)) (n - 1) →
      ParRel Pm' ((P.set! n1 (N + 1)).set! n2 (N + 1)) (N + 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
          [.i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 (N + 1)), .i64 x22, .i64 x21,
           .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost) :
    (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 28
        [.i64 (BitVec.ofNat 64 zz1), .i64 (BitVec.ofNat 64 tmp1), .i64 (BitVec.ofNat 64 n),
         .i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 (n - 2)), .i64 (BitVec.ofNat 64 n1),
         .i64 (BitVec.ofNat 64 N), .i64 x22, .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1,
         .i64 x23, .i64 x20, .i64 s0] tailPost := by
  have hrel2 : Rel (Hm.set zz1 (BitVec.ofNat 32 tmp1)) H2 (n - 1) := by
    rw [eH2]; exact hHrel.set zz1 tmp1 (by omega) (by omega)
  have hH2s : H2.size = Hd1.size := by rw [eH2]; simp
  have hH2N : ∀ k, k ≤ n - 1 → H2[k]! ≤ N := by
    intro k hk
    rw [eH2, getElem!_set!]
    split
    · exact htmp
    · exact hHN k hk
  have hH20 : H2[0]! = 0 := by
    rw [eH2, getElem!_set!, if_neg (fun h => by omega)]; exact hH0
  have htmp2 := hH2N (n - 1) (Nat.le_refl _)
  have hrel3 : Rel ((Hm.set zz1 (BitVec.ofNat 32 tmp1)).set 1 (BitVec.ofNat 32 H2[n - 1]!)) H3
      (n - 1) := by
    rw [eH3]; exact hrel2.set 1 H2[n - 1]! (by omega) (by simp; omega)
  have hH3s : H3.size = Hd1.size := by rw [eH3, Array.size_set!, hH2s]
  have hH3N : ∀ k, k ≤ n - 1 → H3[k]! ≤ N := by
    intro k hk
    rw [eH3, getElem!_set!]
    split
    · exact htmp2
    · exact hH2N k hk
  have hH30 : H3[0]! = 0 := by
    rw [eH3, getElem!_set!, if_neg (fun h => by omega)]; exact hH20
  have hH31 : H3[1]! = H2[n - 1]! := by
    rw [eH3, getElem!_set!, if_pos ⟨rfl, by omega⟩]
  have htail := fun (Hd : Array Nat) (zz : Nat) (Hm4 : List (BitVec 32)) (eH4 : downHeap H3 W (n - 2) 1 = Hd.set! zz H2[n - 1]!) (hz1 : 1 ≤ zz) (hzn : zz ≤ n - 2 ∨ zz = 1) (hHs4 : n < Hd.size) (hHm4 : Hm4.length = 260) (hH04 : Hd[0]! = 0) (hHN4 : ∀ k, k ≤ n - 2 → Hd[k]! ≤ N) (hrel4 : Rel Hm4 Hd (n - 2)) =>
    merge_tail (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase) (post := post)
      (tailPost := tailPost) x22 x21 x19 x26 x28 s1 x23 x20 s0 hx22 W P Hd
      (downHeap H3 W (n - 2) 1) N n n1 n2 zz H2[n - 1]! Wm Pm Hm4 eH4 (by omega) hn259 hN hWs hPs
      hHs4 hWm hPm hHm4 hWlt hW0 h1 h2 hPN hz1 hzn htmp2 hH04 hHN4 hwc hWrel hPrel hrel4 R
      (fun _ => hk18) (fun h => absurd h (by omega))
  iStart as ⟨hWr, hHr, hPr, hR⟩
  wp_steps
  -- the first `DOWNHEAP`'s last write, `heap[zz1] = tmp1`
  simp only [trunc_ofNat64, sext_ofNat32 zz1 (by omega), ofNat_shl2, addr_merge]
  iFocus hHr at 4 * zz1, 4 as [hh hhback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Hm zz1 (by omega)]
  simp only [addr_merge]
  wp_steps
  iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 tmp1)) %(leBytes32_length _) hh
  rw [wordsBytes_set Hm zz1 _ (by omega)]
  -- `heap[nHeap]` and `n2 = heap[1]`
  simp only [ofNat_shl2, addr_merge]
  iFocusRo hhback at 4 * (n - 1), 4 as [hh hhback]
  · rw [wordsBytes_length, List.length_set]; omega
  rw [wordsBytes_get! _ (n - 1) (by rw [List.length_set]; omega), hrel2 (n - 1) (Nat.le_refl _)]
  simp only [addr_merge]
  wp_step
  iApplyWand hhback hh as hHr
  wp_steps
  iFocusRo hHr at 4 * 1, 4 as [hh hhback]
  · rw [wordsBytes_length, List.length_set]; omega
  rw [wordsBytes_get! _ 1 (by rw [List.length_set]; omega), hrel2 1 (by omega)]
  simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
  wp_step
  iApplyWand hhback hh as hHr
  wp_steps
  -- `heap[1] = heap[nHeap]`
  iFocus hHr at 4 * 1, 4 as [hh hhback]
  · rw [wordsBytes_length, List.length_set]; omega
  rw [wordsBytes_get! _ 1 (by rw [List.length_set]; omega)]
  simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
  wp_steps
  iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H2[n - 1]!)) %(leBytes32_length _) hh
  rw [wordsBytes_set _ 1 _ (by rw [List.length_set]; omega)]
  have hn2N := hH2N 1 (by omega)
  simp only [zext_ofNat32 _ (show H2[n - 1]! < 2 ^ 32 by omega),
    zext_ofNat32 _ (show H2[1]! < 2 ^ 32 by omega)]
  rw [← en2]
  wp_branch hbr
  · -- `nHeap ≠ 3`: the second `DOWNHEAP` runs (blocks 30-38)
    rw [conditionHolds_NE_subPState] at hbr
    have hn3 : n ≠ 3 := by
      intro h
      subst h
      exact absurd hbr (by decide)
    have h38 : ∀ Hm' : List (BitVec 32), Hm'.length = 260 →
        Rel Hm' (downLoop W (n - 2) H2[n - 1]! H3 1).1 (n - 2) →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
         ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 38
            [.i64 (BitVec.ofNat 64 (downLoop W (n - 2) H2[n - 1]! H3 1).2),
             .i64 (BitVec.ofNat 64 n1), .i64 (BitVec.ofNat 64 n2), .i64 (BitVec.ofNat 64 H2[n - 1]!),
             .i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 N), .i64 x22,
             .i64 (BitVec.ofNat 64 n), .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23,
             .i64 x20, .i64 s0] tailPost := by
      intro Hm' hHm' hrel'
      obtain ⟨d1, d2, d3, d4, d5⟩ := downLoop_facts W (n - 2) H2[n - 1]! N (n - 2 - 1) 1 H3 rfl
        (Nat.le_refl _) (by omega) (by omega) (fun k hk => hH3N k (by omega))
      have heq : downHeap H3 W (n - 2) 1 = (downLoop W (n - 2) H2[n - 1]! H3 1).1.set!
          (downLoop W (n - 2) H2[n - 1]! H3 1).2 H2[n - 1]! := by
        rw [downHeap_loop, hH31]
      iStart as ⟨hWr, hHr, hPr, hR⟩
      wp_steps
      simp only [sbfm_ofNat _ (show (downLoop W (n - 2) H2[n - 1]! H3 1).2 < 2 ^ 31 by omega)]
      wp_jump
      iApply (htail _ _ Hm' heq (by omega) (Or.inl d5) (by rw [d1]; omega) hHm' (by rw [d2]; exact hH30)
        d3 hrel')
      iFrame
    wp_steps
    have hq := hH2N (n - 1) (Nat.le_refl _)
    simp only [trunc_ofNat64, sext_ofNat32 _ (show H2[n - 1]! < 2 ^ 31 by omega), ofNat_shl2,
      addr_merge]
    iFocusRo hWr at 4 * H2[n - 1]!, 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq]
    simp only [addr_merge]
    wp_step
    iApplyWand hwback hw as hWr
    wp_steps
    simp only [zext_ofNat32 _ (show W[H2[n - 1]!]! < 2 ^ 32 by have := hWlt H2[n - 1]!; omega)]
    wp_jump
    rw [show BitVec.zeroExtend 64 2#32 = BitVec.ofNat 64 (2 * 1) from by decide,
      show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from by decide]
    iApply (down2_loop (BitVec.ofNat 64 n1) (BitVec.ofNat 64 n2) (BitVec.ofNat 64 (n - 1))
      (BitVec.ofNat 64 N) x22 (BitVec.ofNat 64 n) x21 x19 x26 x28 s1 x23 x20 s0 W Wm (n - 2) N
      H2[n - 1]! hWm (by omega) (fun k _ => hWlt k) hWrel hq (by omega)
      (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) 1 H3
      ((Hm.set zz1 (BitVec.ofNat 32 tmp1)).set 1 (BitVec.ofNat 32 H2[n - 1]!)) (Nat.le_refl _)
      (by omega) (by omega) (by simp [hHm]) (fun k hk => hH3N k (by omega)) (hrel3.mono (by omega))
      h38)
    iFrame
  · -- `nHeap = 3`: the second `DOWNHEAP` has one element (block 29)
    rw [conditionHolds_NE_subPState] at hbr
    have hn3 : n = 3 := by
      have := of_decide_eq_false (show decide (BitVec.ofNat 64 n ≠ 3#64) = false by
        simp only [ne_eq] at hbr ⊢; simpa using hbr)
      exact ofNat64_inj n 3 (by omega) (by omega) (by simpa using this)
    wp_steps
    wp_jump
    rw [show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from by decide]
    iApply (htail H3 1 _ (by rw [downHeap_small H3 W (n - 2) (by omega), hH31])
      (Nat.le_refl _) (Or.inr rfl) (by omega) (by simp [hHm]) hH30
      (fun k hk => hH3N k (by omega)) (hrel3.mono (by omega)))
    iFrame


theorem ofNat_sub64 (n k : Nat) (hk : k ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `mergeStep` with its intermediate heaps named as `merge_mid` and `merge_tail` take them. -/
theorem mergeStep_unfold (W : Array Nat) (N n : Nat) (H P : Array Nat) (hn : 2 ≤ n) :
    mergeStep W N n H P =
      (W.set! (N + 1) (addWeights W[H[1]!]! W[(downHeap (H.set! 1 H[n]!) W (n - 1) 1)[1]!]!),
       N + 1, n - 1,
       upHeap ((downHeap ((downHeap (H.set! 1 H[n]!) W (n - 1) 1).set! 1
           (downHeap (H.set! 1 H[n]!) W (n - 1) 1)[n - 1]!) W (n - 2) 1).set! (n - 1) (N + 1))
         (W.set! (N + 1) (addWeights W[H[1]!]! W[(downHeap (H.set! 1 H[n]!) W (n - 1) 1)[1]!]!))
         (n - 1),
       (P.set! H[1]! (N + 1)).set! (downHeap (H.set! 1 H[n]!) W (n - 1) 1)[1]! (N + 1)) := by
  have e1 : n - 1 - 1 = n - 2 := by omega
  have e2 : n - 2 + 1 = n - 1 := by omega
  simp only [mergeStep, e1, e2]

/-- The heap's entries at `1 .. nHeap` are roots, nodes `1 .. nNodes`. -/
theorem MInv.heap_le {α T : Nat} {w0 W : Array Nat} {N n : Nat} {H P : Array Nat}
    (h : MInv α T w0 W N n H P) (k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 ≤ H[k]! ∧ H[k]! ≤ N := by
  have hc : 0 < cnt H n H[k]! := (cnt_pos_iff H n H[k]!).mpr ⟨k, hk1, hkn, rfl⟩
  rw [h.roots] at hc
  by_cases hr : IsRoot N P H[k]!
  · exact ⟨hr.1, hr.2.1⟩
  · rw [if_neg hr] at hc; omega

/-- Blocks 18, 19 and 26, the start of a pass of the merge loop (`huffman.c:101`), from a state
with the invariant `MInv` and `nHeap = n ≥ 2`: `n1 = heap[1]`, `heap[1] = heap[nHeap]`, and the
first `DOWNHEAP` (its one-element case, block 26, or `down1_loop`); then `merge_mid` or
`merge_tail`. The pass ends at the loop's head (block 18) with the model's `mergeStep` when
`nHeap - 1 ≥ 2`, else at the loop's exit (block 43). -/
theorem merge_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64)
    (hx22 : BitVec.truncate 32 x22 = 0xffffffff#32)
    (α T : Nat) (w0 : Array Nat) (hα258 : α ≤ 258) (hT : T + α ≤ 2 ^ 23)
    (W : Array Nat) (N n : Nat) (H P : Array Nat) (h : MInv α T w0 W N n H P) (hn : 2 ≤ n)
    (Wm Hm Pm : List (BitVec 32)) (hWm : Wm.length = 516) (hHm : Hm.length = 260)
    (hPm : Pm.length = 516) (hWrel : Rel Wm W N) (hHrel : Rel Hm H n) (hPrel : ParRel Pm P N)
    (R : SepProp)
    (hk18 : 2 ≤ n - 1 → ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 →
      Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' (mergeStep W N n H P).1 (N + 1) → Rel Hm' (mergeStep W N n H P).2.2.2.1 (n - 1) →
      ParRel Pm' (mergeStep W N n H P).2.2.2.2 (N + 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
          [.i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 (N + 1)), .i64 x22, .i64 x21,
           .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost)
    (hk43 : n - 1 ≤ 1 → ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 →
      Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' (mergeStep W N n H P).1 (N + 1) → Rel Hm' (mergeStep W N n H P).2.2.2.1 (n - 1) →
      ParRel Pm' (mergeStep W N n H P).2.2.2.2 (N + 1) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 43
          [.i64 (BitVec.ofNat 64 N), .i64 x21, .i64 x19, .i64 x26, .i64 x28, .i64 s1, .i64 x23,
           .i64 x20, .i64 s0, .i64 x22] tailPost) :
    (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
        [.i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 N), .i64 x22, .i64 x21, .i64 x19,
         .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
  -- the invariant's facts
  have hcount := h.count
  have hle := h.hle
  have hNα : N + 1 < 516 := by omega
  have hHs := h.hsize
  have hWs := h.wsize
  have hPs := h.psize
  have hHN : ∀ k, k ≤ n → H[k]! ≤ N := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; rw [h.heap0]; omega
    · exact (h.heap_le k (by omega) hk).2
  have hn1 := h.heap_le 1 (Nat.le_refl _) (by omega)
  have hPN : P[N + 1]! = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have := h.valid (N + 1) hne
    omega
  -- the next state's invariant, for the new weight's bound
  have hnext := mergeStep_inv α T w0 W N n H P hα258 hT h (by omega) (mergeStep W N n H P).1
    (mergeStep W N n H P).2.1 (mergeStep W N n H P).2.2.1 (mergeStep W N n H P).2.2.2.1
    (mergeStep W N n H P).2.2.2.2 rfl
  have hwc := hnext.wlt (N + 1)
  rw [mergeStep_unfold W N n H P hn] at hk18 hk43 hwc
  dsimp only at hk18 hk43 hwc
  rw [getElem!_set!, if_pos ⟨rfl, by omega⟩] at hwc
  -- the first `DOWNHEAP`
  generalize eH1 : H.set! 1 H[n]! = H1 at hk18 hk43 hwc
  have hH1s : H1.size = H.size := by rw [← eH1, Array.size_set!]
  have hH1N : ∀ k, k ≤ n - 1 → H1[k]! ≤ N := by
    intro k hk
    rw [← eH1, getElem!_set!]
    split
    · exact hHN n (Nat.le_refl _)
    · exact hHN k (by omega)
  have hH10 : H1[0]! = 0 := by
    rw [← eH1, getElem!_set!, if_neg (fun h => by omega)]; exact h.heap0
  have hH11 : H1[1]! = H[n]! := by
    rw [← eH1, getElem!_set!, if_pos ⟨rfl, by omega⟩]
  -- `n2`, a node: it is a root `DOWNHEAP` keeps in the heap
  have hn2 : 1 ≤ (downHeap H1 W (n - 1) 1)[1]! ∧ (downHeap H1 W (n - 1) 1)[1]! ≤ N := by
    obtain ⟨_, _, hc, _⟩ := pop_spec H W n (by omega) (by omega) h.order
    rw [eH1] at hc
    have hp : 0 < cnt (downHeap H1 W (n - 1) 1) (n - 1) (downHeap H1 W (n - 1) 1)[1]! :=
      (cnt_pos_iff _ _ _).mpr ⟨1, Nat.le_refl _, by omega, rfl⟩
    have hc2 := hc (downHeap H1 W (n - 1) 1)[1]!
    have hp2 : 0 < cnt H n (downHeap H1 W (n - 1) 1)[1]! := by omega
    obtain ⟨k, hk1, hkn, hk⟩ := (cnt_pos_iff _ _ _).mp hp2
    rw [← hk]
    exact h.heap_le k hk1 hkn
  have hWlt : ∀ k : Nat, W[k]! < 2 ^ 31 := h.wlt
  have hrel1 : Rel (Hm.set 1 (BitVec.ofNat 32 H[n]!)) H1 (n - 1) := by
    rw [← eH1]; exact (hHrel.set 1 H[n]! (by omega) (by omega)).mono (by omega)
  have hHn := hHN n (Nat.le_refl _)
  iStart as ⟨hWr, hHr, hPr, hR⟩
  wp_steps
  -- `heap[nHeap]`
  simp only [ofNat_shl2, addr_merge]
  iFocusRo hHr at 4 * n, 4 as [hh hhback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Hm n (by omega), hHrel n (Nat.le_refl _)]
  simp only [addr_merge]
  wp_step
  iApplyWand hhback hh as hHr
  wp_steps
  -- `n1 = heap[1]`
  iFocusRo hHr at 4 * 1, 4 as [hh hhback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Hm 1 (by omega), hHrel 1 (by omega)]
  simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
  wp_step
  iApplyWand hhback hh as hHr
  wp_steps
  -- `heap[1] = heap[nHeap]`
  iFocus hHr at 4 * 1, 4 as [hh hhback]
  · rw [wordsBytes_length]; omega
  rw [wordsBytes_get! Hm 1 (by omega)]
  simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
  wp_steps
  iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[n]!)) %(leBytes32_length _) hh
  rw [wordsBytes_set Hm 1 _ (by omega)]
  simp only [zext_ofNat32 _ (show H[n]! < 2 ^ 32 by omega),
    sext_ofNat32 _ (show H[1]! < 2 ^ 31 by omega), ofNat_sub_one n (by omega) (by omega)]
  wp_branch hbr
  · -- `nHeap = 2`: the first `DOWNHEAP` has one element (block 26)
    rw [conditionHolds_LS_subPState] at hbr
    have hn2e : n = 2 := by
      have := of_decide_eq_true hbr
      rw [BitVec.le_def] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hd1 : downHeap H1 W (n - 1) 1 = H1.set! 1 H[n]! := by
      rw [downHeap_small H1 W (n - 1) (by omega), hH11]
    have hsz1 : 1 < (H1.set! 1 H[n]!).size := by
      rw [Array.size_set!, hH1s, h.hsize]; omega
    have hn2v : (downHeap H1 W (n - 1) 1)[1]! = H[n]! := by
      rw [hd1, getElem!_set!, if_pos ⟨rfl, by rw [hH1s]; omega⟩]
    have hH30 : ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!)[0]! = 0 := by
      rw [getElem!_set!, if_neg (fun h => by omega), hd1, getElem!_set!,
        if_neg (fun h => by omega), hH10]
    have hH31 : ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!)[1]! =
        H[n]! := by
      rw [hd1, getElem!_set!, if_pos ⟨rfl, hsz1⟩, getElem!_set!,
        if_pos ⟨by omega, by rw [hH1s]; omega⟩]
    have hH3s : ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!).size =
        α + 2 := by
      rw [Array.size_set!, hd1, Array.size_set!, hH1s, h.hsize]
    wp_steps
    -- block 26: `heap[1] = heap[nHeap]` again, then `heap[zz] = tmp` of the one-element
    -- `DOWNHEAP`
    simp only [trunc_ofNat64]
    iFocus hhback at 4 * 1, 4 as [hh hhback]
    · rw [wordsBytes_length, List.length_set]; omega
    rw [wordsBytes_get! _ 1 (by rw [List.length_set]; omega)]
    simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
    wp_steps
    iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[n]!)) %(leBytes32_length _) hh
    rw [wordsBytes_set _ 1 _ (by rw [List.length_set]; omega)]
    simp only [ofNat_shl2, addr_merge]
    iFocusRo hhback at 4 * (n - 1), 4 as [hh hhback]
    · rw [wordsBytes_length, List.length_set, List.length_set]; omega
    rw [wordsBytes_get! _ (n - 1) (by rw [List.length_set, List.length_set]; omega),
      list_getElem!_set, if_pos ⟨by omega, by rw [List.length_set]; omega⟩]
    simp only [addr_merge]
    wp_step
    iApplyWand hhback hh as hHr
    wp_steps
    iFocus hHr at 4 * 1, 4 as [hh hhback]
    · rw [wordsBytes_length, List.length_set, List.length_set]; omega
    rw [wordsBytes_get! _ 1 (by rw [List.length_set, List.length_set]; omega)]
    simp only [addr_merge, Nat.reduceMul, Nat.reduceAdd]
    wp_steps
    iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 H[n]!)) %(leBytes32_length _) hh
    rw [wordsBytes_set _ 1 _ (by rw [List.length_set, List.length_set]; omega)]
    simp only [zext_ofNat32 _ (show H[n]! < 2 ^ 32 by omega)]
    wp_jump
    rw [show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from by decide]
    have hrel4 : Rel (((Hm.set 1 (BitVec.ofNat 32 H[n]!)).set 1 (BitVec.ofNat 32 H[n]!)).set 1
        (BitVec.ofNat 32 H[n]!))
        ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!) (n - 2) := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      rw [list_getElem!_set, if_neg (fun h => by omega), list_getElem!_set,
        if_neg (fun h => by omega), list_getElem!_set, if_neg (fun h => by omega),
        hHrel 0 (by omega), hH30, h.heap0]
    have ht := merge_tail (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
      (post := post) (tailPost := tailPost) x22 x21 x19 x26 x28 s1 x23 x20 s0 hx22 W P
      ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!)
      (downHeap ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!) W (n - 2) 1)
      N n H[1]! (downHeap H1 W (n - 1) 1)[1]! 1
      ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!)[1]!
      Wm Pm _ (downHeap_small _ W (n - 2) (by omega)) hn (by omega) hNα
      (by rw [h.wsize]; omega) (by rw [h.psize]; omega) (by rw [hH3s]; omega) hWm hPm
      (by simp [hHm]) hWlt h.weight0 hn1 hn2 hPN (Nat.le_refl _) (Or.inr rfl)
      (by rw [hH31]; exact hHn) hH30 (fun k hk => by rw [show k = 0 by omega, hH30]; omega)
      hwc hWrel hPrel hrel4 R (fun h => absurd h (by omega)) hk43
    rw [hH31, hn2v] at ht
    iApply (ht)
    iFrame
  · rw [conditionHolds_LS_subPState] at hbr
    have hn3 : 3 ≤ n := by
      have := of_decide_eq_false hbr
      rw [BitVec.le_def] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    -- block 19, then the first `DOWNHEAP`'s loop (`down1_loop`), then `merge_mid`
    have h28 : ∀ Hm' : List (BitVec 32), Hm'.length = 260 →
        Rel Hm' (downLoop W (n - 1) H[n]! H1 1).1 (n - 1) →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
         (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R)) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 28
            [.i64 (BitVec.ofNat 64 (downLoop W (n - 1) H[n]! H1 1).2),
             .i64 (BitVec.ofNat 64 H[n]!), .i64 (BitVec.ofNat 64 n),
             .i64 (BitVec.ofNat 64 (n - 1)), .i64 (BitVec.ofNat 64 (n - 2)),
             .i64 (BitVec.ofNat 64 H[1]!), .i64 (BitVec.ofNat 64 N), .i64 x22, .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
      intro Hm' hHm' hrel'
      obtain ⟨d1, d2, d3, d4, d5⟩ := downLoop_facts W (n - 1) H[n]! N (n - 1 - 1) 1 H1 rfl
        (Nat.le_refl _) (by omega) (by rw [hH1s, h.hsize]; omega) hH1N
      have heq : downHeap H1 W (n - 1) 1 = (downLoop W (n - 1) H[n]! H1 1).1.set!
          (downLoop W (n - 1) H[n]! H1 1).2 H[n]! := by
        rw [downHeap_loop, hH11]
      exact merge_mid x22 x21 x19 x26 x28 s1 x23 x20 s0 hx22 W P (downLoop W (n - 1) H[n]! H1 1).1
        (downHeap H1 W (n - 1) 1)
        ((downHeap H1 W (n - 1) 1).set! 1 (downHeap H1 W (n - 1) 1)[n - 1]!)
        N n H[1]! (downHeap H1 W (n - 1) 1)[1]! (downLoop W (n - 1) H[n]! H1 1).2 H[n]! Wm Pm Hm'
        heq rfl rfl hn3 (by omega) hNα (by rw [h.wsize]; omega) (by rw [h.psize]; omega)
        (by rw [d1, hH1s, h.hsize]; omega) hWm hPm hHm' hWlt h.weight0 hn1 hn2 hPN d4 d5 hHn
        (by rw [d2]; exact hH10) d3 hwc hWrel hPrel hrel' R (hk18 (by omega))
    have hd := down1_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
      (post := post) (tailPost := tailPost) (BitVec.ofNat 64 (n - 2)) (BitVec.ofNat 64 H[1]!)
      (BitVec.ofNat 64 N) x22 x21 x19 x26 x28 s1 x23 x20 s0 W Wm (n - 1) N H[n]! hWm (by omega)
      (fun k _ => hWlt k) hWrel hHn (by omega) (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) 1
      H1 (Hm.set 1 (BitVec.ofNat 32 H[n]!)) (Nat.le_refl _) (by omega)
      (by rw [hH1s, h.hsize]; omega) (by simp [hHm]) hH1N hrel1
    rw [show n - 1 + 1 = n by omega] at hd
    simp only [ofNat_sub64 n 2 (by omega) (by omega)]
    wp_steps
    simp only [trunc_ofNat64, sext_ofNat32 _ (show H[n]! < 2 ^ 31 by omega), ofNat_shl2,
      addr_merge]
    iFocusRo hWr at 4 * H[n]!, 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm _ (by omega), hWrel _ hHn]
    simp only [addr_merge]
    wp_step
    iApplyWand hwback hw as hWr
    wp_steps
    simp only [zext_ofNat32 _ (show W[H[n]!]! < 2 ^ 32 by have := hWlt H[n]!; omega)]
    wp_jump
    rw [show BitVec.zeroExtend 64 2#32 = BitVec.ofNat 64 (2 * 1) from by decide,
      show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from by decide]
    iApply (hd h28)
    iFrame


/-- A pass of the merge loop when there are two roots or more. -/
theorem mergeLoop_next (W : Array Nat) (N n : Nat) (H P : Array Nat) (hn : 1 < n) :
    mergeLoop W N n H P = mergeLoop (mergeStep W N n H P).1 (N + 1) (n - 1)
      (mergeStep W N n H P).2.2.2.1 (mergeStep W N n H P).2.2.2.2 := by
  have e : n - 1 = (mergeStep W N n H P).2.2.1 := by rw [mergeStep_nHeap]; omega
  rw [e, mergeLoop_eq, mergeLoop_eq]
  exact forIn_loop_yield _ _ _ (by simp only [mergeBody, gt_iff_lt, hn, ↓reduceIte]; rfl)

/-- The merge loop stops at one root. -/
theorem mergeLoop_done (W : Array Nat) (N n : Nat) (H P : Array Nat) (hn : n ≤ 1) :
    mergeLoop W N n H P = (W, N, n, H, P) := by
  rw [mergeLoop_eq]
  exact forIn_loop_done _ _ _ (by
    simp only [mergeBody, gt_iff_lt, show ¬ 1 < n by omega, ↓reduceIte]; rfl)

/-- The merge loop, `huffman.c:100-115`, from its head (block 18) with the invariant `MInv` and
`nHeap = n ≥ 2` to its exit (block 43) with the model's `mergeLoop`: by induction on `nHeap`,
one `merge_step` a pass. Block 43 gets the `nNodes` of before the last pass. -/
theorem merge_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x22 x21 x19 x26 x28 s1 x23 x20 s0 : BitVec 64)
    (hx22 : BitVec.truncate 32 x22 = 0xffffffff#32)
    (α T : Nat) (w0 : Array Nat) (hα258 : α ≤ 258) (hT : T + α ≤ 2 ^ 23) (R : SepProp) :
    ∀ d (W : Array Nat) (N n : Nat) (H P : Array Nat) (Wm Hm Pm : List (BitVec 32)),
      n = d → MInv α T w0 W N n H P → 2 ≤ n →
      Wm.length = 516 → Hm.length = 260 → Pm.length = 516 →
      Rel Wm W N → Rel Hm H n → ParRel Pm P N →
      (∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 → Hm'.length = 260 →
        Pm'.length = 516 →
        Rel Wm' (mergeLoop W N n H P).1 (mergeLoop W N n H P).2.1 →
        Rel Hm' (mergeLoop W N n H P).2.2.2.1 1 →
        ParRel Pm' (mergeLoop W N n H P).2.2.2.2 (mergeLoop W N n H P).2.1 →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
         ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 43
            [.i64 (BitVec.ofNat 64 ((mergeLoop W N n H P).2.1 - 1)), .i64 x21, .i64 x19,
             .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 x22] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 18
          [.i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 N), .i64 x22, .i64 x21, .i64 x19,
           .i64 x26, .i64 x28, .i64 s1, .i64 x23, .i64 x20, .i64 s0] tailPost := by
  intro d
  induction d with
  | zero =>
    intro W N n H P Wm Hm Pm hd _ hn
    omega
  | succ d ih =>
    intro W N n H P Wm Hm Pm hd h hn hWm hHm hPm hWrel hHrel hPrel hk
    have hinv := mergeStep_inv α T w0 W N n H P hα258 hT h (by omega) (mergeStep W N n H P).1
      (mergeStep W N n H P).2.1 (mergeStep W N n H P).2.2.1 (mergeStep W N n H P).2.2.2.1
      (mergeStep W N n H P).2.2.2.2 rfl
    have e1 : (mergeStep W N n H P).2.1 = N + 1 := rfl
    have e2 : (mergeStep W N n H P).2.2.1 = n - 1 := by rw [mergeStep_nHeap]; omega
    rw [e1, e2] at hinv
    rw [mergeLoop_next W N n H P (by omega)] at hk
    refine merge_step x22 x21 x19 x26 x28 s1 x23 x20 s0 hx22 α T w0 hα258 hT W N n H P h hn
      Wm Hm Pm hWm hHm hPm hWrel hHrel hPrel R ?_ ?_
    · intro h2 Wm' Hm' Pm' l1 l2 l3 r1 r2 r3
      exact ih _ _ _ _ _ Wm' Hm' Pm' (by omega) hinv h2 l1 l2 l3 r1 r2 r3 hk
    · intro h1 Wm' Hm' Pm' l1 l2 l3 r1 r2 r3
      rw [mergeLoop_done (mergeStep W N n H P).1 (N + 1) (n - 1) (mergeStep W N n H P).2.2.2.1
        (mergeStep W N n H P).2.2.2.2 h1] at hk
      have := hk Wm' Hm' Pm' l1 l2 l3 r1 (r2.mono (by omega)) r3
      simp only [Nat.add_sub_cancel] at this
      exact this

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
