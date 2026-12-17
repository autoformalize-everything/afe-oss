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

theorem or_one_of_even (x : BitVec 64) (h : x &&& 1#64 = 0#64) : x ||| 1#64 = x + 1#64 := by
  bv_decide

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

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
