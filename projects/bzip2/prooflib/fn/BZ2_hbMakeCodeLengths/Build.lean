module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
public import fn.BZ2_hbMakeCodeLengths.Model
public import fn.BZ2_hbMakeCodeLengths.Arith
import ProofLib.IPM

/-!
# `BZ2_hbMakeCodeLengths`: the heap build (`huffman.c:91-96`)

The machine words of `heap[]` and `weight[]` against the model's arrays (`Rel`), and the
`UPHEAP` loop of the heap build (`huffman.c:37-40`, block 10 of `Decomp.lean`).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- The machine's words `m` hold the model's array `a` at positions `0 .. n`. -/
@[expose] def Rel (m : List (BitVec 32)) (a : Array Nat) (n : Nat) : Prop :=
  ∀ k, k ≤ n → m[k]! = BitVec.ofNat 32 a[k]!

theorem list_getElem!_set (m : List (BitVec 32)) (z k : Nat) (v : BitVec 32) :
    (m.set z v)[k]! = if z = k ∧ z < m.length then v else m[k]! := by
  by_cases hk : k < m.length
  · rw [getElem!_pos (m.set z v) k (by simpa using hk), getElem!_pos m k hk]
    by_cases hzk : z = k
    · subst hzk; simp [hk]
    · rw [List.getElem_set_ne hzk]; simp [hzk]
  · rw [getElem!_neg (m.set z v) k (by simpa using hk), getElem!_neg m k hk]
    have : ¬ (z = k ∧ z < m.length) := fun h => hk (h.1 ▸ h.2)
    simp [this]

theorem Rel.set {m : List (BitVec 32)} {a : Array Nat} {n : Nat} (h : Rel m a n) (z v : Nat)
    (hz : z < a.size) (hzm : z < m.length) :
    Rel (m.set z (BitVec.ofNat 32 v)) (a.set! z v) n := by
  intro k hk
  rw [list_getElem!_set, getElem!_set!]
  by_cases hzk : z = k
  · subst hzk
    simp [hzm, hz]
  · have e1 : (z = k ∧ z < m.length) = False := by simp [hzk]
    have e2 : (z = k ∧ z < a.size) = False := by simp [hzk]
    simp only [e1, e2, ↓reduceIte]
    exact h k hk

/-- The loop of `UPHEAP` from the heap `H` and the hole `zz`, carrying `tmp`. -/
abbrev upLoop (W : Array Nat) (tmp : Nat) (H : Array Nat) (zz : Nat) : Array Nat × Nat :=
  forIn (m := Id) Lean.Loop.mk ((H, zz) : Array Nat × Nat) (fun _ b => upBody W tmp b)

/-- Block 10, the loop of `UPHEAP(nHeap)` in the heap build (`huffman.c:37-40`): with the hole
at `zz` and `weight[tmp] < weight[heap[zz >> 1]]` it moves `heap[zz >> 1]` down into the hole,
halves `zz` and tests again; when the test fails it leaves for block 7 (through block 11), which
writes `tmp` into the hole. The model's loop is `upLoop`; the heap words `Hm` stand for the
model's heap `H` at the positions `0 .. n` in use. -/
theorem up1_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (xA s0 x21 x19 x26 x22 x28 s1 : BitVec 64) (W : Array Nat) (Wm : List (BitVec 32))
    (n N tmp : Nat) (hWm : Wm.length = 516) (hN : N < 516) (hWlt : ∀ k, k ≤ N → W[k]! < 2 ^ 31)
    (hW0 : W[0]! = 0) (hWrel : Rel Wm W N) (htmp : tmp ≤ N) (hn : n < 260) (R : SepProp) :
    ∀ zz (H : Array Nat) (Hm : List (BitVec 32)),
      zz ≤ n → n < H.size → Hm.length = 260 → H[0]! = 0 → (∀ k, k ≤ n → H[k]! ≤ N) →
      Rel Hm H n → W[tmp]! < W[H[zz / 2]!]! →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 → Rel Hm' (upLoop W tmp H zz).1 n →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 7
            [.i64 (BitVec.ofNat 64 n), .i64 xA, .i64 (BitVec.ofNat 64 (upLoop W tmp H zz).2),
             .i64 (BitVec.ofNat 64 tmp), .i64 xA, .i64 s0, .i64 x21, .i64 x19, .i64 x26, .i64 x22,
             .i64 x28, .i64 s1] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 10
          [.i64 (BitVec.ofNat 64 zz), .i64 (BitVec.ofNat 64 (zz / 2)),
           .i64 (BitVec.ofNat 64 H[zz / 2]!), .i64 (BitVec.ofNat 64 W[tmp]!),
           .i64 (BitVec.ofNat 64 n), .i64 xA, .i64 (BitVec.ofNat 64 tmp), .i64 xA, .i64 s0,
           .i64 x21, .i64 x19, .i64 x26, .i64 x22, .i64 x28, .i64 s1] tailPost := by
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
