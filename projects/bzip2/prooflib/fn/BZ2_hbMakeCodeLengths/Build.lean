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
`UPHEAP` loop of the heap build (`huffman.c:37-40`, block 10 of `Decomp.lean`), and the whole
heap build (blocks 6-11) against the model's `heapStep`.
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

/-- What `upLoop` keeps: the array's size, `heap[0] = 0`, entries at most `N` at `0 .. n`, and a
final hole in `1 .. zz`. -/
theorem upLoop_facts (W : Array Nat) (tmp N : Nat) (hW0 : W[0]! = 0) :
    ∀ zz (H : Array Nat) (n : Nat), 1 ≤ zz → zz ≤ n → n < H.size → H[0]! = 0 →
      (∀ k, k ≤ n → H[k]! ≤ N) →
      (upLoop W tmp H zz).1.size = H.size ∧ (upLoop W tmp H zz).1[0]! = 0 ∧
      (∀ k, k ≤ n → (upLoop W tmp H zz).1[k]! ≤ N) ∧
      1 ≤ (upLoop W tmp H zz).2 ∧ (upLoop W tmp H zz).2 ≤ zz := by
  intro zz
  induction zz using Nat.strongRecOn with
  | _ zz ih =>
    intro H n hz1 hzn hnH hH0 hHN
    by_cases hc : W[tmp]! < W[H[zz / 2]!]!
    · have hz2 : 2 ≤ zz := by
        refine Nat.le_of_not_lt (fun hlt => ?_)
        have h0 : zz / 2 = 0 := by omega
        rw [h0, hH0, hW0] at hc
        omega
      have hstep : upLoop W tmp H zz = upLoop W tmp (H.set! zz H[zz / 2]!) (zz / 2) :=
        forIn_loop_yield _ _ _ (by simp only [upBody, hc, ↓reduceIte]; rfl)
      have hs : (H.set! zz H[zz / 2]!).size = H.size := by simp
      have h0' : (H.set! zz H[zz / 2]!)[0]! = 0 := by
        rw [getElem!_set!]; simp only [show zz ≠ 0 by omega, false_and, ↓reduceIte]; exact hH0
      have hN' : ∀ k, k ≤ n → (H.set! zz H[zz / 2]!)[k]! ≤ N := by
        intro k hk
        rw [getElem!_set!]
        split
        · exact hHN _ (by omega)
        · exact hHN _ hk
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (zz / 2) (by omega) (H.set! zz H[zz / 2]!) n (by omega)
        (by omega) (by rw [hs]; exact hnH) h0' hN'
      rw [hstep]
      exact ⟨by rw [a1, hs], a2, a3, a4, by omega⟩
    · have hdone : upLoop W tmp H zz = (H, zz) :=
        forIn_loop_done _ _ _ (by simp only [upBody, hc, ↓reduceIte]; rfl)
      rw [hdone]
      exact ⟨rfl, hH0, hHN, hz1, Nat.le_refl _⟩

/-- `Rel` after a write one past its end. -/
theorem Rel.set_succ {m : List (BitVec 32)} {a : Array Nat} {n : Nat} (h : Rel m a n) (v : Nat)
    (ha : n + 1 < a.size) (hm : n + 1 < m.length) :
    Rel (m.set (n + 1) (BitVec.ofNat 32 v)) (a.set! (n + 1) v) (n + 1) := by
  intro k hk
  rw [list_getElem!_set, getElem!_set!]
  by_cases hkn : k = n + 1
  · subst hkn
    simp [hm, ha]
  · have e1 : (n + 1 = k ∧ n + 1 < m.length) = False := by simp; omega
    have e2 : (n + 1 = k ∧ n + 1 < a.size) = False := by simp; omega
    simp only [e1, e2, ↓reduceIte]
    exact h k (by omega)

/-- `Rel` on a shorter prefix. -/
theorem Rel.mono {m : List (BitVec 32)} {a : Array Nat} {n n' : Nat} (h : Rel m a n)
    (hn : n' ≤ n) : Rel m a n' := fun k hk => h k (by omega)

/-- Blocks 8, 6, 9, 7 (with block 10 through `up1_loop`): the heap build (`huffman.c:91-96`)
from `nHeap = n` with the leaves `n + 1 .. n + r` still to put in. Block 8 does `nHeap++`,
`heap[nHeap] = i` and the first test of `UPHEAP`, block 7 writes `tmp` into the final hole and
leaves for block 12 when `nHeap == alphaSize`. The heap words end equal, at `0 .. alphaSize`, to
the model's heap after the same leaves (`heapStep`, the body of the model's `heapBuild`). -/
theorem build_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (s0 x21 x19 x26 x22 x28 s1 : BitVec 64) (W : Array Nat) (Wm : List (BitVec 32)) (α : Nat)
    (hα : α ≤ 258) (hWm : Wm.length = 516)
    (hWlt : ∀ k, k ≤ α → W[k]! < 2 ^ 31) (hW0 : W[0]! = 0) (hWrel : Rel Wm W α) (R : SepProp) :
    ∀ r n (H : Array Nat) (Hm : List (BitVec 32)), n + r = α → 0 < r → H.size = α + 2 →
      Hm.length = 260 → H[0]! = 0 → (∀ k, k ≤ n → H[k]! ≤ α) → Rel Hm H n →
      (∀ Hm' : List (BitVec 32), Hm'.length = 260 →
        Rel Hm' ((List.range' (n + 1) r).foldl (heapStep W) (n, H)).2 α →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 12
            [.i64 (BitVec.ofNat 64 α), .i64 s0, .i64 (BitVec.ofNat 64 α), .i64 x21, .i64 x19,
             .i64 x26, .i64 x22, .i64 x28, .i64 s1] tailPost) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 8
          [.i64 (BitVec.ofNat 64 n), .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 α),
           .i64 (BitVec.ofNat 64 α), .i64 s0, .i64 x21, .i64 x19, .i64 x26, .i64 x22, .i64 x28,
           .i64 s1] tailPost := by
  intro r
  induction r with
  | zero => intro n H Hm _ h0; omega
  | succ r ih =>
    intro n H Hm hnr _ hHs hHm hH0 hHN hrel hk
    -- block 7: `heap[zz] = tmp`, then `nHeap == alphaSize`?
    have h7 : ∀ (A : Array Nat) (zz : Nat) (Am : List (BitVec 32)), Am.length = 260 →
        Rel Am A (n + 1) → 1 ≤ zz → zz ≤ n + 1 → A.size = α + 2 → A[0]! = 0 →
        (∀ k, k ≤ n + 1 → A[k]! ≤ α) →
        heapStep W (n, H) (n + 1) = (n + 1, A.set! zz (n + 1)) →
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Am) ∗ R) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 7
            [.i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 zz),
             .i64 (BitVec.ofNat 64 (n + 1)), .i64 (BitVec.ofNat 64 α), .i64 s0, .i64 x21, .i64 x19,
             .i64 x26, .i64 x22, .i64 x28, .i64 s1] tailPost := by
      intro A zz Am hAm hArel hz1 hzn hAs hA0 hAN hstep
      iStart as ⟨hWr, hHr, hR⟩
      wp_steps
      simp only [trunc_ofNat64, ofNat_shl2, addr_merge]
      iFocus hHr at 4 * zz, 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Am zz (by omega)]
      simp only [addr_merge]
      wp_steps
      iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 (n + 1))) %(leBytes32_length _) hh
      rw [wordsBytes_set Am zz _ (by omega)]
      have hrelA : Rel (Am.set zz (BitVec.ofNat 32 (n + 1))) (A.set! zz (n + 1)) (n + 1) :=
        hArel.set zz (n + 1) (by omega) (by omega)
      have hA0' : (A.set! zz (n + 1))[0]! = 0 := by
        rw [getElem!_set!]; simp only [show zz ≠ 0 by omega, false_and, ↓reduceIte]; exact hA0
      have hAN' : ∀ k, k ≤ n + 1 → (A.set! zz (n + 1))[k]! ≤ α := by
        intro k hk'
        rw [getElem!_set!]
        split
        · omega
        · exact hAN _ hk'
      have hfold : ((List.range' (n + 1) (r + 1)).foldl (heapStep W) (n, H)) =
          (List.range' (n + 1 + 1) r).foldl (heapStep W) (n + 1, A.set! zz (n + 1)) := by
        rw [List.range'_succ, List.foldl_cons, hstep]
      wp_branch hbr
      · rw [conditionHolds_EQ_subPState] at hbr
        have hn : n + 1 = α := by
          have := congrArg BitVec.toNat (eq_of_beq hbr)
          simp only [BitVec.toNat_ofNat] at this
          omega
        have hr0 : r = 0 := by omega
        subst hr0
        have hf : ((List.range' (n + 1) (0 + 1)).foldl (heapStep W) (n, H)).2 = A.set! zz (n + 1) := by
          rw [hfold]; rfl
        iApply (hk (Am.set zz (BitVec.ofNat 32 (n + 1))) (by simp [hAm])
          (by rw [hf, ← hn]; exact hrelA))
        iFrame
      · rw [conditionHolds_EQ_subPState] at hbr
        have hn : n + 1 ≠ α := by
          intro he
          rw [he] at hbr
          simp at hbr
        rw [ofNat_add_one]
        iApply (ih (n + 1) (A.set! zz (n + 1)) (Am.set zz (BitVec.ofNat 32 (n + 1))) (by omega)
          (by omega) (by simp [hAs]) (by simp [hAm]) hA0' hAN' hrelA ?_)
        · iFrame
        · intro Hm' hHm' hrel'
          apply hk Hm' hHm'
          rw [hfold]; exact hrel'
    have hrel1 : Rel (Hm.set (n + 1) (BitVec.ofNat 32 (n + 1))) (H.set! (n + 1) (n + 1)) (n + 1) :=
      hrel.set_succ (n + 1) (by omega) (by omega)
    have hH's : (H.set! (n + 1) (n + 1)).size = α + 2 := by simp [hHs]
    have hH'0 : (H.set! (n + 1) (n + 1))[0]! = 0 := by
      rw [getElem!_set!]; simp only [show n + 1 ≠ 0 by omega, false_and, ↓reduceIte]; exact hH0
    have hH'N : ∀ k, k ≤ n + 1 → (H.set! (n + 1) (n + 1))[k]! ≤ α := by
      intro k hk'
      rw [getElem!_set!]
      split
      · omega
      · rename_i hne
        exact hHN _ (by
          refine Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk' (fun he => hne ⟨he.symm, by omega⟩)))
    have hq := hH'N ((n + 1) / 2) (by omega)
    have hn1 : n + 1 ≤ α := by omega
    iStart as ⟨hWr, hHr, hR⟩
    wp_steps
    simp only [ofNat_add_one, ofNat_shl2, addr_merge]
    iFocusRo hWr at 4 * (n + 1), 4 as [hw hwback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm (n + 1) (by omega), hWrel (n + 1) hn1]
    simp only [addr_merge]
    wp_step
    iApplyWand hwback hw as hWr
    wp_steps
    simp only [ofNat_lsr1 _ (show n + 1 < 2 ^ 64 by omega), trunc_ofNat64, ofNat_shl2, addr_merge]
    iFocus hHr at 4 * (n + 1), 4 as [hh hhback]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Hm (n + 1) (by omega)]
    simp only [addr_merge]
    wp_steps
    iSpecialize hhback with (leBytes32 (BitVec.ofNat 32 (n + 1))) %(leBytes32_length _) hh
    rw [wordsBytes_set Hm (n + 1) _ (by omega)]
    simp only [ofNat_shl2, addr_merge]
    iFocusRo hhback at 4 * ((n + 1) / 2), 4 as [hh2 hh2back]
    · rw [wordsBytes_length]; simp; omega
    rw [wordsBytes_get! _ ((n + 1) / 2) (by simp; omega), hrel1 ((n + 1) / 2) (by omega)]
    simp only [addr_merge]
    wp_step
    iApplyWand hh2back hh2 as hHr
    rw [sext_ofNat32 _ (by omega)]
    wp_steps
    simp only [ofNat_shl2, addr_merge]
    iFocusRo hWr at 4 * (H.set! (n + 1) (n + 1))[(n + 1) / 2]!, 4 as [hw2 hw2back]
    · rw [wordsBytes_length]; omega
    rw [wordsBytes_get! Wm _ (by omega), hWrel _ hq]
    simp only [addr_merge]
    wp_step
    iApplyWand hw2back hw2 as hWr
    wp_steps
    have hWa := hWlt (n + 1) hn1
    have hWb := hWlt _ hq
    have hx : (H.set! (n + 1) (n + 1))[n + 1]! = n + 1 := by
      rw [getElem!_set!]; simp only [true_and, show n + 1 < H.size by omega, ↓reduceIte]
    wp_branch hbr
    · rw [conditionHolds_GE_subPState, sle_ofNat32 _ _ (by omega) (by omega)] at hbr
      have hge : ¬ W[n + 1]! < W[(H.set! (n + 1) (n + 1))[(n + 1) / 2]!]! := by
        have := of_decide_eq_true hbr; omega
      have hdone : upLoop W (n + 1) (H.set! (n + 1) (n + 1)) (n + 1) =
          (H.set! (n + 1) (n + 1), n + 1) :=
        forIn_loop_done _ _ _ (by simp only [upBody, hge, ↓reduceIte]; rfl)
      have hst : heapStep W (n, H) (n + 1) =
          (n + 1, (H.set! (n + 1) (n + 1)).set! (n + 1) (n + 1)) := by
        simp only [heapStep]
        rw [upHeap_eq, hx]
        show (n + 1, (upLoop W (n + 1) (H.set! (n + 1) (n + 1)) (n + 1)).1.set!
          (upLoop W (n + 1) (H.set! (n + 1) (n + 1)) (n + 1)).2 (n + 1)) = _
        rw [hdone]
      wp_steps
      wp_jump
      iApply (h7 (H.set! (n + 1) (n + 1)) (n + 1) (Hm.set (n + 1) (BitVec.ofNat 32 (n + 1)))
        (by simp [hHm]) hrel1 (by omega) (Nat.le_refl _) hH's hH'0 hH'N hst)
      iFrame
    · rw [conditionHolds_GE_subPState, sle_ofNat32 _ _ (by omega) (by omega)] at hbr
      have hlt : W[n + 1]! < W[(H.set! (n + 1) (n + 1))[(n + 1) / 2]!]! := by
        have := of_decide_eq_false hbr; omega
      rw [zext_ofNat32 _ (by omega)]
      wp_steps
      obtain ⟨u1, u2, u3, u4, u5⟩ := upLoop_facts W (n + 1) α hW0 (n + 1) (H.set! (n + 1) (n + 1))
        (n + 1) (by omega) (Nat.le_refl _) (by omega) hH'0 hH'N
      have hst : heapStep W (n, H) (n + 1) =
          (n + 1, (upLoop W (n + 1) (H.set! (n + 1) (n + 1)) (n + 1)).1.set!
            (upLoop W (n + 1) (H.set! (n + 1) (n + 1)) (n + 1)).2 (n + 1)) := by
        simp only [heapStep]
        rw [upHeap_eq, hx]
        rfl
      wp_jump
      iApply (up1_loop (BitVec.ofNat 64 α) s0 x21 x19 x26 x22 x28 s1 W Wm (n + 1) α (n + 1) hWm
        (by omega) hWlt hW0 hWrel hn1 (by omega) R (n + 1) (H.set! (n + 1) (n + 1))
        (Hm.set (n + 1) (BitVec.ofNat 32 (n + 1))) (Nat.le_refl _) (by omega) (by simp [hHm]) hH'0
        hH'N hrel1 hlt
        (fun Hm' hHm' hrel' => h7 _ _ Hm' hHm' hrel' u4 u5 (by rw [u1, hH's]) u2 u3 hst))
      iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
