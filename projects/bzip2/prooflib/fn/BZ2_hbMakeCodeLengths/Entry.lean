module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import Bzip2ProofLib.Atoms.Huffman
public import fn.BZ2_hbMakeCodeLengths.Decomp
public import fn.BZ2_hbMakeCodeLengths.Mem
public import fn.BZ2_hbMakeCodeLengths.Model
public import fn.BZ2_hbMakeCodeLengths.Arith
public import fn.BZ2_hbMakeCodeLengths.Init
public import fn.BZ2_hbMakeCodeLengths.Build
public import fn.BZ2_hbMakeCodeLengths.Heap
public import fn.BZ2_hbMakeCodeLengths.Tree
public import fn.BZ2_hbMakeCodeLengths.Outer
public import fn.BZ2_hbMakeCodeLengths.Merge
public import fn.BZ2_hbMakeCodeLengths.Head
public import fn.BZ2_hbMakeCodeLengths.Run
import ProofLib.IPM
import ProofLib.VDec.High.Norm

/-!
# `BZ2_hbMakeCodeLengths`: the entry (`huffman.c:79-80`) and the weights the outer loop starts from

`initWeight_ok`: the weights of `huffman.c:79-80` meet the outer loop's invariant `OK` with the
leaves' total count `leafSum`, which is at most the counts' sum plus `alphaSize`
(`leafSum_init`). `entry`: blocks 0-4, from the call to the outer loop's head (block 5).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-! ## The weights -/

theorem initFold_size (F : Array Nat) : ∀ (n s : Nat) (W : Array Nat),
    ((List.range' s n).foldl (initStep F) W).size = W.size := by
  intro n
  induction n with
  | zero => intro s W; rfl
  | succ n ih =>
    intro s W
    rw [List.range'_succ, List.foldl_cons, ih]
    simp [initStep]

theorem initFold_get (F : Array Nat) : ∀ (n s : Nat) (W : Array Nat), s + n + 1 ≤ W.size →
    ∀ x, ((List.range' s n).foldl (initStep F) W)[x]! =
      if s + 1 ≤ x ∧ x ≤ s + n then wt F[x - 1]! else W[x]! := by
  intro n
  induction n with
  | zero =>
    intro s W _ x
    rw [if_neg (by omega)]
    rfl
  | succ n ih =>
    intro s W hs x
    rw [List.range'_succ, List.foldl_cons]
    have hsz : (initStep F W s).size = W.size := by simp [initStep]
    rw [ih (s + 1) (initStep F W s) (by omega) x]
    unfold initStep
    rw [getElem!_set!]
    by_cases h1 : s + 1 + 1 ≤ x ∧ x ≤ s + 1 + n
    · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg h1]
      by_cases h2 : s + 1 = x
      · subst h2
        rw [if_pos (show s + 1 = s + 1 ∧ s + 1 < W.size from ⟨rfl, by omega⟩),
          if_pos (show s + 1 ≤ s + 1 ∧ s + 1 ≤ s + (n + 1) from ⟨by omega, by omega⟩)]
        rfl
      · rw [if_neg (fun h => h2 h.1), if_neg (by omega)]

theorem initWeight_size (F : Array Nat) : (initWeight F).size = 2 * F.size + 2 := by
  rw [initWeight_eq, initFold_size]
  simp
  omega

theorem initWeight_get (F : Array Nat) (x : Nat) :
    (initWeight F)[x]! = if 1 ≤ x ∧ x ≤ F.size then wt F[x - 1]! else 0 := by
  rw [initWeight_eq, initFold_get F F.size 0 _ (by simp; omega) x]
  simp only [Nat.zero_add]
  split
  · rfl
  · rw [getElem!_replicate]
    split <;> rfl

theorem wt_bounds (f : Nat) (hf : f < 2 ^ 23) :
    256 ≤ wt f ∧ wt f % 256 = 0 ∧ wt f < 2 ^ 31 ∧ wt f / 256 ≤ f + 1 := by
  unfold wt
  simp only [Nat.shiftLeft_eq]
  by_cases h : f = 0
  · subst h; decide
  · have : (f == 0) = false := by simp [h]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- The sum of the counts `F[0] .. F[n-1]`. -/
theorem rsum_take (F : Array Nat) : ∀ n, n ≤ F.size →
    rsum (fun x => F[x - 1]!) n = (F.toList.take n).sum := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [rsum_succ, ih (by omega), List.take_succ, List.sum_append]
    have h1 : F.toList[n]? = some F[n] := by simp
    rw [h1, Nat.add_sub_cancel, getElem!_pos F n (by omega)]
    simp

theorem rsum_take_le (F : Array Nat) : (F.toList.take F.size).sum ≤ F.toList.sum := by
  rw [show F.size = F.toList.length from by simp, List.take_length]
  exact Nat.le_refl _

/-- The leaves' total count at the start is at most the counts' sum plus `alphaSize` (a count of 0
counts as 1, `huffman.c:80`). -/
theorem leafSum_init (F : Array Nat) (hF : ∀ i, i < F.size → F[i]! < 2 ^ 23) :
    leafSum (initWeight F) F.size ≤ F.toList.sum + F.size := by
  unfold leafSum
  have h1 : rsum (fun x => (initWeight F)[x]! / 256) F.size ≤
      rsum (fun x => F[x - 1]! + 1) F.size := by
    refine rsum_le _ _ F.size (fun x h1 h2 => ?_)
    show (initWeight F)[x]! / 256 ≤ F[x - 1]! + 1
    rw [initWeight_get, if_pos ⟨h1, h2⟩]
    exact (wt_bounds _ (hF (x - 1) (by omega))).2.2.2
  have h2 : ∀ n, rsum (fun x => F[x - 1]! + 1) n = rsum (fun x => F[x - 1]!) n + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [rsum_succ, rsum_succ, ih]; omega
  rw [h2, rsum_take F F.size (Nat.le_refl _)] at h1
  have := rsum_take_le F
  omega

/-- The weights of `huffman.c:79-80` meet the outer loop's invariant, with `T` their leaves'
total count. -/
theorem initWeight_ok (F : Array Nat) (hF : ∀ i, i < F.size → F[i]! < 2 ^ 23) :
    OK F.size (leafSum (initWeight F) F.size) (initWeight F) := by
  refine ⟨initWeight_size F, fun j => ?_, fun i h1 h2 => ?_, Nat.le_refl _⟩
  · rw [initWeight_get]
    split
    · exact (wt_bounds _ (hF (j - 1) (by omega))).2.2.1
    · decide
  · rw [initWeight_get, if_pos ⟨h1, h2⟩]
    have := wt_bounds _ (hF (i - 1) (by omega))
    exact ⟨this.1, this.2.1⟩


/-! ## Blocks 0-4 -/

/-- Blocks 0-4, from the call: `alphaSize ≥ 1` (block 0), the weights loop (`init_loop`, blocks
1-2, `huffman.c:79-80`), the sentinels `heap[0] = 0`, `weight[0] = 0`, `parent[0] = -2` (block 3,
`huffman.c:87-89`, hoisted by clang out of the outer loop, and redone by block 52), and the
outer loop's registers (block 4). -/
theorem entry {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (x0 x1 x2 x3 : BitVec 64) (F : Array Nat) (dq : Dfrac) (maxLen : Nat)
    (hx2 : BitVec.truncate 32 x2 = BitVec.ofNat 32 F.size)
    (hx3 : BitVec.truncate 32 x3 = BitVec.ofNat 32 maxLen)
    (hα : 1 ≤ F.size) (hα258 : F.size ≤ 258) (hmax : maxLen < 2 ^ 31)
    (hF : ∀ i, i < F.size → F[i]! < 2 ^ 23)
    (Wm Hm Pm : List (BitVec 32)) (hWm : Wm.length = 516) (hHm : Hm.length = 260)
    (hPm : Pm.length = 516) (R : SepProp)
    (hk : ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 → Hm'.length = 260 →
      Pm'.length = 516 → Rel Wm' ((initWeight F).set! 0 0) F.size → Hm'[0]! = 0#32 →
      (ptsTo x1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 5
          [.i64 (BitVec.ofNat 64 (4 * F.size)), .i64 (BitVec.ofNat 64 F.size),
           .i64 (BitVec.ofNat 64 F.size), .i64 (BitVec.ofNat 64 F.size), .i64 x0,
           .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (F.size + 1)),
           .i64 (BitVec.zeroExtend 64 0xffffffff#32),
           .i64 (BitVec.ofNat 64 (4 * (F.size + 1)))] tailPost) :
    (ptsTo x1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 0
        [.i64 x0, .i64 x1, .i64 x2, .i64 x3] tailPost := by
  iStart as ⟨hfr, hWr, hHr, hPr, hR⟩
  wp_steps
  simp only [hx2, hx3, zext_ofNat32 _ (show F.size < 2 ^ 32 by omega),
    zext_ofNat32 _ (show maxLen < 2 ^ 32 by omega)]
  wp_branch hbr
  · rw [conditionHolds_LT_subPState, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      slt_ofNat32 _ 1 (by omega) (by omega)] at hbr
    have := of_decide_eq_true hbr
    omega
  · have h3 : ∀ Wm' : List (BitVec 32), Wm'.length = 516 →
        (∀ k, 1 ≤ k → k ≤ F.size → Wm'[k]! = BitVec.ofNat 32 (wt F[k - 1]!)) →
        (ptsTo x1 dq (natBytes F) ∗ ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
          (ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
           ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R)) ⊢
          VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 3
            [.i64 (BitVec.ofNat 64 F.size), .i64 (BitVec.ofNat 64 F.size), .i64 x0,
             .i64 (BitVec.ofNat 64 maxLen)] tailPost := by
      intro Wm' hWm' hrelW
      have hrel0 : Rel (Wm'.set 0 0#32) ((initWeight F).set! 0 0) F.size := by
        intro k hk
        rw [list_getElem!_set, getElem!_set!]
        by_cases hk0 : k = 0
        · subst hk0
          rw [if_pos (show 0 = 0 ∧ 0 < Wm'.length from ⟨rfl, by omega⟩),
            if_pos (show 0 = 0 ∧ 0 < (initWeight F).size from
              ⟨rfl, by rw [initWeight_size]; omega⟩)]
        · rw [if_neg (show ¬ (0 = k ∧ 0 < Wm'.length) from fun h => hk0 h.1.symm),
            if_neg (show ¬ (0 = k ∧ 0 < (initWeight F).size) from fun h => hk0 h.1.symm),
            hrelW k (by omega) hk, initWeight_get,
            if_pos (show 1 ≤ k ∧ k ≤ F.size from ⟨by omega, hk⟩)]
      iStart as ⟨hfr, hWr, hHr, hPr, hR⟩
      wp_steps
      iFocus hHr at 4 * 0, 4 as [hh hhback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Hm 0 (by omega),
        show allocaBase 0 + 4128#64 + BitVec.ofNat 64 (4 * 0) = allocaBase 0 + 4128#64 from by
          simp]
      wp_steps
      iSpecialize hhback with (leBytes32 0#32) %(leBytes32_length _) hh
      rw [wordsBytes_set Hm 0 _ (by omega)]
      iFocus hWr at 4 * 0, 4 as [hw hwback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Wm' 0 (by omega),
        show allocaBase 0 + 2064#64 + BitVec.ofNat 64 (4 * 0) = allocaBase 0 + 2064#64 from by
          simp]
      wp_steps
      iSpecialize hwback with (leBytes32 0#32) %(leBytes32_length _) hw
      rw [wordsBytes_set Wm' 0 _ (by omega)]
      iFocus hPr at 4 * 0, 4 as [hp hpback]
      · rw [wordsBytes_length]; omega
      rw [wordsBytes_get! Pm 0 (by omega),
        show allocaBase 0 + BitVec.ofNat 64 (4 * 0) = allocaBase 0 from by simp]
      wp_steps
      iSpecialize hpback with (leBytes32 0xfffffffe#32) %(leBytes32_length _) hp
      rw [wordsBytes_set Pm 0 _ (by omega)]
      simp only [trunc_ofNat64]
      wp_branch hbr
      · rw [conditionHolds_LT_subPState, show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          slt_ofNat32 _ 1 (by omega) (by omega)] at hbr
        have := of_decide_eq_true hbr
        omega
      · have e32 : BitVec.ofNat 32 F.size + 1#32 = BitVec.ofNat 32 (F.size + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        wp_steps
        simp only [trunc_ofNat64, e32, zext_ofNat32 _ (show F.size + 1 < 2 ^ 32 by omega),
          ofNat_shl2, sbfm_ofNat _ (show F.size < 2 ^ 31 by omega)]
        wp_jump
        iApply (hk (Wm'.set 0 0#32) (Hm.set 0 0#32) (Pm.set 0 0xfffffffe#32) (by simp [hWm'])
          (by simp [hHm]) (by simp [hPm]) hrel0
          (by rw [list_getElem!_set, if_pos (show 0 = 0 ∧ 0 < Hm.length from ⟨rfl, by omega⟩)]))
        iFrame
    have hl := init_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
      (post := post) (tailPost := tailPost) x0 x1 (BitVec.ofNat 64 maxLen)
      (BitVec.ofNat 64 F.size) F dq hF hα258
      (ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
        ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ R)
      (F.size - 1) 0 Wm (by omega) hWm (fun k h1 h2 => by omega) h3
    rw [show x1 + BitVec.ofNat 64 (4 * 0) = x1 by simp, show F.size - 1 + 1 = F.size by omega,
      show (2064 + 4 * (0 + 1)) = 2068 from rfl] at hl
    wp_steps
    wp_jump
    iApply (hl)
    iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
