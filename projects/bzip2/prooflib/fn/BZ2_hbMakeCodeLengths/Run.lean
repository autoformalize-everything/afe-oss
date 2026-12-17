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
public import fn.BZ2_hbMakeCodeLengths.Heap
public import fn.BZ2_hbMakeCodeLengths.Tree
public import fn.BZ2_hbMakeCodeLengths.Outer
public import fn.BZ2_hbMakeCodeLengths.Merge
public import fn.BZ2_hbMakeCodeLengths.Pass
public import fn.BZ2_hbMakeCodeLengths.Head
import ProofLib.IPM
import ProofLib.VDec.High.Norm

/-!
# `BZ2_hbMakeCodeLengths`: one trip of the outer loop (`huffman.c:84-146`)

`pass_run`: from the outer loop's head (block 5) with the weights of a trip, to the return
(block 53) with the model's `pass` lengths when no length exceeds `maxLen`, or back to block 5
with the leaves' counts scaled (`flatten`). It puts together `block5` (the `memset`),
`build_loop`, `block12`, `merge_loop`, `block43` and `pass_tail`, with `pass_spec` for the
invariant of the merge loop.
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

theorem parRel_init (Pm : List (BitVec 32)) (α : Nat) (hPm : Pm.length = 516) (hα : α ≤ 258) :
    ParRel (memsetParents Pm α) (Array.replicate (α * 2 + 2) 0) α := by
  intro k hk1 hkα
  rw [memsetParents_get Pm α k (by omega) hk1 hkα, getElem!_replicate]
  split <;> rfl

/-- One trip of the outer loop, from block 5 with the weights `W` (the invariant `OK`: weights
below `2 ^ 31`, the leaves' counts adding up to at most `T`), to the return (block 53) or back to
block 5 with `flatten`. -/
theorem pass_run {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (sN α T maxLen : Nat) (W L : Array Nat)
    (hα : 1 ≤ α) (hα258 : α ≤ 258) (hT : T + α ≤ 2 ^ 23) (hok : OK α T W)
    (hmax : maxLen < 2 ^ 31)
    (lenp x22 : BitVec 64) (hx22 : BitVec.truncate 32 x22 = 0xffffffff#32)
    (Wm Hm Pm : List (BitVec 32)) (Lb : List (BitVec 8))
    (hWm : Wm.length = 516) (hHm : Hm.length = 260) (hPm : Pm.length = 516)
    (hWrel : Rel Wm (W.set! 0 0) α) (hH0 : Hm[0]! = 0#32) (hLs : L.size = α)
    (hLb : Lb.length = α) (R : SepProp)
    (hchk : cfg.checkCall (some 1) 3 1 (memsetSpec sN).sig false (cfg.symSimdSig 1).1 0 = true)
    (hk53 : (pass W α maxLen L).2.2 = false → ∀ (Lb' : List (BitVec 8))
      (Wm' Hm' Pm' : List (BitVec 32)), Lb'.length = α →
      (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8 (pass W α maxLen L).2.1[k]!) →
      Wm'.length = 516 → Hm'.length = 260 → Pm'.length = 516 →
      (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
       ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ ptsTo lenp .full Lb' ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 53 [] tailPost)
    (hk5 : (pass W α maxLen L).2.2 = true → ∀ (Lb' : List (BitVec 8))
      (Wm' Hm' Pm' : List (BitVec 32)), Lb'.length = α →
      (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8 (pass W α maxLen L).2.1[k]!) →
      Wm'.length = 516 → Hm'.length = 260 → Pm'.length = 516 →
      Rel Wm' ((flatten (pass W α maxLen L).1 α).set! 0 0) α → Hm'[0]! = 0#32 →
      (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
       ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ ptsTo lenp .full Lb' ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 5
          [.i64 (BitVec.ofNat 64 (4 * α)), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
           .i64 (BitVec.ofNat 64 α), .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
           .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22, .i64 (BitVec.ofNat 64 (4 * (α + 1)))]
          tailPost) :
    (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
     ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 5
        [.i64 (BitVec.ofNat 64 (4 * α)), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
         .i64 (BitVec.ofNat 64 α), .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
         .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22, .i64 (BitVec.ofNat 64 (4 * (α + 1)))]
        tailPost := by
  -- the model: the merge loop's result `ml` and its invariant
  have hw0 : (W.set! 0 0)[0]! = 0 := by
    rw [getElem!_set!, if_pos ⟨rfl, by rw [hok.size]; omega⟩]
  obtain ⟨hb1, hb2, hb3, _, _⟩ := heapBuild_spec (W.set! 0 0) α hw0
  obtain ⟨hm, _, _, _, _⟩ := pass_spec α T maxLen W L hα hα258 hT hok
  generalize eml : mergeLoop (W.set! 0 0) α (heapBuild (W.set! 0 0) α).1
    (heapBuild (W.set! 0 0) α).2 (Array.replicate (α * 2 + 2) 0) = ml at hm
  have hpass : pass W α maxLen L =
      (ml.1, (lengthsLoop ml.2.2.2.2 α maxLen L).1, (lengthsLoop ml.2.2.2.2 α maxLen L).2) := by
    rw [← eml]; rfl
  rw [hpass] at hk53 hk5
  dsimp only at hk53 hk5
  have hcount := hm.count
  -- the end of the trip, from block 45
  have h45 : ∀ Wm' Hm' Pm' : List (BitVec 32), Wm'.length = 516 → Hm'.length = 260 →
      Pm'.length = 516 → Rel Wm' ml.1 α → ParRel Pm' ml.2.2.2.2 ml.2.1 →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗ ptsTo lenp .full Lb ∗
       (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ R)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 45
          [.i64 lenp, .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (α + 1)),
           .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 (BitVec.ofNat 64 (4 * α)),
           .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
           .i64 x22] tailPost := by
    intro Wm' Hm' Pm' hWm' hHm' hPm' hrelW hrelP
    refine pass_tail lenp (BitVec.ofNat 64 (4 * α)) (BitVec.ofNat 64 α) (BitVec.ofNat 64 α)
      (BitVec.ofNat 64 α) x22 α maxLen ml.2.1 ml.1 ml.2.2.2.2 L Wm' Hm' Pm' Lb hα hα258
      (by omega) (by omega) hmax hWm' hHm' hPm' (by rw [hm.wsize]; omega) hrelW
      (fun k _ => hm.wlt k) hrelP ?_ hLs hLb _ ?_ ?_
    · intro k hk1 hkn
      by_cases hz : ml.2.2.2.2[k]! = 0
      · exact Or.inl hz
      · have := hm.valid k hz
        exact Or.inr ⟨by omega, by omega⟩
    · intro htl Lb' hLb' hrelL
      iStart as ⟨hWr, hHr, hPr, hLr, hms, hR⟩
      iApply (hk53 htl Lb' Wm' Hm' Pm' hLb' hrelL hWm' hHm' hPm')
      iFrame
    · intro htl Lb' Wm'' hLb' hrelL hWm'' hrelW''
      iStart as ⟨hWr, hHr, hPr, hLr, hms, hR⟩
      iApply (hk5 htl Lb' Wm'' (Hm'.set 0 0#32) (Pm'.set 0 0xfffffffe#32) hLb' hrelL hWm''
        (by simp [hHm']) (by simp [hPm']) hrelW''
        (by rw [list_getElem!_set, if_pos ⟨rfl, by omega⟩]))
      iFrame
  -- the merge loop's exit, block 43
  have hk43 : ∀ Wm' Hm'' Pm' : List (BitVec 32), Wm'.length = 516 → Hm''.length = 260 →
      Pm'.length = 516 → Rel Wm' ml.1 ml.2.1 → Rel Hm'' ml.2.2.2.1 1 →
      ParRel Pm' ml.2.2.2.2 ml.2.1 →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm'') ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm') ∗
       (ptsTo lenp .full Lb ∗ (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ R))) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 43
          [.i64 (BitVec.ofNat 64 (ml.2.1 - 1)), .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
           .i64 (BitVec.ofNat 64 (α + 1)), .i64 (BitVec.ofNat 64 (4 * (α + 1))),
           .i64 (BitVec.ofNat 64 (4 * α)), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
           .i64 (BitVec.ofNat 64 α), .i64 x22] tailPost := by
    intro Wm' Hm'' Pm' l1 l2 l3 r1 _ r3
    exact block43 (ml.2.1 - 1) (by omega) lenp _ _ _ _ _ _ _ x22 _
      (h45 Wm' Hm'' Pm' l1 l2 l3 (r1.mono (by omega)) r3)
  rw [← eml] at hk43
  -- block 12, after the heap build
  have h12 : ∀ Hm' : List (BitVec 32), Hm'.length = 260 →
      Rel Hm' ((List.range' (0 + 1) α).foldl (heapStep (W.set! 0 0))
        (0, Array.replicate (α + 2) 0)).2 α →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm') ∗
       (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
        ptsTo (allocaBase 0) .full (wordsBytes (memsetParents Pm α)) ∗
        ptsTo lenp .full Lb ∗ R)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 12
          [.i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α),
           .i64 lenp, .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22,
           .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 (BitVec.ofNat 64 (4 * α))] tailPost := by
    intro Hm' hHm' hrelH
    rw [show 0 + 1 = 1 from rfl, ← heapBuild_eq] at hrelH
    have hPl : (memsetParents Pm α).length = 516 := by
      rw [memsetParents_length Pm α (by omega)]; exact hPm
    refine block12 α hα hα258 lenp _ _ x22 _ _ _ ?_ ?_
    · -- one symbol: no merge
      intro hlt
      have hml : ml = (W.set! 0 0, α, (heapBuild (W.set! 0 0) α).1, (heapBuild (W.set! 0 0) α).2,
          Array.replicate (α * 2 + 2) 0) := by
        rw [← eml]; exact mergeLoop_done _ _ _ _ _ (by omega)
      have h := h45 Wm Hm' (memsetParents Pm α) hWm hHm' hPl (by rw [hml]; exact hWrel)
        (by rw [hml]; exact parRel_init Pm α hPm hα258)
      iStart as ⟨hWr, hHr, hms, hPr, hLr, hR⟩
      iApply (h)
      iFrame
    · intro h2
      have hinit : MInv α T (W.set! 0 0) (W.set! 0 0) α (heapBuild (W.set! 0 0) α).1
          (heapBuild (W.set! 0 0) α).2 (Array.replicate (α * 2 + 2) 0) := by
        rw [hb1, replicate_comm]; exact pass_start α T W hα hok
      have hml18 := merge_loop (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
        (post := post) (tailPost := tailPost) x22 lenp (BitVec.ofNat 64 maxLen)
        (BitVec.ofNat 64 (α + 1)) (BitVec.ofNat 64 (4 * (α + 1))) (BitVec.ofNat 64 (4 * α))
        (BitVec.ofNat 64 α) (BitVec.ofNat 64 α) (BitVec.ofNat 64 α) hx22 α T (W.set! 0 0) hα258
        hT (ptsTo lenp .full Lb ∗ (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗ R))
        _ (W.set! 0 0) α (heapBuild (W.set! 0 0) α).1 (heapBuild (W.set! 0 0) α).2
        (Array.replicate (α * 2 + 2) 0) Wm Hm' (memsetParents Pm α) rfl hinit (by omega) hWm
        hHm' hPl hWrel (by rw [hb1]; exact hrelH) (parRel_init Pm α hPm hα258) hk43
      rw [hb1] at hml18
      iStart as ⟨hWr, hHr, hms, hPr, hLr, hR⟩
      iApply (hml18)
      iFrame
  -- block 5 and the heap build
  have hWlt0 : ∀ k, k ≤ α → (W.set! 0 0)[k]! < 2 ^ 31 := fun k _ => by
    rw [getElem!_set!]; split
    · decide
    · exact hok.wlt k
  have hrel0 : Rel Hm (Array.replicate (α + 2) 0) 0 := by
    intro k hk
    rw [show k = 0 by omega, hH0, getElem!_replicate, if_pos (by omega)]
  have h8 : (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
      ptsTo (allocaBase 0) .full (wordsBytes (memsetParents Pm α)) ∗
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ ptsTo lenp .full Lb ∗ R)) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 8
        [.i64 (BitVec.ofNat 64 0), .i64 (BitVec.ofNat 64 (0 + 1)), .i64 (BitVec.ofNat 64 α),
         .i64 (BitVec.ofNat 64 α), .i64 (BitVec.ofNat 64 α), .i64 lenp,
         .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22,
         .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 (BitVec.ofNat 64 (4 * α))] tailPost := by
    iStart as ⟨hms, hPr, hWr, hHr, hLr, hR⟩
    iApply (build_loop (BitVec.ofNat 64 α) lenp (BitVec.ofNat 64 maxLen) (BitVec.ofNat 64 (α + 1))
      x22 (BitVec.ofNat 64 (4 * (α + 1))) (BitVec.ofNat 64 (4 * α)) (W.set! 0 0) Wm α hα258 hWm
      hWlt0 hw0 hWrel
      (FnSpecAt onExit (cfg.symAddr 1) (memsetSpec sN) ∗
        ptsTo (allocaBase 0) .full (wordsBytes (memsetParents Pm α)) ∗ ptsTo lenp .full Lb ∗ R)
      α 0 (Array.replicate (α + 2) 0) Hm (by omega) hα (by simp) hHm
      (by rw [getElem!_replicate, if_pos (by omega)])
      (fun k hk => by rw [getElem!_replicate]; split <;> omega) hrel0 h12)
    iFrame
  iStart as ⟨hms, hWr, hHr, hPr, hLr, hR⟩
  iApply (block5 sN α hα hα258 lenp (BitVec.ofNat 64 maxLen) (BitVec.ofNat 64 (α + 1)) x22
    (BitVec.ofNat 64 (4 * (α + 1))) Pm hPm
    (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ ptsTo lenp .full Lb ∗ R) hchk h8)
  iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
