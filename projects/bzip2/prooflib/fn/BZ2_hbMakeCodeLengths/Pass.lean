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
public import fn.BZ2_hbMakeCodeLengths.Scale
public import fn.BZ2_hbMakeCodeLengths.Tree
public import fn.BZ2_hbMakeCodeLengths.Outer
public import fn.BZ2_hbMakeCodeLengths.Merge
import ProofLib.IPM
import ProofLib.VDec.High.Norm

/-!
# `BZ2_hbMakeCodeLengths`: the end of a trip of the outer loop (`huffman.c:112-146`)

From the lengths loop's entry (block 45) to the return (block 53) when no length exceeds
`maxLen`, or back to the outer loop's head (block 5) with the leaves' counts scaled: the lengths
loop (`len_loop`), the `tooLong` test (block 49), the scaling (`scale_loop`, blocks 50-51) and
the stores of the sentinels `heap[0]`, `weight[0]`, `parent[0]` (block 52, `huffman.c:87-89`).
-/

public section
set_option autoImplicit false

namespace Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Huffman Bzip2ProofLib.Decomp.BZ2_hbMakeCodeLengths

/-- Blocks 45-52: the lengths loop (`huffman.c:115-121`) from `parent` (the model's `P`, nodes
`1 .. nN`), the `tooLong` test (`huffman.c:123`), and either the return (block 53) or the
scaling (`huffman.c:142-146`) and the sentinel stores (`huffman.c:87-89`) back to block 5. -/
theorem pass_tail {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (lenp s1 x23 x20 s0 x22 : BitVec 64) (α maxLen nN : Nat)
    (W P L : Array Nat) (Wm Hm Pm : List (BitVec 32)) (Lb : List (BitVec 8))
    (hα : 1 ≤ α) (hα258 : α ≤ 258) (hαn : α ≤ nN) (hnN : nN < 516) (hmax : maxLen < 2 ^ 31)
    (hWm : Wm.length = 516) (hHm : Hm.length = 260) (hPm : Pm.length = 516)
    (hWs : α < W.size) (hWrel : Rel Wm W α) (hWlt : ∀ k, k ≤ α → W[k]! < 2 ^ 31)
    (hPrel : ParRel Pm P nN) (hP : ∀ k, 1 ≤ k → k ≤ nN → P[k]! = 0 ∨ (k < P[k]! ∧ P[k]! ≤ nN))
    (hLs : L.size = α) (hLb : Lb.length = α) (R : SepProp)
    (hk53 : (lengthsLoop P α maxLen L).2 = false → ∀ Lb' : List (BitVec 8), Lb'.length = α →
      (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8 (lengthsLoop P α maxLen L).1[k]!) →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
       ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb' ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 53 [] tailPost)
    (hk5 : (lengthsLoop P α maxLen L).2 = true → ∀ (Lb' : List (BitVec 8))
      (Wm' : List (BitVec 32)), Lb'.length = α →
      (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8 (lengthsLoop P α maxLen L).1[k]!) →
      Wm'.length = 516 → Rel Wm' ((flatten W α).set! 0 0) α →
      (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
       ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes (Hm.set 0 0#32)) ∗
       ptsTo (allocaBase 0) .full (wordsBytes (Pm.set 0 0xfffffffe#32)) ∗
       ptsTo lenp .full Lb' ∗ R) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 5
          [.i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
           .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22, .i64 (BitVec.ofNat 64 (4 * (α + 1)))]
          tailPost) :
    (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
     ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗
     ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb ∗ R) ⊢
      VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 45
        [.i64 lenp, .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (α + 1)),
         .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 x22]
        tailPost := by
  have h49 : ∀ Lb' : List (BitVec 8), Lb'.length = α →
      (∀ k, k < α → Lb'[k]! = BitVec.ofNat 8
        ((List.range' 1 α).foldl (lenStep P maxLen) (L, false)).1[k]!) →
      (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb' ∗
        (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm) ∗
         ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R)) ⊢
        VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 49
          [.i64 (BitVec.ofNat 64 (tlw ((List.range' 1 α).foldl (lenStep P maxLen) (L, false)).2)),
           .i64 (BitVec.ofNat 64 (4 * (α + 1))), .i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 lenp,
           .i64 (BitVec.ofNat 64 maxLen), .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22] tailPost := by
    rw [← lengthsLoop_eq]
    intro Lb' hLb' hrel'
    iStart as ⟨hPr, hLr, hWr, hHr, hR⟩
    wp_steps
    cases htl : (lengthsLoop P α maxLen L).2
    · -- no length above `maxLen`: the return
      simp only [show tlw false = 0 from rfl]
      wp_branch hbr
      · iApply (hk53 htl Lb' hLb' hrel')
        iFrame
      · exact absurd hbr (by decide)
    · simp only [show tlw true = 1 from rfl]
      wp_branch hbr
      · exact absurd hbr (by decide)
      · wp_steps
        wp_jump
        rw [show BitVec.zeroExtend 64 4#32 = BitVec.ofNat 64 (4 * 1) from by decide]
        have h52 : ∀ Wm' : List (BitVec 32), Wm'.length = 516 →
            Rel Wm' ((List.range' 1 α).foldl flattenStep W) α →
            (ptsTo (allocaBase 0 + 2064#64) .full (wordsBytes Wm') ∗
              (ptsTo (allocaBase 0) .full (wordsBytes Pm) ∗ ptsTo lenp .full Lb' ∗
               ptsTo (allocaBase 0 + 4128#64) .full (wordsBytes Hm) ∗ R)) ⊢
              VDec.V2.wpBlock onExit cfg hbMakeCodeLengthsIR allocaBase post 52
                [.i64 s1, .i64 x23, .i64 x20, .i64 s0, .i64 lenp, .i64 (BitVec.ofNat 64 maxLen),
                 .i64 (BitVec.ofNat 64 (α + 1)), .i64 x22, .i64 (BitVec.ofNat 64 (4 * (α + 1)))]
                tailPost := by
          intro Wm' hWm' hrelW
          rw [← flatten_eq] at hrelW
          have hrel0 := hrelW.set 0 0 (by rw [flatten_size]; omega) (by omega)
          iStart as ⟨hWr, hPr, hLr, hHr, hR⟩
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
          wp_jump
          iApply (hk5 htl Lb' (Wm'.set 0 0#32) hLb' hrel' (by simp [hWm']) hrel0)
          iFrame
        iApply (scale_loop s1 x23 x20 s0 lenp (BitVec.ofNat 64 maxLen) (BitVec.ofNat 64 (α + 1)) x22
          α hα258 _ α 1 W Wm (by omega) (Nat.le_refl _) hα hWm hWs hWrel hWlt h52)
        iFrame
  iStart as ⟨hWr, hHr, hPr, hLr, hR⟩
  wp_steps
  wp_jump
  rw [show BitVec.zeroExtend 64 1#32 = BitVec.ofNat 64 1 from by decide,
    show BitVec.zeroExtend 64 0#32 = BitVec.ofNat 64 (tlw false) from by decide]
  iApply (len_loop lenp (BitVec.ofNat 64 (4 * (α + 1))) s1 x23 x20 s0 x22 P Pm nN α maxLen hαn hnN
    hmax hPm hPrel hP _ α 1 L false Lb (by omega) (Nat.le_refl _) hα hLs hLb
    (fun k hk => by omega) h49)
  iFrame

end Bzip2ProofLib.Fn.BZ2_hbMakeCodeLengths
