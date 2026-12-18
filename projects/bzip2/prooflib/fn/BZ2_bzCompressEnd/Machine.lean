module

public import Bzip2ProofLib.StrictABI
public import fn.BZ2_bzCompressEnd.MachineSpec
public import Bzip2ProofLib.Atoms.Bzlib
import fn.BZ2_bzCompressEnd.Decomp
import ProofLib.VDec.V2
import ProofLib.IPM

public section

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.IR VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.BZ2_bzCompressEnd

namespace Bzip2ProofLib.Fn.BZ2_bzCompressEnd

/-- Read the callback and its context as a pair. Normalize the second address to its
offset from the stream, which is the form used by the surrounding field assertions. -/
private theorem loadFreeFields {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {addrIdx : Nat}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (stream freeFn opaqueArg : BitVec 64)
    (haddr : (envGet env addrIdx).as64 = stream + 64#64) :
    (ptsToU64 (stream + 64#64) .full freeFn ∗
        ptsToU64 (stream + 72#64) .full opaqueArg ∗
      (ptsToU64 (stream + 64#64) .full freeFn ∗
        ptsToU64 (stream + 72#64) .full opaqueArg -∗
        wpOps onExit cfg allocaBase rest (.i64 opaqueArg :: .i64 freeFn :: env) k)) ⊢
    wpOps onExit cfg allocaBase (.loadPair64 addrIdx :: rest) env k := by
  have h := wpOps_loadPair64 (onExit := onExit) (cfg := cfg) (allocaBase := allocaBase)
    (addrIdx := addrIdx) (env := env) (rest := rest) (K := k) (dq := .full)
    (length_leBytes64 freeFn) (length_leBytes64 opaqueArg)
  simpa only [haddr, BitVec.add_assoc, ← BitVec.ofNat_add, word64OfBytesLE_leBytes64, ptsToU64]
    using h

theorem bzCompressEnd_machine_withOom (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stack : Nat) (f : CloseFields)
    (initial afterArr1 afterArr2 afterFtab afterState arr1Own arr2Own ftabOwn stateRest : SepProp) :
    AbiCallOk onExit (pl.atomAddr bZ2_bzCompressEndAtom.id)
      (CodeAtomLoaded bZ2_bzCompressEndAtom pl)
      (bzCompressEndMachineSpec onExit stack f initial afterArr1 afterArr2 afterFtab afterState
        arr1Own arr2Own ftabOwn stateRest).toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_noRelocs bZ2_bzCompressEndAtom bzCompressEndMachCFG
    bzCompressEndHints bzCompressEndIR _ Entails.rfl bzCompressEnd_decompiled ?_
    (hchkSpec := ?_)
  case refine_2 =>
    unfold checkFnCallSpec bzCompressEndMachineSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, by rfl⟩
    · exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
    · change 32 ≤ 32 + stack
      omega
  unfold bzCompressEndMachineSpec
  have hbudget : 32 + stack - bzCompressEndHints.layout.frameSize = stack := by
    change 32 + stack - 32 = stack
    omega
  change FnV2Ok onExit (CallCfg.ofFn pl bzCompressEndMachCFG bzCompressEndHints
    (32 + stack - bzCompressEndHints.layout.frameSize)) _ _ _
  rw [hbudget]
  v2_start as [#hctx hpre]
  wp_steps
  wp_branch hstream
  · have hnull : a0 = 0 := by simpa using hstream
    simp only [closePre, closePost, ite_eq_left hnull]
    wp_steps
    wp_ret_raw
    simp only [ite_eq_left hnull]
    iFrame!
  have hnonnull : a0 ≠ 0 := by simpa using hstream
  simp only [closePre, closePost, ite_eq_right hnonnull, streamState, ptsToU64]
  iDestruct hpre as [hstate hpre]
  wp_steps
  wp_branch hstateNull
  · have hnull : f.state = 0 := by simpa using hstateNull
    wp_steps
    wp_jump
    wp_steps
    wp_ret_raw
    simp only [ite_eq_right hnonnull, ite_eq_left hnull]
    iFrame!
  have hstate : f.state ≠ 0 := by simpa using hstateNull
  simp only [ite_eq_right hstate]
  iDestruct hpre as [howner hpre]
  wp_steps
  wp_branch hownerEq
  · have hownerMatch : ¬ f.owner ≠ a0 := by simpa using hownerEq
    simp only [ite_eq_right hownerMatch, stateBuffers, ptsToU64]
    iDestruct hpre as [%hptrs [hfree [hopaque [hfields [hrest [halloc
      [harr1 [harr2 [hftab [#hfree1 [#hfree2 [#hfree3 #hfreeState]]]]]]]]]]]]
    iDestruct hfields as [hptr1 [hptr2 hptr3]]

    -- Free arr1 and advance to the next block.
    wp_steps
    wp_branch hnull
    · have : f.arr1 = 0 := by simpa using hnull
      exact (hptrs.1 this).elim
    wp_steps
    iApply (loadFreeFields a0 f.freeFn f.opaqueArg rfl)
    simp only [ptsToU64]
    iSplitL [hfree]
    · iExact hfree
    iSplitL [hopaque]
    · iExact hopaque
    iIntros [hfree hopaque]
    wp_call (freeSpec stack initial afterArr1 f.opaqueArg f.arr1 arr1Own)
    · exact Nat.le_refl stack
    simp only [freeSpec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD]
    iSplitL [halloc harr1]
    · iFrame!
    iIntros halloc
    wp_steps
    wp_jump

    -- Free arr2 and advance to the next block.
    wp_steps
    wp_branch hnull
    · have : f.arr2 = 0 := by simpa using hnull
      exact (hptrs.2.1 this).elim
    wp_steps
    iApply (loadFreeFields a0 f.freeFn f.opaqueArg rfl)
    simp only [ptsToU64]
    iSplitL [hfree]
    · iExact hfree
    iSplitL [hopaque]
    · iExact hopaque
    iIntros [hfree hopaque]
    wp_call (freeSpec stack afterArr1 afterArr2 f.opaqueArg f.arr2 arr2Own)
    · exact Nat.le_refl stack
    simp only [freeSpec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD]
    iSplitL []
    · iExact #hfree2
    iSplitL [halloc harr2]
    · iFrame!
    iIntros halloc
    wp_steps
    wp_jump

    -- Free ftab and advance to the next block.
    wp_steps
    wp_branch hnull
    · have : f.ftab = 0 := by simpa using hnull
      exact (hptrs.2.2 this).elim
    wp_steps
    iApply (loadFreeFields a0 f.freeFn f.opaqueArg rfl)
    simp only [ptsToU64]
    iSplitL [hfree]
    · iExact hfree
    iSplitL [hopaque]
    · iExact hopaque
    iIntros [hfree hopaque]
    wp_call (freeSpec stack afterArr2 afterFtab f.opaqueArg f.ftab ftabOwn)
    · exact Nat.le_refl stack
    simp only [freeSpec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD]
    iSplitL []
    · iExact #hfree3
    iSplitL [halloc hftab]
    · iFrame!
    iIntros halloc
    wp_steps
    wp_jump

    -- Free the EState and then clear the stream state pointer.
    wp_steps
    iApply (loadFreeFields a0 f.freeFn f.opaqueArg rfl)
    simp only [ptsToU64]
    iSplitL [hfree]
    · iExact hfree
    iSplitL [hopaque]
    · iExact hopaque
    iIntros [hfree hopaque]
    wp_steps
    wp_call (freeSpec stack afterFtab afterState f.opaqueArg f.state (stateAllocation f stateRest))
    · exact Nat.le_refl stack
    simp only [freeSpec, CallSpec.fn2_void, CallSpec.a64, CallSpec.listGetD,
      stateAllocation, stateBuffers, ptsToU64]
    iSplitL []
    · iExact #hfreeState
    iSplitL [halloc howner hptr1 hptr2 hptr3 hrest]
    · iFrame!
    iIntros halloc
    wp_steps
    wp_jump
    wp_steps
    wp_ret_raw
    simp only [ite_eq_right hnonnull, ite_eq_right hstate, ite_eq_right hownerMatch]
    iFrame!
  · have hownerNe : f.owner ≠ a0 := by simpa using hownerEq
    wp_steps
    wp_jump
    wp_steps
    wp_ret_raw
    simp only [ite_eq_right hnonnull, ite_eq_right hstate, ite_eq_left hownerNe]
    iFrame!

/-- With the strict token, each of the four callback contracts supports the current call
    rules. The error cases require the same resources in either interpretation. -/
private theorem close_pre_of_strict (onExit : ProcessOutcome → Prop) (stack : Nat)
    (f : CloseFields)
    (initial afterArr1 afterArr2 afterFtab afterState arr1Own arr2Own ftabOwn stateRest : SepProp)
    (stream : BitVec 64) :
    strictMode ∗ closePre onExit stack f initial afterArr1 afterArr2 afterFtab afterState
      arr1Own arr2Own ftabOwn stateRest stream StrictFnSpecAt ⊢
    closePre onExit stack f initial afterArr1 afterArr2 afterFtab afterState
      arr1Own arr2Own ftabOwn stateRest stream := by
  by_cases hstream : stream = 0
  · simp only [closePre, ite_eq_left hstream]
    exact sepConj_elim_right _ _
  by_cases hstate : f.state = 0
  · simp only [closePre, ite_eq_right hstream, ite_eq_left hstate]
    exact sepConj_elim_right _ _
  by_cases howner : f.owner ≠ stream
  · simp only [closePre, ite_eq_right hstream, ite_eq_right hstate, ite_eq_left howner]
    exact sepConj_elim_right _ _
  simp only [closePre, ite_eq_right hstream, ite_eq_right hstate, ite_eq_right howner]
  ipm enter as [pers hm, hstr, hown, hnonzero, hfree, hopaque, hbufs, hrest, hini, ha1, ha2,
    hft, pers hfree1, pers hfree2, pers hfree3, pers hfree4]
  ipm have pers hf1 consuming [hm, hfree1] by fn_spec_at_of_strict
  ipm have pers hf2 consuming [hm, hfree2] by fn_spec_at_of_strict
  ipm have pers hf3 consuming [hm, hfree3] by fn_spec_at_of_strict
  ipm have pers hf4 consuming [hm, hfree4] by fn_spec_at_of_strict
  ipm frame

/-- The machine code meets the original contract with strict-only `bzfree` callbacks. -/
theorem bzCompressEnd_machine (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (stack : Nat) (f : CloseFields)
    (initial afterArr1 afterArr2 afterFtab afterState arr1Own arr2Own ftabOwn stateRest : SepProp) :
    StrictAbiCallOk onExit (pl.atomAddr bZ2_bzCompressEndAtom.id)
      (CodeAtomLoaded bZ2_bzCompressEndAtom pl)
      (bzCompressEndMachineSpec onExit stack f initial afterArr1 afterArr2 afterFtab afterState
        arr1Own arr2Own ftabOwn stateRest StrictFnSpecAt).toAbiSpec := by
  refine strict_abi_call_ok_of_abi_call_ok
    (bzCompressEnd_machine_withOom onExit pl stack f initial afterArr1 afterArr2 afterFtab
      afterState arr1Own arr2Own ftabOwn stateRest) ?_
  intro rb
  dsimp only [bzCompressEndMachineSpec, CallSpec.toAbiSpec, CallSpec.fn1, CallSig.c,
    CallSig.readArgs, CallSpec.a64, AbiVal.as64]
  ipm enter as [pers hm, hcode, hpre]
  ipm have hready consuming [hm, hpre] by close_pre_of_strict
    onExit stack f initial afterArr1 afterArr2 afterFtab afterState arr1Own arr2Own ftabOwn
    stateRest rb.x0
  ipm frame

end Bzip2ProofLib.Fn.BZ2_bzCompressEnd
