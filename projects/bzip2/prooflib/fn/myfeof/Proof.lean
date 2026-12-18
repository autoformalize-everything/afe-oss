module

public import Bzip2ProofLib.StrictABI
public import Bzip2ProofLib.Atoms.Bzlib
public import fn.myfeof.Spec
import fn.myfeof.Decomp
import ProofLib.IPM
import ProofLib.VDec.V2

/-! Safety and termination of the AArch64 wrapper for `myfeof` (`bzlib.c:906-912`). -/

public section

namespace Bzip2ProofLib.Fn.myfeof

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open VDec.Lift VDec.V2
open Bzip2ProofLib.Atoms.Bzlib Bzip2ProofLib.Decomp.myfeof

/-- The machine contract for stdio callees satisfying the current execution anchors. -/
theorem myfeof_safe_withOom (pl : LinkPlacement) (fileOwn : BitVec 64 → SepProp)
    (stdioStack : Nat)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded myfeofAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded myfeofAtom pl)
    (hgetc : ctx ⊢ FnSpecAt (fun _ => False) (pl.symAddr "fgetc") (fgetcSpec fileOwn stdioStack))
    (hungetc : ctx ⊢
      FnSpecAt (fun _ => False) (pl.symAddr "ungetc") (ungetcSpec fileOwn stdioStack)) :
    AbiCallOk (fun _ => False) (pl.atomAddr myfeofAtom.id) ctx
      (myfeofSpec fileOwn stdioStack).toAbiSpec := by
  refine liftFn_abiCallOk_decompiled_withMaxCalleeStack myfeofAtom myfeofMachCFG myfeofHints
    myfeofIR (myfeofSpec fileOwn stdioStack) stdioStack hcode hven myfeof_decompiled ?_
    (hstack := rfl)
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
    (hchkShape := by dsimp only [myfeofSpec, CallSpec.fn1, CallSig.c]; decide)
  unfold myfeofSpec
  v2_start as [#hctx hfile]
  iDestruct (hgetc) with [#hctx] as #hread
  iDestruct (hungetc) with [#hctx] as #hpush
  wp_steps
  wp_call (fgetcSpec fileOwn stdioStack)
  · exact Nat.le_refl _
  simp only [fgetcSpec, CallSpec.fn1, CallSpec.a64, AbiVal.as64]
  iSplitL [hfile]
  · iExact hfile
  iIntros c hfile
  wp_steps
  wp_branch heof
  · wp_steps
    wp_jump
    wp_steps
    wp_ret
  · wp_steps
    wp_call (ungetcSpec fileOwn stdioStack)
    · exact Nat.le_refl _
    simp only [ungetcSpec, CallSpec.fn2, CallSpec.a64, AbiVal.as64]
    iSplitL [hfile]
    · iSplit
      · intro hc
        -- Adding one to the EOF sentinel would have set the zero flag.
        simp [conditionHolds_EQ_addPState, hc] at heof
      · iExact hfile
    iIntros _result hfile
    wp_steps
    wp_jump
    wp_steps
    wp_ret

/-- The linked `myfeof` returns safely through either branch, assuming the stdio calls
satisfy their contracts and return normally. -/
theorem myfeof_safe (pl : LinkPlacement) (fileOwn : BitVec 64 → SepProp) (stdioStack : Nat)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded myfeofAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded myfeofAtom pl)
    (hgetc : ctx ⊢
      StrictFnSpecAt (fun _ => False) (pl.symAddr "fgetc") (fgetcSpec fileOwn stdioStack))
    (hungetc : ctx ⊢
      StrictFnSpecAt (fun _ => False) (pl.symAddr "ungetc") (ungetcSpec fileOwn stdioStack)) :
    StrictAbiCallOk (fun _ => False) (pl.atomAddr myfeofAtom.id) ctx
      (myfeofSpec fileOwn stdioStack).toAbiSpec :=
  strict_abi_call_ok_of_context
    (myfeof_safe_withOom pl fileOwn stdioStack (strictMode ∗ ctx)
      ((sepConj_elim_right strictMode ctx).trans hcode)
      ((sepConj_elim_right strictMode ctx).trans hven)
      (fn_spec_at_of_strict_context hgetc)
      (fn_spec_at_of_strict_context hungetc))

end Bzip2ProofLib.Fn.myfeof
