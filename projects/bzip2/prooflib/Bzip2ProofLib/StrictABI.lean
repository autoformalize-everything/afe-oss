module

public import Bzip2ProofLib.StrictExec
public import ProofLib.ABI.V2.FnSpecAt

/-! Strict AAPCS64 contracts and their compatibility with the current call rules. -/

public section

namespace Bzip2ProofLib

open Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM

/-- The old weakest precondition uses the strict anchor at both ends of the continuation. -/
@[expose] def StrictWpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → SepProp) : SepProp :=
  (∀ₛ pc', post pc' -∗ StrictExecAt onExit pc') -∗ StrictExecAt onExit pc

/-- The persistent call contract under the strict weakest precondition. -/
@[expose] def StrictFnSpecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
    regsOwn rb -∗ StackBelow rb.sp cap -∗ spec.pre (spec.sig.readArgs rb) -∗
    StrictWpAt onExit pc (fun pc' => ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')))

instance (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (spec : CallSpec) :
    SepPersistent (StrictFnSpecAt onExit pc spec) := by
  unfold StrictFnSpecAt
  infer_instance

/-- The AAPCS64 call guarantee of `72cffaef`, with the strict anchor at entry and return. -/
@[expose] def StrictAbiCallOk (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) (spec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (rb : MachineRegs) (cap : Nat), rb.sp.toNat % 16 = 0 → spec.stackNeed ≤ cap →
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ⊢
      StrictWpAt onExit entry (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb')

private theorem wp_at_of_strict {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → SepProp} :
    strictMode ∗ StrictWpAt onExit pc post ⊢ WpAt onExit pc post := by
  unfold StrictWpAt WpAt
  ipm enter as [pers hmode, hwp]
  ipm intro hcont
  ipm goal apply by exec_at_of_strict
  ipm goal split left []
  · ipm goal exact hmode
  · ipm goal apply hyp hwp
    ipm intro pc', hpost
    ipm have hexec from hyp hcont with [val pc', hyp hpost]
    ipm goal apply by strict_exec_at
    ipm goal exact hexec

/-- In a strict world, the original callee contract can be used by the current call rules. -/
theorem fn_spec_at_of_strict {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {spec : CallSpec} :
    strictMode ∗ StrictFnSpecAt onExit entry spec ⊢ FnSpecAt onExit entry spec := by
  unfold FnSpecAt StrictFnSpecAt
  ipm enter as [pers hmode, pers hfn]
  ipm update intro
  ipm intro rb, cap, halign, hregs, hstack, hpre
  ipm have hwp from hyp hfn with [val rb, val cap, hyp halign, hyp hregs, hyp hstack, hyp hpre]
  ipm goal apply by wp_at_of_strict
  ipm frame

/-- Use a strict callee contract already provided by the function's context. -/
theorem fn_spec_at_of_strict_context {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : CallSpec} (h : ctx ⊢ StrictFnSpecAt onExit entry spec) :
    strictMode ∗ ctx ⊢ FnSpecAt onExit entry spec :=
  (sepConj_mono_right strictMode h).trans fn_spec_at_of_strict

private theorem strict_wp_at_of_wp_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : strictMode ∗ P ⊢ P') (h : P' ⊢ WpAt onExit pc post) :
    P ⊢ StrictWpAt onExit pc post := by
  unfold StrictWpAt
  apply sepImp_intro
  apply strict_exec_at_of_guarded
  ipm enter as [pers hmode, hpre', hcont]
  ipm have hready consuming [hmode, hpre'] by hpre
  ipm have hwp consuming hready by h
  ipm ctx unfold [WpAt]
  ipm goal apply by strict_exec_at
  ipm goal apply hyp hwp
  ipm intro pc', hpost
  ipm have hstrict from hyp hcont with [val pc', hyp hpost]
  ipm goal apply by exec_at_of_strict
  ipm frame

/-- Transfer a current caller proof to the original strict guarantee. The precondition
    translation may use the strict token. The stack requirement and postcondition are shared. -/
theorem strict_abi_call_ok_of_abi_call_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx ctx' : SepProp} {spec spec' : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx' spec' flavor)
    (hpre : ∀ rb, strictMode ∗ (ctx ∗ spec.pre rb) ⊢ ctx' ∗ spec'.pre rb)
    (hstack : spec'.stackNeed = spec.stackNeed := by rfl)
    (hpost : spec'.post = spec.post := by rfl) : StrictAbiCallOk onExit entry ctx spec flavor := by
  intro rb cap hsp hcap
  have hreach := AbiCallOk.def_iff.mp h rb cap hsp (hstack ▸ hcap)
  rw [hpost] at hreach
  apply strict_wp_at_of_wp_at _ (wpAt_of_reaches hreach)
  ipm enter as [pers hmode, hctx, hregs, hstack, hpre']
  ipm have [hctx', hpre''] consuming [hmode, hctx, hpre'] by hpre rb
  ipm frame

/-- Specialization for external contracts in the context, with the same ABI spec. -/
theorem strict_abi_call_ok_of_context {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry (strictMode ∗ ctx) spec flavor) :
    StrictAbiCallOk onExit entry ctx spec flavor :=
  strict_abi_call_ok_of_abi_call_ok h (fun _ => by
    rw [sepConj_assoc]
    exact Entails.rfl)

/-- A current ABI guarantee with the same precondition also gives the strict guarantee. -/
theorem strict_abi_call_ok {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx spec flavor) : StrictAbiCallOk onExit entry ctx spec flavor :=
  strict_abi_call_ok_of_abi_call_ok h (fun _ => sepConj_elim_right _ _)

end Bzip2ProofLib
