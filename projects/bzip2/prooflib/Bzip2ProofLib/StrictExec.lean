module

public import ProofLib.Logic.Core
import all ProofLib.Logic.Core
import all ProofLib.Logic.CoreGeneric
import all ProofLib.Core.Model

/-! Compatibility of ProofLib's AArch64 call contracts with strict execution at `72cffaef`. -/

public section

namespace Bzip2ProofLib

open Arm64.Process AsmCore AtomSep

local infixr:60 " ∗ₛ " => AtomSep.sepConj
local infix:50 " ⊢ₛ " => AtomSep.Entails
local infix:50 " ⊢ᵢ " => Iris.BI.BIBase.Entails

/-- The execution anchor used by `72cffaef`, in the current model. -/
def StrictExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : SepProp :=
  SepProp.ofU (ExecAtStrictRawCore arm64ModelArch onExit pc)

/-- A persistent token for the strict machine interpretation. -/
def strictMode : SepProp :=
  SepProp.ofU (ownFragCore arm64LinuxCpuView RegWidth fragStrictModeCore)

instance : SepPersistent strictMode :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_of_coreId (P := strictMode.raw)
    (coreValCore_eq_self_of_fields arm64LinuxCpuView RegWidth (f := fragStrictModeCore) rfl rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (by rfl))

/-- The original strict anchor is the first conjunct of the current anchor. -/
theorem strict_exec_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    ExecAt onExit pc ⊢ₛ StrictExecAt onExit pc := by
  simp only [Entails_unseal, StrictExecAt, ExecAt_toU]
  exact Iris.BI.and_elim_l

/-- With the strict token, both OOM-tolerant anchors have contradictory premises. -/
theorem exec_at_of_strict {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    strictMode ∗ₛ StrictExecAt onExit pc ⊢ₛ ExecAt onExit pc := by
  simp only [Entails_unseal, sepConj_toU, strictMode, StrictExecAt, ExecAt_toU]
  change Iris.BI.BIBase.sep (ownFragCore arm64LinuxCpuView RegWidth fragStrictModeCore)
    (ExecAtStrictRawCore arm64ModelArch onExit pc) ⊢ᵢ ExecAtRawCore arm64ModelArch onExit pc
  unfold ExecAtRawCore
  refine Iris.BI.and_intro Iris.BI.sep_elim_right (Iris.BI.and_intro ?_ ?_)
  · unfold ExecAtOomRawCore
    refine Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun s =>
      Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
    exact (Iris.BI.sep_elim_left.trans (Iris.BI.sep_symm.trans
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)))).trans
      ((stateInterpOomCore_true_strictMode_false arm64LinuxCpuView RegWidth s).trans
        (Iris.BI.pure_elim' False.elim))
  · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
    refine Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun _ =>
      Iris.BI.forall_intro fun _ => Iris.BI.forall_intro fun s =>
      Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
    exact (Iris.BI.sep_symm.trans (Iris.BI.sep_mono
      sep_elim_l_core (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left))).trans
      ((stateInterpOomCore_true_strictMode_false arm64LinuxCpuView RegWidth s).trans
        (Iris.BI.pure_elim' False.elim))

/-- Mint the token from the strict machine interpretation when the anchor is invoked. -/
theorem strict_exec_at_of_guarded {P : SepProp} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} (h : strictMode ∗ₛ P ⊢ₛ StrictExecAt onExit pc) :
    P ⊢ₛ StrictExecAt onExit pc := by
  simp only [Entails_unseal, sepConj_toU, strictMode, StrictExecAt] at h ⊢
  unfold ExecAtStrictRawCore
  refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
    Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun s =>
    Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
  have hmint : StateInterpTraceHCore arm64LinuxCpuView RegWidth box.val horizon tr s ⊢ᵢ
      Iris.bupd (Iris.BI.BIBase.sep (ownFragCore arm64LinuxCpuView RegWidth fragStrictModeCore)
        (StateInterpTraceHCore arm64LinuxCpuView RegWidth box.val horizon tr s)) := by
    unfold StateInterpTraceHCore
    refine ((Iris.BI.sep_mono
      (stateInterpCore_mint_strictMode arm64LinuxCpuView RegWidth s) .rfl).trans
      Iris.BIUpdate.frame_right).trans (Iris.BIUpdate.mono ?_)
    exact (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
  refine (Iris.BI.sep_symm.trans ((Iris.BI.sep_mono hmint .rfl).trans
    Iris.BIUpdate.frame_right)).trans ?_
  refine (Iris.BIUpdate.mono (Iris.BI.sep_symm.trans ?_)).trans Iris.BIUpdate.trans
  refine Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono
    (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr) .rfl).trans ?_)
  change Iris.BI.BIBase.sep (ownFragCore arm64LinuxCpuView RegWidth fragStrictModeCore) P.toU ⊢ᵢ
    ExecAtStrictRawCore arm64ModelArch onExit pc at h
  have hAtState := ((((h.trans (Iris.BI.forall_elim box)).trans
    (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s))
  exact (Iris.BI.sep_mono (Iris.BI.wand_elim hAtState) .rfl).trans (Iris.BI.wand_elim .rfl)

end Bzip2ProofLib
