(* The result: Floyd's semax_body for forward_exit (forward_exit.c) against its spec (Spec.v) is
   false, although the function meets the spec. The step from Floyd to veric is VST's own exported
   soundness theorem, so the same holds of VST's semax_body however it is proved: no sound rule for
   goto can conclude it. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Goto.refutation.forward_exit Bzip2VST.Goto.refutation.Spec.
Require Bzip2VST.Goto.refutation.Refute.

Lemma lookup_forward_exit :
  Maps.PTree.get _forward_exit (glob_specs (nofunc_tycontext Vprog (augment_funspecs prog Gprog)))
  = Some (snd forward_exit_spec).
Proof. reflexivity. Qed.

Theorem forward_exit_not_semax_body : ~ semax_body Vprog Gprog f_forward_exit forward_exit_spec.
Proof.
  intro H. apply prog_correct in H.
  apply SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound in H.
  exact (Bzip2VST.Goto.refutation.Refute.veric_false _ lookup_forward_exit H).
Qed.

Print Assumptions forward_exit_not_semax_body.
(* For comparison: what VST's own soundness theorem rests on. *)
Print Assumptions SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound.
