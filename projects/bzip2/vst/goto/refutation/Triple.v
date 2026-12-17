(* A veric triple [semax' Delta P c R] makes c safe inside any function f0 that [guard_environ]
   accepts, which looks only at f0's variables and return type. The other premises are the
   triple's own: [believe] for the callees, and a continuation that takes c's exits. f0's body
   plays no part. *)
Require Import VST.veric.juicy_base.
Require Import VST.veric.juicy_mem VST.veric.juicy_mem_lemmas VST.veric.juicy_mem_ops.
Require Import VST.veric.res_predicates.
Require Import VST.veric.extend_tc.
Require Import VST.veric.Clight_seplog.
Require Import VST.veric.Clight_assert_lemmas.
Require Import VST.veric.Clight_core.
Require Import VST.sepcomp.extspec.
Require Import VST.sepcomp.step_lemmas.
Require Import VST.veric.juicy_extspec.
Require Import VST.veric.tycontext.
Require Import VST.veric.expr2.
Require Import VST.veric.expr_lemmas.
Require Import VST.veric.semax.
Require Import VST.veric.semax_lemmas.
Require Import VST.veric.Clight_lemmas.
Require Import VST.veric.initial_world.
Require Import VST.veric.Clight_initial_world.
Require Import VST.veric.semax_prog.
Require Import VST.veric.ghost_PCM.
Require VST.veric.invariants.
Import compcert.lib.Maps.
Import Ctypes Clight_core.
Require Import Bzip2VST.Goto.refutation.Run.
Local Open Scope nat_scope.
Local Open Scope pred.

Lemma semax'_runs : forall {CS: compspecs} (Espec: OracleKind) (gx: genv)
    Delta P c R f0 ve te (z: @OK_ty Espec) n (jm jz: juicy_mem) (w: rmap),
  semax' Espec Delta P c R (S n) ->
  cenv_sub (@cenv_cs CS) (genv_cenv gx) ->
  @believe CS Espec Delta gx Delta (S n) ->
  rguard Espec gx Delta f0 (frame_ret_assert R (fun _ => TT)) Kstop (S n) ->
  level jm = S n ->
  let rho := construct_rho (filter_genv gx) ve te in
  guard_environ Delta f0 rho ->
  app_pred (TT * P rho) (m_phi jm) -> app_pred (funassert Delta rho) (m_phi jm) ->
  join (m_phi jm) w (m_phi jz) -> mem_sub (m_dry jm) (m_dry jz) ->
  app_pred (wsat * ghost_set g_en Ensembles.Full_set) w ->
  joins (ghost_of (m_phi jz))
      (ghost_fmap (approx (S n)) (approx (S n)) (Some (ext_ref z, NoneP) :: nil)) ->
  running Espec gx z (S n) (State f0 c Kstop ve te).
Proof.
  intros CS Espec gx Delta P c R f0 ve te z n jm jz w Hsx Hcenv Hbel Hrg Hl rho Hge HP Hfa J
    Hsub Hw Hj.
  eapply running_fupd; eauto.
  apply assert_safe_jsafe. fold rho.
  rewrite semax_fold_unfold in Hsx.
  specialize (Hsx gx Delta CS _ _ (necR_refl _) (ext_refl _)).
  spec Hsx. { split; [apply tycontext_sub_refl | split; [apply cenv_sub_refl | exact Hcenv]]. }
  specialize (Hsx _ _ (necR_refl _) (ext_refl _) Hbel Kstop (fun _ => TT) f0 _ _
                (necR_refl _) (ext_refl _)).
  spec Hsx. { split; [ | exact Hrg]. repeat intro. reflexivity. }
  specialize (Hsx te ve (m_phi jm)).
  spec Hsx. { rewrite <- level_juice_level_phi. lia. }
  apply (Hsx _ _ (necR_refl _) (ext_refl _)).
  split; [split|]; auto.
Qed.
