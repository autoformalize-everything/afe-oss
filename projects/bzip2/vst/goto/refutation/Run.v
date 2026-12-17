(* Veric half, general part: what a jsafeN run says about the state it reaches. *)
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
Require Import VST.veric.age_to_resource_at.
Import compcert.lib.Maps.
Import Ctypes Clight_core.
Local Open Scope nat_scope.
Local Open Scope pred.

Notation wsat := invariants.wsat.
Notation ghost_set := invariants.ghost_set.
Notation g_en := invariants.g_en.

Section Run.
Context (Espec : OracleKind) (gx : genv).

(* c is safe for n more steps, in a world whose invariants hold. *)
Definition running (z : OK_ty) (n : nat) (c : CC_core) : Prop :=
  exists jm jz w,
    level jm = n /\ jsafeN (@OK_spec Espec) gx z c jm /\
    join (m_phi jm) w (m_phi jz) /\ mem_sub (m_dry jm) (m_dry jz) /\
    app_pred (wsat * ghost_set g_en Ensembles.Full_set) w /\
    joins (ghost_of (m_phi jz))
      (ghost_fmap (approx n) (approx n) (Some (ext_ref z, NoneP) :: nil)).

Lemma running_fupd : forall z n c jm jz w,
  level jm = S n ->
  jm_fupd z Ensembles.Full_set Ensembles.Full_set (jsafeN (@OK_spec Espec) gx z c) jm ->
  join (m_phi jm) w (m_phi jz) -> mem_sub (m_dry jm) (m_dry jz) ->
  app_pred (wsat * ghost_set g_en Ensembles.Full_set) w ->
  joins (ghost_of (m_phi jz))
      (ghost_fmap (approx (S n)) (approx (S n)) (Some (ext_ref z, NoneP) :: nil)) ->
  running z (S n) c.
Proof.
  intros z n c jm jz w Hl H J Hsub Hw Hj.
  assert (Hlz : level jz = S n).
  { apply join_level in J as [J1 J2]. rewrite <- !level_juice_level_phi in *. congruence. }
  specialize (H jm w jz (rt_refl _ _ _) J Hsub Hw (Some (ext_ref z, NoneP) :: nil)).
  spec H. apply join_sub_refl.
  rewrite Hlz in H. specialize (H Hj).
  destruct H as (m' & Hj' & (Hd & Hl' & Hr) & [H0 | (m2 & w2 & J2 & Hsub2 & Hw2 & Hsafe)]).
  - rewrite Hl', Hlz in H0. discriminate.
  - exists m2, m', w2. repeat split; auto; try apply Hsub2.
    apply join_level in J2 as [J1 J2]. rewrite <- !level_juice_level_phi in *. congruence.
Qed.

(* A step that leaves memory alone. *)
Lemma running_step : forall z n c c1,
  running z (S (S n)) c ->
  cl_at_external c = None -> cl_halted c = None ->
  (forall m c' m', cl_step gx c m c' m' -> c' = c1 /\ m' = m) ->
  running z (S n) c1.
Proof.
  intros z n c c1 (jm & jz & w & Hl & Hsafe & J & Hsub & Hw & Hj) Hext Hhalt Hdet.
  inv Hsafe.
  - congruence.
  - destruct H as (Hstep & Hdecay & Hl1 & Hg).
    apply Hdet in Hstep as [-> Hm].
    assert (Hl' : level m' = S n) by congruence.
    assert (Hlz : level jz = S (S n)).
    { apply join_level in J as [J1 J2]. rewrite <- !level_juice_level_phi in *. congruence. }
    destruct (age1 jz) as [jz'|] eqn:Haz.
    2:{ apply age1_level0 in Haz. congruence. }
    pose proof (age_jm_phi Haz) as Hap. pose proof (age_jm_dry Haz) as Had.
    destruct (age1_join2 _ J Hap) as (a & b & Jab & Haa & Hab).
    assert (Hphi : m_phi m' = a).
    { assert (Hla : level a = S n).
      { apply age_level in Haa. rewrite <- level_juice_level_phi in Haa. congruence. }
      apply rmap_ext.
      - rewrite <- level_juice_level_phi. congruence.
      - intros l.
        rewrite (age1_resource_at _ _ Haa l (m_phi jm @ l)
                   ltac:(symmetry; apply resource_at_approx)).
        destruct Hdecay as [_ Hdecay]. destruct (Hdecay l) as [Hnb Hcase].
        rewrite <- level_juice_level_phi, Hl' in Hcase. rewrite Hla.
        destruct Hcase as [Hc | [Hc | [Hc | Hc]]].
        + symmetry; exact Hc.
        + destruct Hc as (sh & wsh & v & v' & H1 & H2).
          rewrite H1, H2. f_equal. f_equal.
          assert (contents_at (m_dry jm) l = v).
          { destruct (m_phi jm @ l) eqn:E; simpl in H1; try discriminate.
            injection H1; intros. subst.
            eapply (juicy_mem_contents jm); eauto. }
          assert (contents_at (m_dry m') l = v') by (eapply (juicy_mem_contents m'); eauto).
          rewrite Hm in *. congruence.
        + destruct Hc as [Hge (v & H2)].
          rewrite <- Hm in Hge.
          pose proof (juicy_mem_alloc_cohere m' l Hge) as Hno. congruence.
        + destruct Hc as (v & pp & H1 & H2).
          pose proof (juicy_mem_access jm l) as A1. pose proof (juicy_mem_access m' l) as A2.
          rewrite H1 in A1. rewrite H2 in A2. rewrite Hm in A2. rewrite A1 in A2.
          simpl in A2. unfold perm_of_sh in A2. rewrite !if_true in A2 by auto.
          rewrite ?if_true in A2 by auto.
          destruct (eq_dec Share.bot Share.bot); congruence.
      - rewrite Hg. rewrite (age1_ghost_of _ _ Haa). rewrite Hl', Hla. auto. }
    subst a.
    eapply (running_fupd z n c1 m' jz' b); auto.
    + rewrite Hm, <- Had. exact Hsub.
    + eapply pred_hereditary; eauto.
    + rewrite (age1_ghost_of _ _ Hap).
      assert (level (m_phi jz') = S n) as ->.
      { apply age_level in Hap. rewrite <- !level_juice_level_phi in *. congruence. }
      destruct Hj as [g Hj].
      apply (ghost_fmap_join _ _ _ (approx (S n)) (approx (S n))) in Hj.
      rewrite ghost_fmap_fmap, approx_oo_approx', approx'_oo_approx in Hj by lia.
      eexists; eauto.
  - change (cl_at_external c = Some (e, args)) in H. congruence.
  - simpl in H. contradiction.
Qed.

Lemma running_stuck : forall z n c,
  running z (S n) c ->
  cl_at_external c = None -> cl_halted c = None ->
  (forall m c' m', ~ cl_step gx c m c' m') -> False.
Proof.
  intros z n c (jm & jz & w & Hl & Hsafe & _) Hext Hhalt Hstuck.
  inv Hsafe.
  - congruence.
  - destruct H as [Hstep _]. eapply Hstuck, Hstep.
  - change (cl_at_external c = Some (e, args)) in H. congruence.
  - simpl in H. contradiction.
Qed.

End Run.
