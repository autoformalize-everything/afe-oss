(* The veric half. No funspecs G that give forward_exit (forward_exit.c) the spec of Spec.v can
   have VST's semax_prog for the program (veric_false). From semax_prog, VST's [believe] gives the
   triple of forward_exit's body; [semax'_runs] (Triple.v) runs that triple inside f0 below, a
   function with no labels, from x = -1. After five steps the body is at [goto out], and in f0 a
   goto has no Clight step. *)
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
Require VST.veric.NullExtension VST.veric.SeparationLogic.
Import compcert.lib.Maps.
Import Ctypes Clight_core.
Require Import Bzip2VST.Goto.refutation.Run Bzip2VST.Goto.refutation.Triple.
Require Bzip2VST.Goto.refutation.forward_exit.
Require Bzip2VST.Goto.refutation.Spec Bzip2VST.Goto.refutation.Pre.
Import Bzip2VST.Goto.refutation.forward_exit.
Local Open Scope nat_scope.
Local Open Scope pred.

Notation NE := NullExtension.Espec.
#[local] Existing Instance Spec.CompSpecs.

(* The function the triple is run in. It has no label at all. *)
Definition f0 : function :=
  {| fn_return := tint; fn_callconv := cc_default; fn_params := nil; fn_vars := nil;
     fn_temps := nil; fn_body := Sskip |}.

Definition te0 : temp_env :=
  PTree.set _r Vundef (PTree.set _x (Vint (Int.repr (-1))) (PTree.empty val)).

(* Names for the pieces of forward_exit's body (notations, so the terms stay the same). *)
Notation rho0 := (construct_rho (filter_genv (globalenv prog)) empty_env te0).
Notation x_lt_0 := (Ebinop Olt (Etempvar _x tint) (Econst_int (Int.repr 0) tint) tint).
Notation set_r := (Sset _r (Eunop Oneg (Econst_int (Int.repr 1) tint) tint)).
Notation then_branch := (Ssequence set_r (Sgoto _out)).

(* The body's only exit is a return, and f0 may return. *)
Lemma rguard_return : forall gx Delta Q F G n,
  rguard NE gx Delta f0
    (frame_ret_assert (frame_ret_assert (function_body_ret_assert tint Q) F) G) Kstop n.
Proof.
  intros gx Delta Q F G n ek vl te ve w Hw w' w'' Hn He [[Hge HP] Hfa].
  destruct ek.
  - simpl in HP. destruct HP as [_ (? & ? & _ & (? & ? & _ & HP & _) & _)]. destruct HP.
  - simpl in HP. destruct HP as [_ (? & ? & _ & (? & ? & _ & HP & _) & _)]. destruct HP.
  - simpl in HP. destruct HP as [_ (? & ? & _ & (? & ? & _ & HP & _) & _)]. destruct HP.
  - simpl in HP. destruct HP as (? & ? & _ & (? & ? & _ & HP & _) & _).
    destruct vl as [v|]; [|destruct HP].
    destruct HP as [Htc _].
    assert (exists i, v = Vint i) as [i ->].
    { simpl in Htc. destruct v; simpl in Htc; try contradiction. eauto. }
    intros ora jm Hc Hrho Hphi Hl e v' Hev Hcast.
    assert (ve = empty_env) as ->.
    { destruct Hge as (_ & Hve & _). apply PTree.extensionality. intros id.
      rewrite PTree.gempty. specialize (Hve id). simpl in Hve.
      unfold Map.get, make_venv in Hve.
      destruct (ve ! id) as [[b t]|] eqn:E; [contradiction | reflexivity]. }
    eapply jsafeN_local_step.
    { eapply step_return_1; eauto. }
    intros jm' Hage. apply jsafeN_halted with (i := i); simpl; [discriminate | exact I].
Qed.

(* The initial world of the program, with its invariants, in the form [running] wants. *)
Lemma world : forall G m n,
  @semax_prog NE Spec.CompSpecs prog tt Spec.Vprog G ->
  Genv.init_mem prog = Some m ->
  exists (jm jz : juicy_mem) (w : rmap),
    level jm = S n /\
    app_pred (funassert (nofunc_tycontext Spec.Vprog G) (empty_environ (globalenv prog)))
      (m_phi jm) /\
    join (m_phi jm) w (m_phi jz) /\ mem_sub (m_dry jm) (m_dry jz) /\
    app_pred (wsat * ghost_set g_en Ensembles.Full_set) w /\
    joins (ghost_of (m_phi jz))
      (ghost_fmap (approx (S n)) (approx (S n)) (Some (ext_ref tt, NoneP) :: nil)).
Proof.
  intros G m n Hprog Hm.
  destruct (@semax_prog_rule NE Spec.CompSpecs Spec.Vprog G prog m O tt
              ltac:(repeat intro; exact I) Hprog Hm) as (b0 & q & _ & Hw).
  destruct (Hw (S n)) as (jm & _ & Hl & Hgh & (jz & Jz & Hd & _) & _ & _ & _ & Hfa).
  exists jm, jz, (wsat_rmap (m_phi jm)).
  split; [exact Hl|]. split; [exact Hfa|]. split; [exact Jz|].
  split; [rewrite Hd; repeat (split; auto)|]. split; [apply wsat_rmap_wsat|].
  assert (Hlz : level (m_phi jz) = S n).
  { apply join_level in Jz as [J1 _]. rewrite <- level_juice_level_phi in J1. congruence. }
  assert (joins (ghost_of (m_phi jz)) (Some (ext_ref tt, NoneP) :: nil)) as [g J].
  { apply ghost_of_join in Jz. unfold wsat_rmap in Jz. rewrite ghost_of_make_rmap in Jz.
    inv Jz.
    { match goal with E : nil = ghost_of (m_phi jm) |- _ => rewrite <- E in Hgh end.
      discriminate. }
    match goal with E : _ :: _ = ghost_of (m_phi jm) |- _ => rewrite <- E in Hgh end.
    injection Hgh as ->.
    match goal with E : join (Some _) None _ |- _ => inv E end.
    eexists; constructor; constructor.
    instantiate (1 := (_, _)); split; simpl; [|hnf; eauto].
    apply ext_ref_join. }
  apply (ghost_fmap_join _ _ _ (approx (S n)) (approx (S n))) in J.
  rewrite <- Hlz in J at 1 2. rewrite ghost_of_approx in J. eexists; exact J.
Qed.

(* forward_exit's type context. *)
Definition D (G : funspecs) : tycontext :=
  func_tycontext' f_forward_exit (nofunc_tycontext Spec.Vprog G).

Lemma tc_glob_gen : forall (F : genviron) X Y ve te ve' te',
  X = Y -> typecheck_glob_environ (ge_of (construct_rho F ve te)) X ->
  typecheck_glob_environ (ge_of (construct_rho F ve' te')) Y.
Proof. intros; subst; exact H0. Qed.

Lemma glob_types_D : forall G, glob_types (Delta1 Spec.Vprog G) = glob_types (D G).
Proof. intros. reflexivity. Qed.

(* Stated for any environment, which keeps the kernel from unfolding the concrete one at Qed. *)
Lemma tc_glob : forall G (ve : env) (te : temp_env),
  list_norepet (prog_defs_names prog) ->
  match_globvars (prog_vars prog) Spec.Vprog = true ->
  match_fdecs (prog_funct prog) G ->
  typecheck_glob_environ (ge_of (construct_rho (filter_genv (globalenv prog)) ve te))
    (glob_types (D G)).
Proof.
  intros G ve te Hn Hv Hf.
  pose proof (semax_prog_typecheck_aux Spec.Vprog G prog 1%positive Hn Hv Hf) as H.
  destruct H as (_ & _ & Hg).
  exact (tc_glob_gen _ _ _ _ _ ve te (glob_types_D G) Hg).
Qed.

(* f0's frame satisfies the typing side of the triple: [guard_environ] looks only at the
   variables and the return type, so it cannot tell f0 from forward_exit. *)
Lemma guard_environ_f0 : forall G,
  list_norepet (prog_defs_names prog) ->
  match_globvars (prog_vars prog) Spec.Vprog = true ->
  match_fdecs (prog_funct prog) G ->
  guard_environ (D G) f0 rho0.
Proof.
  intros G Hn Hv Hf. split; [split; [|split]|split].
  - intros id ty Hid. unfold D in Hid. simpl in Hid.
    change (Map.get (te_of rho0) id) with (te0 ! id).
    rewrite !PTree.gsspec, !PTree.gempty in Hid.
    destruct (peq id _x) as [->|Hx]; [|destruct (peq id _r) as [->|Hr]].
    + inv Hid. exists (Vint (Int.repr (-1))). split; [reflexivity|]. intros _. exact I.
    + inv Hid. exists Vundef. split; [reflexivity|]. intros X; congruence.
    + discriminate.
  - intros id ty. simpl. unfold make_venv, Map.get, empty_env. rewrite !PTree.gempty.
    split; [discriminate | intros [? ?]; discriminate].
  - apply tc_glob; auto.
  - intros id. exact I.
  - reflexivity.
Qed.

Lemma funassert_rho : forall Delta Delta' rho rho' w,
  glob_specs Delta = glob_specs Delta' -> ge_of rho = ge_of rho' ->
  app_pred (funassert Delta rho) w -> app_pred (funassert Delta' rho') w.
Proof. intros. unfold funassert, funspecs_assert in *. rewrite <- H, <- H0. exact H1. Qed.

Lemma ge_of_empty_environ : forall gx, ge_of (empty_environ gx) = filter_genv gx.
Proof. reflexivity. Qed.

Lemma ge_of_construct_rho : forall F ve te, ge_of (construct_rho F ve te) = F.
Proof. reflexivity. Qed.

(* Each of the five steps is the only one possible (by inversion; no determinism axiom). *)
Ltac no_skip :=
  match goal with E : _ = Sskip \/ _ |- _ => destruct E as [E|E]; discriminate E end.

Lemma det_seq : forall gx s1 s2 k ve te m c' m',
  cl_step gx (State f0 (Ssequence s1 s2) k ve te) m c' m' ->
  c' = State f0 s1 (Kseq s2 k) ve te /\ m' = m.
Proof. intros. inv H; try no_skip. auto. Qed.

Lemma det_skip_seq : forall gx s k ve te m c' m',
  cl_step gx (State f0 Sskip (Kseq s k) ve te) m c' m' -> c' = State f0 s k ve te /\ m' = m.
Proof. intros. inv H; try no_skip; [auto | contradiction]. Qed.

(* What follows the if: r = x; out: return r; *)
Definition REST : statement :=
  Ssequence (Sset _r (Etempvar _x tint)) (Slabel _out (Sreturn (Some (Etempvar _r tint)))).
Definition te1 : temp_env := PTree.set _r (Vint (Int.neg (Int.repr 1))) te0.

Lemma det_if : forall gx k m c' m',
  cl_step gx (State f0 (Sifthenelse x_lt_0 then_branch Sskip) k empty_env te0) m c' m' ->
  c' = State f0 then_branch k empty_env te0 /\ m' = m.
Proof.
  intros. inv H; try no_skip.
  assert (Ex : te0 ! _x = Some (Vint (Int.repr (-1)))) by reflexivity.
  match goal with E : Clight.eval_expr _ _ _ _ _ _ |- _ => inv E end;
    [| match goal with E : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E end].
  match goal with E : Clight.eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inv E end;
    [| match goal with E : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E end].
  match goal with E : Clight.eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E end;
    [| match goal with E : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E end].
  match goal with E : te0 ! _x = Some _ |- _ => rewrite Ex in E; injection E as <- end.
  match goal with E : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
    vm_compute in E; injection E as <- end.
  match goal with E : Cop.bool_val _ _ _ = Some _ |- _ =>
    vm_compute in E; injection E as <- end.
  auto.
Qed.

Lemma det_set : forall gx k m c' m',
  cl_step gx (State f0 set_r k empty_env te0) m c' m' ->
  c' = State f0 Sskip k empty_env te1 /\ m' = m.
Proof.
  intros. inv H; try no_skip.
  match goal with E : Clight.eval_expr _ _ _ _ _ _ |- _ => inv E end;
    [| match goal with E : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E end].
  match goal with E : Clight.eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inv E end;
    [| match goal with E : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv E end].
  match goal with E : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
    change (Some (Vint (Int.neg (Int.repr 1))) = Some v) in E; injection E as <- end.
  auto.
Qed.

(* Run in f0, the body reaches [goto out] in five steps, and there it is stuck. *)
Lemma run_stuck : forall gx,
  running NE gx tt 8 (State f0 (fn_body f_forward_exit) Kstop empty_env te0) -> False.
Proof.
  intros gx Hrun.
  apply running_step with
      (c1 := State f0 (Sifthenelse x_lt_0 then_branch Sskip) (Kseq REST Kstop) empty_env te0)
    in Hrun; [| reflexivity | reflexivity | intros ? ? ? Hs; apply det_seq in Hs; exact Hs].
  apply running_step with (c1 := State f0 then_branch (Kseq REST Kstop) empty_env te0) in Hrun;
    [| reflexivity | reflexivity | intros ? ? ? Hs; apply det_if in Hs; exact Hs].
  apply running_step with
      (c1 := State f0 set_r (Kseq (Sgoto _out) (Kseq REST Kstop)) empty_env te0)
    in Hrun; [| reflexivity | reflexivity | intros ? ? ? Hs; apply det_seq in Hs; exact Hs].
  apply running_step with
      (c1 := State f0 Sskip (Kseq (Sgoto _out) (Kseq REST Kstop)) empty_env te1)
    in Hrun; [| reflexivity | reflexivity | intros ? ? ? Hs; apply det_set in Hs; exact Hs].
  apply running_step with (c1 := State f0 (Sgoto _out) (Kseq REST Kstop) empty_env te1) in Hrun;
    [| reflexivity | reflexivity | intros ? ? ? Hs; apply det_skip_seq in Hs; exact Hs].
  apply (running_stuck _ _ _ _ _ Hrun); [reflexivity | reflexivity |].
  intros m0 c' m' Hs. inv Hs. discriminate.
Qed.

(* An internal function has no external believe. Stated generically, as tc_glob is. *)
Lemma believe_external_internal : forall (gx : genv) v fsig cc A P Q f n,
  Genv.find_funct gx v = Some (Internal f) ->
  app_pred (believe_external NE gx v fsig cc A P Q) n -> False.
Proof.
  intros gx v fsig cc A P Q f n H X. unfold believe_external in X. rewrite H in X. exact X.
Qed.

(* What VST's [believe] gives for forward_exit: the triple of its body, here at level 8. Its
   precondition is the spec's at x = -1, which holds of the empty heap. *)
Lemma body_triple : forall G b,
  PTree.get _forward_exit (glob_specs (nofunc_tycontext Spec.Vprog G))
    = Some (snd Spec.forward_exit_spec) ->
  Genv.find_symbol (globalenv prog) _forward_exit = Some b ->
  Genv.find_funct_ptr (globalenv prog) b = Some (Internal f_forward_exit) ->
  Genv.find_funct (globalenv prog) (Vptr b Ptrofs.zero) = Some (Internal f_forward_exit) ->
  (forall n, app_pred (@believe Spec.CompSpecs NE (nofunc_tycontext Spec.Vprog G)
                         (globalenv prog) (nofunc_tycontext Spec.Vprog G)) n) ->
  exists (P' : argsEnviron -> mpred) Q,
    (forall gv w, app_pred emp w -> app_pred (P' (gv, Vint (Int.repr (-1)) :: nil)) w) /\
    semax' NE (D G)
      (fun rho => (bind_args (fn_params f_forward_exit) P' rho
                   * stackframe_of' (@cenv_cs Spec.CompSpecs) f_forward_exit rho)
                  && funassert (D G) rho)
      (fn_body f_forward_exit)
      (frame_ret_assert (function_body_ret_assert tint Q)
         (stackframe_of' (@cenv_cs Spec.CompSpecs) f_forward_exit)) 8.
Proof.
  intros G b Hspec Hfs Hfp Hff Hb.
  pose proof (Hb 9 (Vptr b Ptrofs.zero)) as Hb9.
  unfold Spec.forward_exit_spec, SeparationLogic.NDmk_funspec in Hspec. simpl snd in Hspec.
  match type of Hspec with _ = Some (mk_funspec ?sig ?cc ?A ?P ?Q _ _) =>
    specialize (Hb9 sig cc A P Q 9 9 (necR_refl _) (ext_refl _)) end.
  spec Hb9.
  { eexists _forward_exit, _, _. split; [exact Hspec|]. eauto. }
  destruct Hb9 as [Hx | (b' & f' & (Hv & Hfp' & _) & Hx)].
  { exfalso. exact (believe_external_internal _ _ _ _ _ _ _ _ _ Hff Hx). }
  injection Hv as <-. rewrite Hfp in Hfp'. injection Hfp' as <-.
  specialize (Hx (nofunc_tycontext Spec.Vprog G) Spec.CompSpecs 9 9 (necR_refl _) (ext_refl _)
                (fun f => tycontext_sub_refl _) 9 9 (necR_refl _) (ext_refl _) (cenv_sub_refl)
                nil (-1)%Z 8 ltac:(apply t_step; reflexivity)).
  eexists _, _. split; [|exact Hx].
  intros gv w Hw. pose proof (Pre.pre_holds gv) as Hpre. hnf in Hpre. apply Hpre. exact Hw.
Qed.

(* That precondition holds in any world, in the frame of f0 that the run uses. *)
Lemma pre_at : forall Delta (P' : argsEnviron -> mpred) (jm : juicy_mem),
  (forall gv w, app_pred emp w -> app_pred (P' (gv, Vint (Int.repr (-1)) :: nil)) w) ->
  app_pred (funassert Delta rho0) (m_phi jm) ->
  app_pred (TT * ((bind_args (fn_params f_forward_exit) P' rho0
                   * stackframe_of' (@cenv_cs Spec.CompSpecs) f_forward_exit rho0)
                  && funassert Delta rho0)) (m_phi jm).
Proof.
  intros Delta P' jm Hpre Hfa.
  destruct (id_exists (m_phi jm)) as (e & He & Hu).
  exists (m_phi jm), e. split; [apply join_comm; exact Hu|]. split; [exact I|].
  split.
  - exists e, e. split; [apply identity_unit'; exact He|].
    split.
    + split.
      * split; exact I.
      * exists (Vint (Int.repr (-1)) :: nil).
        split; [split; [reflexivity | repeat constructor; discriminate]|].
        apply Hpre. exists e; split; [exact He | apply ext_refl].
    + exists e; split; [exact He | apply ext_refl].
  - eapply corable_funassert; [exact Hfa | right; left; exists (m_phi jm); exact Hu].
Qed.

Theorem veric_false : forall G,
  PTree.get _forward_exit (glob_specs (nofunc_tycontext Spec.Vprog G))
    = Some (snd Spec.forward_exit_spec) ->
  @semax_prog NE Spec.CompSpecs prog tt Spec.Vprog G -> False.
Proof.
  intros G Hspec Hprog.
  destruct (Genv.init_mem_exists prog) as [m Hm].
  { intros id v Hin. exfalso. simpl in Hin.
    repeat (destruct Hin as [Hin | Hin]; [inv Hin|]). exact Hin. }
  destruct (world G m 7 Hprog Hm) as (jm & jz & w & Hl & Hfa & Jz & Hsub & Hw & Hgh).
  destruct Hprog as (Hnr & _ & _ & (Hmf & _ & Hb) & Hmv & _).
  apply compute_list_norepet_e in Hnr.
  assert (Hge := guard_environ_f0 G Hnr Hmv Hmf).
  specialize (Hb (Genv.globalenv prog) (fun i => sub_option_refl _) (fun b => sub_option_refl _)).
  change {| genv_genv := Genv.globalenv prog; genv_cenv := @cenv_cs Spec.CompSpecs |}
    with (globalenv prog) in Hb.
  destruct (Genv.find_symbol (globalenv prog) _forward_exit) as [b|] eqn:Hfs; [|discriminate Hfs].
  assert (Hfp : Genv.find_funct_ptr (globalenv prog) b = Some (Internal f_forward_exit)).
  { clear - Hfs. vm_compute in Hfs. injection Hfs as <-. vm_compute. reflexivity. }
  assert (Hff : Genv.find_funct (globalenv prog) (Vptr b Ptrofs.zero)
                = Some (Internal f_forward_exit)).
  { clear - Hfs. vm_compute in Hfs. injection Hfs as <-. vm_compute. reflexivity. }
  destruct (body_triple G b Hspec Hfs Hfp Hff Hb) as (P' & Q & Hpre & Htri).
  assert (Hfa' := funassert_rho _ (D G) _ rho0 _
              eq_refl (eq_trans (ge_of_empty_environ _) (eq_sym (ge_of_construct_rho _ _ _))) Hfa).
  assert (HP := pre_at (D G) P' jm Hpre Hfa').
  assert (Hcs : cenv_sub (@cenv_cs Spec.CompSpecs) (genv_cenv (globalenv prog)))
    by apply cenv_sub_refl.
  assert (Hbel : @believe Spec.CompSpecs NE (D G) (globalenv prog) (D G) 8).
  { apply (believe_monoL (CS:=Spec.CompSpecs) (Espec:=NE) (CS':=Spec.CompSpecs) (globalenv prog)
             (nofunc_tycontext Spec.Vprog G) (D G) (D G));
      [intros; apply tycontext_sub_refl | apply cspecs_sub_refl |].
    exact (Hb 8). }
  pose proof (semax'_runs NE (globalenv prog) (D G) _ (fn_body f_forward_exit) _ f0 empty_env te0
                tt 7 jm jz w Htri Hcs Hbel) as Hrun.
  spec Hrun. { apply rguard_return. }
  specialize (Hrun Hl Hge HP Hfa' Jz Hsub Hw Hgh).
  exact (run_stuck _ Hrun).
Qed.
