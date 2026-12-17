(** VST proof of the generated teardown (bzlib.c:468-484). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
Require Import Bzip2VST.Fn.BZ2_bzCompressEnd.Spec Bzip2VST.Fn.BZ2_bzCompressEnd.Estate.
From Bzip2Spec Require Import CompressClose.

#[local] Hint Extern 1
  (field_at_ _ stream_type [StructField _next_in] ?p |-- valid_pointer ?p) =>
  (apply field_at_valid_ptr0; [auto | change (8 > 0); lia | reflexivity]) : valid_pointer.

#[local] Hint Extern 1
  (field_at _ estate_type [StructField _strm] _ ?p |-- valid_pointer ?p) =>
  (apply field_at_valid_ptr0; [auto | change (8 > 0); lia | reflexivity]) : valid_pointer.

Local Ltac forward_pointer_if :=
  forward_if; try solve [apply denote_tc_test_eq_split; auto 12 with valid_pointer].

Local Lemma buffer_storage_valid model n p :
  0 < n -> buffer_storage model n p |-- valid_pointer p.
Proof.
  intro Hn. unfold buffer_storage.
  if_tac.
  - subst p. apply valid_pointer_null.
  - apply sepcon_valid_pointer2, data_at__valid_ptr.
    + auto with field_compatible.
    + change (4 * Z.max 0 n > 0).
      rewrite Z.max_r by lia. lia.
Qed.

#[local] Hint Resolve buffer_storage_valid : valid_pointer.

Local Lemma nonnull_isptr p :
  is_pointer_or_null p -> p <> nullval -> isptr p.
Proof.
  destruct p; simpl; try tauto.
  intros -> H. elim H. reflexivity.
Qed.

Local Lemma free_buffer_null p a : p = nullval -> free_buffer p a = a.
Proof.
  intro H. unfold free_buffer. if_tac; congruence.
Qed.

Local Lemma free_buffer_live p a : p <> nullval -> free_buffer p a = alloc_give a.
Proof.
  intro H. unfold free_buffer. if_tac; congruence.
Qed.

(** Join each conditional free with the allocator state indexed by
    [free_buffer], preserving the resources for later calls. *)
Local Ltac free_workspace model n p a stream state :=
  let model := eval hnf in model in
  forward;
  let before := constr:(buffer_storage model n p) in
  let after := constr:(allocator_state model (free_buffer p a)) in
  let current := constr:(allocator_state model a) in
  let post :=
    lazymatch goal with
    | |- semax _ (PROPx _ (LOCALx _ (SEPx ?resources))) _ _ =>
        let shape_of_resources := eval pattern before, current in resources in
        lazymatch shape_of_resources with
        | ?shape before current =>
            let resources' := eval cbv beta in (shape emp after) in
            constr:(PROP () LOCAL (temp _strm stream; temp _s state) (SEPx resources'))
        end
    end in
  forward_if post;
  try solve [apply denote_tc_test_eq_split; auto 12 with valid_pointer];
  [ let Hnonnull := fresh "Hnonnull" in
    assert (Hnonnull : p <> nullval) by assumption;
    replace before with
      (free_token model (tarray tuint n) p * data_at_ Ews (tarray tuint n) p)%logic
      by (unfold buffer_storage; now rewrite if_false);
    repeat flatten_sepcon_in_SEP;
    forward; forward; forward;
    assert (isptr p) by (apply nonnull_isptr; assumption);
    forward_call (a, tarray tuint n, p);
    rewrite (free_buffer_live p a Hnonnull);
    first [solve [entailer!] | fail 1 "free branch postcondition"]
  | let Hnull := fresh "Hnull" in
    assert (Hnull : p = nullval) by assumption;
    replace before with emp by (unfold buffer_storage; now rewrite if_true);
    forward;
    rewrite (free_buffer_null p a Hnull);
    first [solve [entailer!] | fail 1 "null branch postcondition"]
  | idtac ].

Local Lemma close_allocator_result arr1 arr2 ftab a :
  alloc_give (free_buffer ftab (free_buffer arr2 (free_buffer arr1 a))) =
  if (negb (eq_dec arr1 nullval) && negb (eq_dec arr2 nullval) &&
      negb (eq_dec ftab nullval))%bool
  then compress_close a
  else alloc_give (free_buffer ftab (free_buffer arr2 (free_buffer arr1 a))).
Proof.
  unfold free_buffer.
  destruct (eq_dec arr1 nullval), (eq_dec arr2 nullval), (eq_dec ftab nullval);
    reflexivity.
Qed.

Definition Gprog : funspecs := nil.

Lemma body_BZ2_bzCompressEnd :
  semax_body Vprog Gprog f_BZ2_bzCompressEnd BZ2_bzCompressEnd_spec.
Proof.
  start_function1.
  match goal with
  | call : end_call |- _ => destruct call
  end;
  cbn [end_ready stream_arg end_storage end_result end_status];
  start_function2;
  start_function3;
  unfold wrong_stream_storage, stream_state in *;
  repeat flatten_sepcon_in_SEP.
  - forward_pointer_if.
    + forward.
    + contradiction.
  - forward_pointer_if.
    + forward.
    + forward.
      forward_pointer_if.
      * forward.
      * contradiction.
  - destruct H as (Hread & Howner & Hnull & Hneq).
    assert_PROP (isptr stream /\ isptr state) as Hptr by entailer!;
    destruct Hptr as [Hstream Hstate].
    forward_pointer_if.
    { subst stream; contradiction. }
    forward.
    forward_pointer_if.
    { subst state; contradiction. }
    forward.
    forward_pointer_if.
    + forward. entailer!.
    + contradiction.
  - destruct H as (Hwrite & Howner & Hopaque & Ha1 & Ha2 & Hft & Hn1 & Hn2 & Hnf).
    destruct contents as [owner [mode [phase [avail [arr1 [arr2 [ftab tail]]]]]]].
    change (owner = stream) in Howner. subst owner.
    change (is_pointer_or_null arr1) in Ha1.
    change (is_pointer_or_null arr2) in Ha2.
    change (is_pointer_or_null ftab) in Hft.
    cbn [state_arr1 state_arr2 state_ftab] in *.
    assert_PROP (isptr stream /\ isptr state) as Hptr by entailer!.
    destruct Hptr as [Hstream Hstate].
    forward_pointer_if.
    { subst stream; contradiction. }
    forward.
    forward_pointer_if.
    { subst state; contradiction. }
    pose (v := ((stream, (mode, (phase, (avail, (arr1, (arr2, (ftab, tail))))))) : estate_contents)).
    sep_apply (estate_ownership v state).
    unfold estate_parts at 1.
    cbn [v state_owner state_arr1 state_arr2 state_ftab].
    repeat flatten_sepcon_in_SEP.
    forward.
    forward_pointer_if.
    { contradiction. }
    pose (model := {| allocator_state := R; free_token := T |}).
    free_workspace model n1 arr1 a stream state.
    free_workspace model n2 arr2 (free_buffer arr1 a) stream state.
    free_workspace model nf ftab (free_buffer arr2 (free_buffer arr1 a)) stream state.
    forward.
    forward.
    forward.
    pose proof (modus_ponens_wand (estate_parts v state) (data_at_ Ews estate_type state))
      as release_estate.
    unfold estate_parts at 1 in release_estate.
    cbn [v state_owner state_arr1 state_arr2 state_ftab] in release_estate.
    sep_apply release_estate.
    forward_call (free_buffer ftab (free_buffer arr2 (free_buffer arr1 a)), estate_type, state).
    forward.
    forward.
    cbn [end_result state_arr1 state_arr2 state_ftab].
    rewrite <- close_allocator_result.
    entailer!.
Qed.
