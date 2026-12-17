(** Teardown of a compression stream (bzlib.c:468-484). The callback contract
    separates the allocator's state from the storage passed to bzfree.
    Ownership of individual stream fields also allows an embedded stream. *)
Require Import VST.floyd.proofauto.
Require Import VST.veric.rmaps.
Import compcert_rmaps.RML.R.
Require Import Bzip2VST.Clight.bzlib_env.
From Bzip2Spec Require Import CompressClose.

Definition stream_type := Tstruct __1173 noattr.
Definition estate_type := Tstruct __1293 noattr.

(** The Oracle allocator's representation and its permission to release an
    allocation. The caller can close either predicate over its opaque context. *)
Record free_model := {
  allocator_state : alloc -> mpred;
  free_token : type -> val -> mpred
}.

(** Each callback consumes one live allocation and advances the allocator
    representation by one [alloc_give]. The caller frames the other allocations. *)
Definition bzfree_spec (model : free_model) (opaque : val) : funspec :=
  (WITH a : alloc, t : type, p : val
   PRE [tptr tvoid, tptr tvoid]
     PROP (isptr p)
     PARAMS (opaque; p)
     SEP (allocator_state model a; free_token model t p; data_at_ Ews t p)
   POST [tvoid]
     PROP ()
     RETURN ()
     SEP (allocator_state model (alloc_give a)))%funspec.

Definition buffer_storage (model : free_model) (n : Z) (p : val) : mpred :=
  if eq_dec p nullval then emp
  else (free_token model (tarray tuint n) p *
        data_at_ Ews (tarray tuint n) p)%logic.

Definition free_buffer (p : val) (a : alloc) : alloc :=
  if eq_dec p nullval then a else alloc_give a.

(** The first field supplies pointer validity at the stream base for the
    comparisons. Its value is immaterial, including on an abandoned stream. *)
Definition stream_state (sh : share) (stream state : val) : mpred :=
  (field_at_ sh stream_type [StructField _next_in] stream *
   field_at sh stream_type [StructField _state] state stream)%logic.

(** Compute the generated struct's representation and four projections once.
    This keeps symbolic execution from repeatedly reducing the composite table. *)
Definition estate_contents := Eval vm_compute in (reptype estate_type).
Definition state_owner :=
  Eval vm_compute in (fun v : estate_contents => proj_reptype estate_type [StructField _strm] v).
Definition state_arr1 :=
  Eval vm_compute in (fun v : estate_contents => proj_reptype estate_type [StructField _arr1] v).
Definition state_arr2 :=
  Eval vm_compute in (fun v : estate_contents => proj_reptype estate_type [StructField _arr2] v).
Definition state_ftab :=
  Eval vm_compute in (fun v : estate_contents => proj_reptype estate_type [StructField _ftab] v).

(** The witnesses needed for the three parameter errors and for teardown. *)
Inductive end_call :=
| null_stream
| null_state (sh : share) (stream : val)
| wrong_stream (sh owner_sh : share) (stream state owner : val) (a : alloc)
| close_stream (sh : share) (stream state callback opaque : val)
    (contents : estate_contents) (n1 n2 nf : Z)
    (a : alloc).

Definition stream_arg (call : end_call) : val :=
  match call with
  | null_stream => nullval
  | null_state _ stream | wrong_stream _ _ stream _ _ _
  | close_stream _ stream _ _ _ _ _ _ _ _ => stream
  end.

Definition end_ready (call : end_call) : Prop :=
  match call with
  | null_stream => True
  | null_state sh _ => readable_share sh
  | wrong_stream sh owner_sh stream _ owner _ =>
      readable_share sh /\ readable_share owner_sh /\
      is_pointer_or_null owner /\ owner <> stream
  | close_stream sh stream _ _ opaque v n1 n2 nf _ =>
      writable_share sh /\ state_owner v = stream /\ is_pointer_or_null opaque /\
      is_pointer_or_null (state_arr1 v) /\ is_pointer_or_null (state_arr2 v) /\
      is_pointer_or_null (state_ftab v) /\ 0 < n1 /\ 0 < n2 /\ 0 < nf
  end.

Definition wrong_stream_storage (R : mpred) (sh owner_sh : share)
    (stream state owner : val) : mpred :=
  (stream_state sh stream state *
   field_at owner_sh estate_type [StructField _strm] owner state *
   (valid_pointer owner && R))%logic.

Definition end_storage (model : free_model) (call : end_call) : mpred :=
  match call with
  | null_stream => emp
  | null_state sh stream => stream_state sh stream nullval
  | wrong_stream sh owner_sh stream state owner a =>
      wrong_stream_storage (allocator_state model a) sh owner_sh stream state owner
  | close_stream sh stream state callback opaque v n1 n2 nf a =>
      (stream_state sh stream state *
       field_at sh stream_type [StructField _bzfree] callback stream *
       field_at sh stream_type [StructField _opaque] opaque stream *
       data_at Ews estate_type v state * free_token model estate_type state *
       buffer_storage model n1 (state_arr1 v) *
       buffer_storage model n2 (state_arr2 v) *
       buffer_storage model nf (state_ftab v) *
       func_ptr' (bzfree_spec model opaque) callback *
       allocator_state model a)%logic
  end.

Definition end_status (call : end_call) : val :=
  match call with
  | close_stream _ _ _ _ _ _ _ _ _ _ => Vint (Int.repr 0)
  | _ => Vint (Int.repr (-2))
  end.

(** With all three buffers present, the allocator result is [close a].
    Partial teardown consumes just the present buffers and the state. *)
Definition end_result (close : alloc -> alloc) (model : free_model)
    (call : end_call) : mpred :=
  match call with
  | close_stream sh stream _ callback opaque v _ _ _ a =>
      (stream_state sh stream nullval *
       field_at sh stream_type [StructField _bzfree] callback stream *
       field_at sh stream_type [StructField _opaque] opaque stream *
       func_ptr' (bzfree_spec model opaque) callback *
       allocator_state model
         (if (negb (eq_dec (state_arr1 v) nullval) &&
              negb (eq_dec (state_arr2 v) nullval) &&
              negb (eq_dec (state_ftab v) nullval))%bool
          then close a
          else alloc_give (free_buffer (state_ftab v)
                            (free_buffer (state_arr2 v) (free_buffer (state_arr1 v) a)))))
      %logic
  | _ => end_storage model call
  end.

(** VST's higher-order witness carries the allocator and release predicates.
    The obligations below show that they occur nonexpansively. *)
Definition end_with : TypeTree :=
  ProdType (ProdType (ConstType end_call) (ArrowType (ConstType alloc) Mpred))
    (ArrowType (ConstType type) (ArrowType (ConstType val) Mpred)).

Local Obligation Tactic := idtac.

Local Lemma approx_succ_idem n (P : mpred) :
  approx n (approx (S n) P) = approx n P.
Proof.
  apply predicates_hered.pred_ext; intros w H; unfold approx in *; simpl in *; intuition lia.
Qed.

Local Lemma approx_bzfree n R T opaque callback :
  approx n (func_ptr' (bzfree_spec {| allocator_state := R; free_token := T |} opaque)
                      callback) =
  approx n (func_ptr'
    (bzfree_spec {| allocator_state := fun a => approx n (R a);
                    free_token := fun t p => approx n (T t p) |} opaque) callback).
Proof.
  destruct n as [|n].
  { now rewrite !approx_0. }
  unfold bzfree_spec.
  rewrite approx_func_ptr' at 1.
  symmetry. rewrite approx_func_ptr' at 1. symmetry.
  lazymatch goal with
  | |- approx _ (func_ptr' (NDmk_funspec _ _ _ ?P ?Q) _) =
       approx _ (func_ptr' (NDmk_funspec _ _ _ ?P' ?Q') _) =>
      assert (HP : P = P'); [| assert (HQ : Q = Q'); [| now rewrite HP, HQ]]
  end;
    apply functional_extensionality; intros [[a t] p];
    apply functional_extensionality; intro rho;
    unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx;
    cbn [andp prop LiftNatDed LiftNatDed' fold_right fold_right_sepcon allocator_state free_token argsassert2assert];
    rewrite ?approx_andp, ?approx_sepcon, !approx_succ_idem; reflexivity.
Qed.

Program Definition BZ2_bzCompressEnd_spec : ident * funspec :=
  DECLARE _BZ2_bzCompressEnd
    TYPE end_with WITH call : end_call, R : alloc -> mpred, T : type -> val -> mpred
    PRE [tptr stream_type]
      PROP (end_ready call)
      PARAMS (stream_arg call)
      SEP (end_storage {| allocator_state := R; free_token := T |} call)
    POST [tint]
      PROP ()
      RETURN (end_status call)
      SEP (end_result compress_close {| allocator_state := R; free_token := T |} call).

Local Ltac approx_end_args n ts R T :=
  lazymatch goal with
  | |- context [functors.MixVariantFunctor.fmap _ _ _ (?c, R, T)] =>
      change (functors.MixVariantFunctor.fmap (dependent_type_functor_rec ts end_with)
        (approx n) (approx n) (c, R, T))
      with (c, (fun a => approx n (R a)), (fun t p => approx n (T t p)))
  end.

Next Obligation.
  intros n ts [[call R] T] rho.
  destruct call; try reflexivity;
  approx_end_args n ts R T;
  cbn [end_ready stream_arg end_storage wrong_stream_storage allocator_state free_token];
  unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx;
  cbn [andp prop LiftNatDed LiftNatDed' argsassert2assert fold_right fold_right_sepcon];
  rewrite !approx_andp, !approx_sepcon, ?approx_idem.
  - unfold wrong_stream_storage.
    now rewrite !approx_sepcon, !approx_andp, approx_idem.
  - rewrite approx_bzfree at 1.
    unfold buffer_storage; cbn [free_token].
    repeat if_tac; rewrite ?approx_sepcon, ?approx_idem; reflexivity.
Qed.

Next Obligation.
  intros n ts [[call R] T] rho.
  destruct call; try reflexivity;
  approx_end_args n ts R T;
  cbn [end_result end_storage wrong_stream_storage end_status allocator_state];
  unfold PROPx, LOCALx, SEPx;
  cbn [andp prop LiftNatDed LiftNatDed' fold_right fold_right_sepcon];
  rewrite !approx_andp, !approx_sepcon, ?approx_idem.
  - unfold wrong_stream_storage.
    now rewrite !approx_sepcon, !approx_andp, approx_idem.
  - rewrite approx_bzfree at 1. reflexivity.
Qed.
