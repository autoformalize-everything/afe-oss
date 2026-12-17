(** Expose the four EState pointer slots used by teardown and retain the
    remaining storage for the final free (bzlib.c:474-479). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
Require Import Bzip2VST.Fn.BZ2_bzCompressEnd.Spec.
Local Open Scope logic.

Definition estate_members := Eval vm_compute in (@co_members (@get_co CompSpecs __1293)).

Definition estate_slot (it : member)
    (v : reptype (nested_field_type estate_type [StructField (name_member it)]))
    (p : val) : mpred :=
  withspacer Ews
    (nested_field_offset estate_type [] +
       (field_offset cenv_cs (name_member it) estate_members +
        sizeof (field_type (name_member it) estate_members)))
    (nested_field_offset estate_type [] +
       field_offset_next cenv_cs (name_member it) estate_members
         (sizeof (nested_field_type estate_type [])))
    (field_at Ews estate_type [StructField (name_member it)] v) p.

Definition estate_parts (v : estate_contents) (p : val) : mpred :=
  (field_at Ews estate_type [StructField _strm] (state_owner v) p *
   (field_at Ews estate_type [StructField _arr1] (state_arr1 v) p *
    (field_at Ews estate_type [StructField _arr2] (state_arr2 v) p *
     field_at Ews estate_type [StructField _ftab] (state_ftab v) p))).

Definition estate_rest (v : estate_contents) (p : val) : mpred :=
  let '(_, (mode, (phase, (avail, (_, (_, (_, tail))))))) := v in
  (estate_slot (Member_plain _mode tint) mode p *
   (estate_slot (Member_plain _state tint) phase p *
    (estate_slot (Member_plain _avail_in_expect tuint) avail p *
     aggregate_pred.struct_pred (skipn 7 estate_members) estate_slot tail p))).

Lemma estate_partition (v : estate_contents) p :
  data_at Ews estate_type v p = estate_parts v p * estate_rest v p.
Proof.
  unfold data_at at 1.
  rewrite (@field_at_Tstruct CompSpecs Ews estate_type nil __1293 noattr v v p eq_refl (JMeq_refl _)).
  change (co_members (get_co __1293)) with estate_members.
  change (@nested_sfieldlist_at CompSpecs Ews estate_type [] estate_members v p)
    with (aggregate_pred.struct_pred estate_members estate_slot v p).
  destruct v as [owner [mode [phase [avail [a1 [a2 [ft tail]]]]]]].
  unfold estate_parts, estate_rest.
  cbn [state_owner state_arr1 state_arr2 state_ftab].
  let lhs := constr:(estate_slot (Member_plain _strm (tptr stream_type)) owner p *
    (estate_slot (Member_plain _mode tint) mode p *
    (estate_slot (Member_plain _state tint) phase p *
    (estate_slot (Member_plain _avail_in_expect tuint) avail p *
    (estate_slot (Member_plain _arr1 (tptr tuint)) a1 p *
    (estate_slot (Member_plain _arr2 (tptr tuint)) a2 p *
    (estate_slot (Member_plain _ftab (tptr tuint)) ft p *
     aggregate_pred.struct_pred (skipn 7 estate_members) estate_slot tail p))))))%logic) in
  lazymatch goal with |- _ = ?rhs => change (lhs = rhs) end.
  change (estate_slot (Member_plain _strm (tptr stream_type)) owner p)
    with (field_at Ews estate_type [StructField _strm] owner p).
  change (estate_slot (Member_plain _arr1 (tptr tuint)) a1 p)
    with (field_at Ews estate_type [StructField _arr1] a1 p).
  change (estate_slot (Member_plain _arr2 (tptr tuint)) a2 p)
    with (field_at Ews estate_type [StructField _arr2] a2 p).
  change (estate_slot (Member_plain _ftab (tptr tuint)) ft p)
    with (field_at Ews estate_type [StructField _ftab] ft p).
  apply pred_ext; cancel.
Qed.

Lemma estate_ownership (v : estate_contents) p :
  data_at Ews estate_type v p |--
    estate_parts v p * (estate_parts v p -* data_at_ Ews estate_type p).
Proof.
  rewrite estate_partition at 1.
  apply sepcon_derives; [apply derives_refl |].
  apply wand_sepcon_adjoint.
  rewrite sepcon_comm, <- estate_partition.
  apply data_at_data_at_.
Qed.
