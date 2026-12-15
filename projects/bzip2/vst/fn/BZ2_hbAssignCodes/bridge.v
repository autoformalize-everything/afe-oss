(** The spec's std++ list operations ([!!], [<[_ := _]>]) in the terms VST's proof works with
    ([Znth], [upd_Znth], [Zlength] from VST's zlist library). Kept in its own file so that the
    std++ notations are never imported next to VST's separation-logic notations. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import prelude.
From VST.zlist Require Import sublist list_solver.
From Bzip2VST.Fn.BZ2_hbAssignCodes Require Import assign_codes.
Local Open Scope Z_scope.

Lemma lookup_Znth (L : list Z) j :
  0 <= j < Zlength L -> L !! Z.to_nat j = Some (Znth j L).
Proof.
  move => Hj. rewrite Zlength_correct in Hj.
  destruct (lookup_lt_is_Some_2 L (Z.to_nat j)) as [x Hx]; [lia|].
  rewrite Hx. f_equal. rewrite /Znth. destruct (Z_lt_dec j 0); [lia|].
  symmetry. by apply nth_lookup_Some.
Qed.

Lemma insert_upd_Znth (l : list Z) j v :
  0 <= j < Zlength l -> <[Z.to_nat j := v]> l = upd_Znth j l v.
Proof.
  move => Hj. rewrite Zlength_correct in Hj.
  rewrite insert_take_drop; [lia|].
  rewrite upd_Znth_unfold; [rewrite Zlength_correct; lia|].
  rewrite sublist_firstn sublist_skip; [lia|].
  by replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
Qed.

(** One pass of the inner loop, as the C does it at index [j]. *)
Lemma ac_step_Z L n st j :
  0 <= j < Zlength L -> j < Zlength st.1 ->
  ac_step L n st (Z.to_nat j) =
    if Z.eqb (Znth j L) n then (upd_Znth j st.1 st.2, st.2 + 1) else st.
Proof.
  move => ??. rewrite /ac_step lookup_Znth //.
  destruct (Z.eqb_spec (Znth j L) n).
  - rewrite bool_decide_true // insert_upd_Znth //; lia.
  - by rewrite bool_decide_false.
Qed.

Lemma ac_inner_Z L n j st :
  0 <= j -> ac_inner L n (Z.to_nat (j + 1)) st = ac_step L n (ac_inner L n (Z.to_nat j) st) (Z.to_nat j).
Proof. move => ?. by rewrite Z2Nat.inj_add // ac_inner_succ. Qed.

Lemma Zlength_ac_inner_before L n j a mn n' c :
  Zlength (ac_inner L n j (ac_before L a mn n' (c, 0))).1 = Zlength c.
Proof. by rewrite !Zlength_correct ac_inner_length ac_before_length. Qed.

Lemma Zlength_ac_before L a mn n c :
  Zlength (ac_before L a mn n (c, 0)).1 = Zlength c.
Proof. by rewrite !Zlength_correct ac_before_length. Qed.
