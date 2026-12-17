(** VST proof of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166) against its funspec (Spec.v),
    about the Clight that clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import AssignCodes.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.bridge.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.Spec.

Definition Gprog : funspecs := ltac:(with_library prog [BZ2_hbAssignCodes_spec]).

(** * The state of the loops

    [st_in L a mn nv j]: the Oracle's state [(code, vec)] when the C's outer loop is at
    [n = nv] and its inner loop at [i = j]: the passes for lengths [mn .. nv - 1] and the first
    [j] steps of the pass for [nv], over the first [a] lengths, from [(zeros a, 0)] as the
    Oracle starts. Its [vec] is the C's [vec]. *)
Definition st_in (L : list Z) (a mn nv j : Z) : list Z * Z :=
  ac_inner (sublist 0 a L) nv (Z.to_nat j)
    (ac_before (sublist 0 a L) (Z.to_nat a) mn nv (zeros a, 0)).

(** The entries of [code] the C has written by then: [k < a], with a length in [mn .. nv - 1],
    or [nv] if [k < j]. *)
Definition wr (L : list Z) (a mn nv j k : Z) : bool :=
  ((k <? a) && (mn <=? Znth k L) && ((Znth k L <? nv) || ((Znth k L =? nv) && (k <? j))))%bool.

(** [code] holds [cv'] then: the Oracle's code where the C has written, [cv] (the contents on
    entry) elsewhere. *)
Definition codes_at (L : list Z) (a mn nv j : Z) (cv cv' : list val) : Prop :=
  Zlength cv' = Zlength cv /\
  forall k, 0 <= k < Zlength cv ->
    Znth k cv' = if wr L a mn nv j k then Vint (Int.repr (Znth k (fst (st_in L a mn nv j))))
                 else Znth k cv.

Ltac decide_wr :=
  unfold wr; repeat match goal with
  | |- context [?x <? ?y] => destruct (Z.ltb_spec x y)
  | |- context [?x <=? ?y] => destruct (Z.leb_spec x y)
  | |- context [?x =? ?y] => destruct (Z.eqb_spec x y)
  end; simpl; try lia; try reflexivity.

Lemma Zlength_st_in L a mn nv j :
  0 <= a <= Zlength L -> Zlength (fst (st_in L a mn nv j)) = a.
Proof. intros. unfold st_in. rewrite Zlength_ac_inner_before. apply Zlength_zeros; lia. Qed.

Lemma st_in_mn L a mn : st_in L a mn mn 0 = (zeros a, 0).
Proof. unfold st_in. simpl. apply ac_before_mn. Qed.

(** One step of the inner loop, at [i = j]. *)
Lemma st_in_step L a mn nv j :
  0 <= j < a -> a <= Zlength L ->
  st_in L a mn nv (j + 1) =
    if Znth j L =? nv
    then (upd_Znth j (fst (st_in L a mn nv j)) (snd (st_in L a mn nv j)),
          snd (st_in L a mn nv j) + 1)
    else st_in L a mn nv j.
Proof.
  intros. unfold st_in at 1. rewrite ac_inner_Z; [|lia].
  rewrite ac_step_Z.
  - rewrite Znth_sublist by lia. rewrite Z.add_0_r. reflexivity.
  - rewrite Zlength_sublist; lia.
  - rewrite Zlength_ac_inner_before, Zlength_zeros; lia.
Qed.

(** The end of a pass: [vec <<= 1], and the next length. *)
Lemma st_in_next L a mn nv :
  mn <= nv ->
  st_in L a mn (nv + 1) 0 = (fst (st_in L a mn nv a), Z.shiftl (snd (st_in L a mn nv a)) 1).
Proof. intros. unfold st_in. simpl. rewrite ac_before_succ; [reflexivity | lia]. Qed.

(** After the pass for [mx]: the Oracle's codes. *)
Lemma st_in_final L a mn mx :
  0 <= a <= Zlength L -> fst (st_in L a mn (mx + 1) 0) = assign_codes (sublist 0 a L) mn mx.
Proof. intros. unfold st_in. simpl. rewrite assign_codes_before; auto. Qed.

(** [vec] never overflows: inside the inner loop it is at most [258 * (2^21 - 1)] (so [vec++]
    fits), and [vec <<= 1] doubles a value at most that, so its exact result fits an [int] too
    (C11 6.5.7p4). Clight defines [<<] on [int] as wrapping, so VST does not ask for the second
    fact; it is proved here ([vec_shift_fits]) so that the claim "no signed overflow" covers
    [vec <<= 1]. *)
Lemma st_in_vec L a mn nv j :
  0 <= mn -> mn <= nv -> nv <= 20 -> 0 <= j <= a -> a <= 258 ->
  0 <= snd (st_in L a mn nv j) <= 258 * (2 ^ 21 - 1).
Proof.
  intros. unfold st_in.
  apply (ac_vec_bound (sublist 0 a L) (Z.to_nat a) mn nv (Z.to_nat j) (zeros a)); lia.
Qed.

Lemma vec_shift_fits L a mn nv :
  0 <= mn -> mn <= nv -> nv <= 20 -> 0 <= a <= 258 ->
  0 <= snd (st_in L a mn nv a) * 2 <= Int.max_signed.
Proof. intros. pose proof (st_in_vec L a mn nv a). rep_lia. Qed.

(** * The written entries, step by step *)

Lemma codes_at_start L a mn cv : codes_at L a mn mn 0 cv cv.
Proof.
  unfold codes_at. split; [reflexivity|]. intros k Hk.
  replace (wr L a mn mn 0 k) with false by decide_wr. reflexivity.
Qed.

(** [code[j] = vec] when [length[j] == n]. *)
Lemma codes_at_hit L a mn nv j cv cw :
  0 <= j < a -> a <= Zlength L -> a <= Zlength cv -> mn <= nv -> Znth j L = nv ->
  codes_at L a mn nv j cv cw ->
  codes_at L a mn nv (j + 1) cv (upd_Znth j cw (Vint (Int.repr (snd (st_in L a mn nv j))))).
Proof.
  intros ? ? ? ? Hj [Hlen Hcw]. unfold codes_at. rewrite (st_in_step L a mn nv j) by lia.
  rewrite Hj, Z.eqb_refl. simpl fst.
  pose proof (Zlength_st_in L a mn nv j ltac:(lia)) as Hst.
  split; [rewrite Zlength_upd_Znth; auto|]. intros k Hk.
  destruct (Z.eq_dec k j) as [->|Hkj].
  - rewrite !Znth_upd_Znth_same by lia.
    replace (wr L a mn nv (j + 1) j) with true by decide_wr. reflexivity.
  - rewrite !Znth_upd_Znth_diff by auto. rewrite Hcw by auto.
    replace (wr L a mn nv (j + 1) k) with (wr L a mn nv j k) by decide_wr. reflexivity.
Qed.

(** Nothing written when [length[j] != n]. *)
Lemma codes_at_miss L a mn nv j cv cw :
  0 <= j < a -> a <= Zlength L -> Znth j L <> nv ->
  codes_at L a mn nv j cv cw -> codes_at L a mn nv (j + 1) cv cw.
Proof.
  intros ? ? Hj [Hlen Hcw]. unfold codes_at. rewrite (st_in_step L a mn nv j) by lia.
  rewrite (proj2 (Z.eqb_neq _ _) Hj).
  split; [auto|]. intros k Hk. rewrite Hcw by auto.
  destruct (Z.eq_dec k j) as [->|Hkj].
  - replace (wr L a mn nv (j + 1) j) with (wr L a mn nv j j) by decide_wr. reflexivity.
  - replace (wr L a mn nv (j + 1) k) with (wr L a mn nv j k) by decide_wr. reflexivity.
Qed.

(** The end of a pass. *)
Lemma codes_at_next L a mn nv cv cw :
  0 <= a -> mn <= nv -> codes_at L a mn nv a cv cw -> codes_at L a mn (nv + 1) 0 cv cw.
Proof.
  intros ? ? [Hlen Hcw]. unfold codes_at. rewrite st_in_next by lia. simpl fst.
  split; [auto|]. intros k Hk. rewrite Hcw by auto.
  replace (wr L a mn (nv + 1) 0 k) with (wr L a mn nv a k) by decide_wr. reflexivity.
Qed.

(** The loop ends at [n = mx + 1], or at once if [mn > mx]: the postcondition. *)
Lemma codes_at_final L a mn mx nv cv cw :
  0 <= a <= Zlength L -> mn <= nv <= Z.max mn (mx + 1) -> mx < nv ->
  codes_at L a mn nv 0 cv cw ->
  Zlength cw = Zlength cv /\
  forall i, 0 <= i < Zlength cv ->
    Znth i cw =
      if ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool
      then Vint (Int.repr (Znth i (assign_codes (sublist 0 a L) mn mx)))
      else Znth i cv.
Proof.
  intros ? ? ? [Hlen Hcw]. split; [auto|]. intros k Hk. rewrite Hcw by auto.
  destruct (Z_le_gt_dec mn (mx + 1)).
  - assert (nv = mx + 1) by lia. subst nv. rewrite st_in_final by lia.
    replace (wr L a mn (mx + 1) 0 k) with ((k <? a) && (mn <=? Znth k L) && (Znth k L <=? mx))%bool
      by decide_wr.
    reflexivity.
  - replace (wr L a mn nv 0 k) with false by decide_wr.
    replace ((k <? a) && (mn <=? Znth k L) && (Znth k L <=? mx))%bool with false by decide_wr.
    reflexivity.
Qed.

(** * The proof *)

(** The end of the function: its stack frame is empty (no addressed locals), so the
    postcondition with the frame, [fun rho => (EX x, F x rho) * emp], is [EX x, F x]. *)
Lemma drop_empty_frame {B : Type} (P : environ -> mpred) (F : B -> environ -> mpred) :
  P |-- @exp (environ -> mpred) _ B F ->
  P |-- (fun rho => @exp mpred _ B (fun x => F x rho) * emp).
Proof. intros H rho. rewrite sepcon_emp. apply H. Qed.

Lemma body_BZ2_hbAssignCodes : semax_body Vprog Gprog f_BZ2_hbAssignCodes BZ2_hbAssignCodes_spec.
Proof.
start_function.
forward. (* vec = 0 *)
forward_loop
  (EX nv : Z, EX cw : list val,
    PROP (mn <= nv <= Z.max mn (mx + 1); codes_at L a mn nv 0 cv cw)
    LOCAL (temp _vec (Vint (Int.repr (snd (st_in L a mn nv 0))));
           temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
           temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength cv)) cw cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  continue:
  (EX nv : Z, EX cw : list val,
    PROP (mn <= nv <= mx; codes_at L a mn (nv + 1) 0 cv cw)
    LOCAL (temp _vec (Vint (Int.repr (snd (st_in L a mn (nv + 1) 0))));
           temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
           temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength cv)) cw cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  break:
  (EX cw : list val,
    PROP (Zlength cw = Zlength cv;
          forall i, 0 <= i < Zlength cv ->
            Znth i cw =
              if ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool
              then Vint (Int.repr (Znth i (assign_codes (sublist 0 a L) mn mx)))
              else Znth i cv)
    LOCAL ()
    SEP (data_at sh (tarray tint (Zlength cv)) cw cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
- (* entry: n = minLen *)
  forward.
  Exists mn cv. rewrite st_in_mn. entailer!. split; [lia | apply codes_at_start].
- (* outer body *)
  Intros nv cw.
  forward_if.
  + (* n <= maxLen *)
    forward_for_simple_bound a
      (EX j : Z, EX cw' : list val,
        PROP (codes_at L a mn nv j cv cw')
        LOCAL (temp _vec (Vint (Int.repr (snd (st_in L a mn nv j))));
               temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
               temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
        SEP (data_at sh (tarray tint (Zlength cv)) cw' cp;
             data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
    * (* inner entry *)
      Exists cw. entailer!.
    * (* inner body *)
      pose proof (st_in_vec L a mn nv i ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hv.
      assert (HL : 0 <= Znth i L <= Byte.max_unsigned).
      { match goal with H : Forall _ L |- _ => rewrite Forall_forall in H; apply H end.
        apply Znth_In. lia. }
      pose proof (Zlength_st_in L a mn nv i ltac:(lia)) as Hlen.
      forward. (* t'1 = length[i] *)
      { entailer!. rewrite Znth_ints; [|lia]. simpl. rewrite Int.unsigned_repr; rep_lia. }
      rewrite Znth_ints; [|lia].
      forward_if
        (EX cw'' : list val,
         PROP (codes_at L a mn nv (i + 1) cv cw'')
         LOCAL (temp _i (Vint (Int.repr i));
                temp _vec (Vint (Int.repr (snd (st_in L a mn nv (i + 1)))));
                temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
                temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
         SEP (data_at sh (tarray tint (Zlength cv)) cw'' cp;
              data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
      -- (* length[i] == n *)
         match goal with H : Znth i L = nv |- _ => rename H into Heq end.
         forward. (* code[i] = vec *)
         forward. (* vec++ *)
         Exists (upd_Znth i cw' (Vint (Int.repr (snd (st_in L a mn nv i))))).
         rewrite (st_in_step L a mn nv i) at 1 by lia. rewrite Heq, Z.eqb_refl. simpl snd.
         entailer!.
         apply codes_at_hit; auto; lia.
      -- (* length[i] != n *)
         forward.
         Exists cw'.
         match goal with H : Znth i L <> nv |- _ => rename H into Hne end.
         rewrite (st_in_step L a mn nv i) at 1 by lia. rewrite (proj2 (Z.eqb_neq _ _) Hne).
         entailer!.
         apply codes_at_miss; auto; lia.
    * (* vec <<= 1 *)
      Intros cw'.
      pose proof (st_in_vec L a mn nv a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hv.
      forward. (* vec <<= 1 *)
      Exists nv cw'.
      rewrite (st_in_next L a mn nv) by lia. simpl snd.
      entailer!.
      split; [apply codes_at_next; auto; lia|].
      f_equal. unfold Int.shl.
      rewrite (Int.unsigned_repr 1) by rep_lia. rewrite Int.unsigned_repr by rep_lia.
      reflexivity.
  + (* n > maxLen: break *)
    forward.
    Exists cw.
    entailer!.
    apply (codes_at_final L a mn mx nv cv cw); auto; lia.
- (* n++ *)
  Intros nv cw.
  forward.
  Exists (nv + 1) cw. entailer!.
- (* after the loop *)
  Intros cw.
  unfold abbreviate in POSTCONDITION. subst POSTCONDITION.
  simpl RA_normal. unfold stackframe_of. simpl fn_vars. simpl fold_right.
  apply drop_empty_frame.
  Exists cw. entailer!.
Qed.
