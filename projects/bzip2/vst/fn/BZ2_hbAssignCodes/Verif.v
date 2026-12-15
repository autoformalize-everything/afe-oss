(** VST proof of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166) against its funspec (Spec.v),
    about the Clight that clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]). Round 0 of
    the trial (PR #103), moved into the per-function layout. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.assign_codes Bzip2VST.Fn.BZ2_hbAssignCodes.bridge.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.Spec.

Definition Gprog : funspecs := ltac:(with_library prog [hbAssignCodes_spec]).

(** The state after [j] inner passes for length [nv]. *)
Definition st_in (L : list Z) (a : Z) (mn nv j : Z) (c : list Z) : list Z * Z :=
  ac_inner L nv (Z.to_nat j) (ac_before L (Z.to_nat a) mn nv (c, 0)).

(** [vec] never overflows: inside the inner loop it is at most [258 * (2^21 - 1)] (so [vec++]
    fits), and [vec <<= 1] doubles a value at most that, so its exact result fits an [int] too
    (C11 6.5.7p4). Clight defines [<<] on [int] as wrapping, so VST does not ask for the second
    fact; it is proved here so that the claim "no signed overflow" covers [vec <<= 1]. *)
Lemma st_in_vec L a mn nv j c :
  0 <= mn -> mn <= nv -> nv <= 20 -> 0 <= j <= a -> a <= 258 ->
  0 <= snd (st_in L a mn nv j c) <= 258 * (2 ^ 21 - 1).
Proof.
  intros. unfold st_in.
  apply (ac_vec_bound L (Z.to_nat a) mn nv (Z.to_nat j) c); lia.
Qed.

Lemma vec_shift_fits L a mn nv c :
  0 <= mn -> mn <= nv -> nv <= 20 -> 0 <= a <= 258 ->
  0 <= snd (st_in L a mn nv a c) * 2 <= Int.max_signed.
Proof.
  intros. pose proof (st_in_vec L a mn nv a c). rep_lia.
Qed.

Lemma body_BZ2_hbAssignCodes : semax_body Vprog Gprog f_BZ2_hbAssignCodes hbAssignCodes_spec.
Proof.
start_function.
forward. (* vec = 0 *)
forward_loop
  (EX nv : Z,
    PROP (mn <= nv <= mx + 1)
    LOCAL (temp _vec (Vint (Int.repr (snd (ac_before L (Z.to_nat a) mn nv (c, 0)))));
           temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
           temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (ac_before L (Z.to_nat a) mn nv (c, 0)))) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  continue:
  (EX nv : Z,
    PROP (mn <= nv <= mx)
    LOCAL (temp _vec (Vint (Int.repr (snd (ac_before L (Z.to_nat a) mn (nv + 1) (c, 0)))));
           temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
           temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (ac_before L (Z.to_nat a) mn (nv + 1) (c, 0)))) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  break:
  (PROP ()
   LOCAL ()
   SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (ac_before L (Z.to_nat a) mn (mx + 1) (c, 0)))) cp;
        data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
- (* entry *)
  forward.
  Exists mn. rewrite ac_before_mn. entailer!.
- (* outer body *)
  Intros nv.
  forward_if.
  + (* n <= maxLen *)
    forward_for_simple_bound a
      (EX j : Z,
        PROP ()
        LOCAL (temp _vec (Vint (Int.repr (snd (st_in L a mn nv j c))));
               temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
               temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
        SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (st_in L a mn nv j c))) cp;
             data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
    * (* inner entry *)
      entailer!.
    * (* inner body *)
      pose proof (st_in_vec L a mn nv i c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hv.
      assert (HL : 0 <= Znth i L <= Byte.max_unsigned).
      { rewrite Forall_forall in H5. apply H5. apply Znth_In. lia. }
      assert (Hstep : st_in L a mn nv (i + 1) c =
                if Z.eqb (Znth i L) nv
                then (upd_Znth i (fst (st_in L a mn nv i c)) (snd (st_in L a mn nv i c)),
                      snd (st_in L a mn nv i c) + 1)
                else st_in L a mn nv i c).
      { unfold st_in. rewrite ac_inner_Z; [|lia]. apply ac_step_Z; [lia|].
        rewrite Zlength_ac_inner_before. lia. }
      pose proof (Zlength_ac_inner_before L nv (Z.to_nat i) (Z.to_nat a) mn nv c) as Hlen.
      fold (st_in L a mn nv i c) in Hlen.
      forward. (* t'1 = length[i] *)
      { entailer!. rewrite Znth_ints; [|lia]. simpl. rewrite Int.unsigned_repr; rep_lia. }
      rewrite Znth_ints; [|lia].
      forward_if
        (PROP ()
         LOCAL (temp _i (Vint (Int.repr i));
                temp _vec (Vint (Int.repr (snd (st_in L a mn nv (i + 1) c))));
                temp _n (Vint (Int.repr nv)); temp _code cp; temp _length lp;
                temp _maxLen (Vint (Int.repr mx)); temp _alphaSize (Vint (Int.repr a)))
         SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (st_in L a mn nv (i + 1) c))) cp;
              data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
      -- (* length[i] == n *)
         forward. (* code[i] = vec *)
         forward. (* vec++ *)
         rewrite Hstep, H9, Z.eqb_refl. simpl fst; simpl snd.
         entailer!.
         unfold ints. rewrite !upd_Znth_map. apply derives_refl.
      -- (* length[i] != n *)
         forward.
         rewrite Hstep. rewrite (proj2 (Z.eqb_neq _ _) H9).
         entailer!.
    * (* vec <<= 1 *)
      pose proof (st_in_vec L a mn nv a c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hv.
      forward. (* vec <<= 1 *)
      Exists nv.
      rewrite (ac_before_succ L (Z.to_nat a) mn nv (c, 0)); [|lia].
      change (ac_inner L nv (Z.to_nat a) (ac_before L (Z.to_nat a) mn nv (c, 0)))
        with (st_in L a mn nv a c).
      simpl fst; simpl snd.
      entailer!.
      f_equal. unfold Int.shl.
      rewrite (Int.unsigned_repr 1) by rep_lia. rewrite Int.unsigned_repr by rep_lia.
      reflexivity.
  + (* n > maxLen: break *)
    forward.
    assert (nv = mx + 1) by lia. subst nv.
    entailer!.
- (* n++ *)
  Intros nv.
  forward.
  Exists (nv + 1). entailer!.
- (* after the loop *)
  unfold abbreviate in POSTCONDITION. subst POSTCONDITION.
  simpl RA_normal. unfold stackframe_of. simpl fn_vars. simpl fold_right.
  apply andp_left2. intro rho. rewrite sepcon_emp. apply derives_refl.
Qed.
