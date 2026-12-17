(** The rescaling loop (huffman.c:142-146), [scale_semax]: for [i] in [1..alphaSize],
    [weight[i] = (1 + (weight[i] >> 8) / 2) << 8], the copy's [scale_val] (bridge.v) of each leaf
    weight. Every leaf weight is [c * 256] with [1 <= c < 2 ^ 23] ([leaf_ok]), so the shift by 8
    of [1 + c / 2] fits in an [int] ([scale_shift_fits]). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

(** [j << 8] at huffman.c:145: [j = 1 + c / 2] with [1 <= c < 2 ^ 23], so [j * 2 ^ 8] is at most
    [2 ^ 30] (C11 6.5.7p4: the shift is defined). *)
Lemma scale_shift_fits c : 1 <= c < 2 ^ 23 -> 0 <= (1 + c / 2) * 2 ^ 8 <= Int.max_signed.
Proof.
  intros Hc. assert (0 <= c / 2 < 2 ^ 22) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rep_lia.
Qed.

(** One pass of the rescaling, in [Int32]: what huffman.c:143-145 store for a leaf [c * 256]. *)
Lemma scale_step_repr c :
  1 <= c < 2 ^ 23 ->
  Int.shl (Int.add (Int.repr 1) (Int.divs (Int.shr (Int.repr (c * 256)) (Int.repr 8)) (Int.repr 2)))
    (Int.repr 8) = Int.repr (scale_val (c * 256)).
Proof.
  intros Hc. pose proof (scale_shift_fits c Hc).
  assert (0 <= c / 2 < 2 ^ 22) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  rewrite shr_repr by rep_lia. rewrite shiftr8, Z.div_mul by lia.
  rewrite divs2_repr by rep_lia. rewrite add_repr.
  rewrite shl_repr by rep_lia. rewrite scale_val_eq, shiftl8. reflexivity.
Qed.

(** A load whose value [E] gives: its side condition (the value is an [int]) and the value. *)
Ltac load E := forward; try (rewrite E; solve [entailer!]); try rewrite E.

Section Scale.
Context {Espec : OracleKind}.

Lemma scale_semax DS (F : list Z) (mx : Z) (w : list Z) (n : nat)
    (wc pc hc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  1 <= Zlength F <= 258 -> Zlength wc = 516 -> agree 1 (Zlength F) wc w ->
  (forall j, 1 <= j <= Zlength F -> leaf_ok n (mcl_get w j)) ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _i (Vint (Int.repr 1));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    scale_loop
    (normal_ret_assert
      (EX wc' : list val,
       PROP (Zlength wc' = 516;
             forall j, 1 <= j <= Zlength F ->
               @Znth val Vundef j wc' = Vint (Int.repr (scale_val (mcl_get w j))))
       LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc' v_weight;
            data_at Tsh (tarray tint 260) hc v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros HA Hwcl Hag Hleaf.
  unfold scale_loop, mcl_Delta. abbreviate_semax.
  forward_loop
    (EX i : Z, EX wc' : list val,
      PROP (1 <= i <= Zlength F + 1; Zlength wc' = 516;
            forall j, 1 <= j < i ->
              @Znth val Vundef j wc' = Vint (Int.repr (scale_val (mcl_get w j)));
            forall j, i <= j <= Zlength F -> @Znth val Vundef j wc' = Vint (Int.repr (mcl_get w j)))
      LOCAL (temp _i (Vint (Int.repr i));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc' v_weight;
           data_at Tsh (tarray tint 260) hc v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    continue:
    (EX i : Z, EX wc' : list val,
      PROP (1 <= i <= Zlength F; Zlength wc' = 516;
            forall j, 1 <= j <= i ->
              @Znth val Vundef j wc' = Vint (Int.repr (scale_val (mcl_get w j)));
            forall j, i < j <= Zlength F -> @Znth val Vundef j wc' = Vint (Int.repr (mcl_get w j)))
      LOCAL (temp _i (Vint (Int.repr i));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc' v_weight;
           data_at Tsh (tarray tint 260) hc v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
      (EX wc' : list val,
       PROP (Zlength wc' = 516;
             forall j, 1 <= j <= Zlength F ->
               @Znth val Vundef j wc' = Vint (Int.repr (scale_val (mcl_get w j))))
       LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc' v_weight;
            data_at Tsh (tarray tint 260) hc v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists 1 wc. entailer!; try split; intros j Hj; first [lia | apply Hag; lia].
  - (* a pass *)
    Intros i wc'.
    match goal with H : forall j, 1 <= j < i -> _ |- _ => rename H into Hdone end.
    match goal with H : forall j, i <= j <= _ -> _ |- _ => rename H into Hrest end.
    forward_if.
    + (* i <= alphaSize *)
      destruct (Hleaf i ltac:(lia)) as (c & Ec & Hc1 & Hc2).
      assert (E := Hrest i ltac:(lia)). rewrite Ec in E.
      load E.
      assert (Hc0 : 0 <= c / 2 < 2 ^ 22) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
      forward. (* j = t'6 >> 8 *)
      rewrite shr_repr by rep_lia. rewrite shiftr8, Z.div_mul by lia.
      forward. (* j = 1 + j / 2 *)
      { entailer!. rewrite divs2_repr by rep_lia. rewrite Int.signed_repr by rep_lia.
        split; [rep_lia|]. intros [_ C]. apply (f_equal Int.signed) in C.
        rewrite Int.signed_repr in C by rep_lia. rewrite Int.signed_mone in C. lia. }
      rewrite divs2_repr by rep_lia. rewrite add_repr.
      forward. (* weight[i] = j << 8 *)
      rewrite shl_repr by rep_lia.
      replace (Z.shiftl (1 + c / 2) 8) with (scale_val (mcl_get w i))
        by (rewrite Ec, scale_val_eq, shiftl8; reflexivity).
      Exists i (upd_Znth i wc' (Vint (Int.repr (scale_val (mcl_get w i))))).
      entailer!. split.
      * intros j Hj. destruct (Z.eq_dec j i) as [->|Hne].
        -- rewrite upd_Znth_same by lia. reflexivity.
        -- rewrite upd_Znth_diff by lia. apply Hdone. lia.
      * intros j Hj. rewrite upd_Znth_diff by lia. apply Hrest. lia.
    + (* i > alphaSize: the loop ends *)
      forward. Exists wc'. entailer!. intros j Hj. apply Hdone. lia.
  - (* i++ *)
    Intros i wc'. forward. Exists (i + 1) wc'. entailer!.
    split; intros j Hj; [apply H1; lia | apply H2; lia].
  - (* after the loop: its exit is the postcondition *)
    apply ENTAIL_refl.
Qed.

End Scale.
