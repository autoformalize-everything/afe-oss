(** The weights' initialisation (huffman.c:79-80), [init_semax]: for [i] in [0..alphaSize),
    [weight[i+1] = (freq[i] == 0 ? 1 : freq[i]) << 8]. This is the copy's [mcl_init]
    (rocqspec/theories/MakeCodeLengths.v) on [weight[1..alphaSize]], and each of these weights is
    a leaf weight of [leaf_ok mcl_rounds] (bridge.v): the outer loop's invariant (Verif.v) starts
    from them. The shift is defined in C because the frequency is below [2 ^ 23]
    ([init_shift_fits]). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

(** The loop of the weights' initialisation (huffman.c:79-80), after its [i = 0]: the only loop
    of the body whose test is [i < alphaSize]. *)
Definition init_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with
  | context [Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                             (Etempvar _alphaSize tint) tint) Sskip Sbreak) ?body)
               ?inc] =>
    exact (Sloop (Ssequence (Sifthenelse (Ebinop Olt (Etempvar _i tint)
                                           (Etempvar _alphaSize tint) tint) Sskip Sbreak) body)
             inc) end).

(** [(freq[i] == 0 ? 1 : freq[i]) << 8] (huffman.c:80) shifts an [Int32] left; with the
    frequency in [0 .. 2^23) the result fits (C11 6.5.7p4: the shift is defined). *)
Lemma init_shift_fits f :
  0 <= f < 2 ^ 23 -> 0 <= (if f =? 0 then 1 else f) * 2 ^ 8 <= Int.max_signed.
Proof.
  intros H. change (2 ^ 23) with 8388608 in H. change (2 ^ 8) with 256.
  destruct (Z.eqb_spec f 0); rep_lia.
Qed.

Lemma init_val_eq F i :
  0 <= i < Zlength F -> Forall (fun f => 0 <= f < 2 ^ 23) F ->
  Int.shl (Int.repr (if Znth i F =? 0 then 1 else Znth i F)) (Int.repr 8) =
  Int.repr (init_val (mcl_get F i)).
Proof.
  intros Hi HF. rewrite mcl_get_Znth by lia. unfold init_val.
  assert (HFi : 0 <= Znth i F < 2 ^ 23) by (eapply Forall_Znth; [exact HF | lia]).
  pose proof (init_shift_fits _ HFi) as Hfit.
  destruct (Z.eqb_spec (Znth i F) 0); cbv iota in *;
    rewrite shl_fits by lia; rewrite Z.shiftl_mul_pow2 by lia; reflexivity.
Qed.

Lemma init_step F i wc :
  0 <= i < Zlength F -> Zlength F <= 258 -> Zlength wc = 516 ->
  agree 1 i wc (mcl_init F (Z.to_nat i) (w_start F)) ->
  agree 1 (i + 1)
    (upd_Znth (i + 1) wc
       (Vint (Int.repr (init_val (mcl_get F i)))))
    (mcl_init F (Z.to_nat (i + 1)) (w_start F)).
Proof.
  intros Hi Ha Hwc H. rewrite mcl_init_Z by lia.
  apply (agree_upd 1 i); auto; try lia.
  rewrite mcl_init_length, w_start_length. rewrite Zlength_correct in Hi. lia.
Qed.

Lemma init_leaves F i :
  0 <= i < Zlength F -> Forall (fun f => 0 <= f < 2 ^ 23) F ->
  (forall j, 1 <= j <= i -> leaf_ok mcl_rounds (mcl_get (mcl_init F (Z.to_nat i) (w_start F)) j)) ->
  forall j, 1 <= j <= i + 1 ->
    leaf_ok mcl_rounds (mcl_get (mcl_init F (Z.to_nat (i + 1)) (w_start F)) j).
Proof.
  intros Hi HF H j Hj. rewrite mcl_init_Z by lia.
  rewrite mcl_get_set by (rewrite ?mcl_init_length, ?w_start_length; rewrite Zlength_correct in Hi; lia).
  destruct (Z.eqb_spec (i + 1) j) as [<-|Hne].
  - apply leaf_ok_init. rewrite mcl_get_Znth by lia. eapply Forall_Znth; [exact HF | lia].
  - apply H. lia.
Qed.

Section Weights.
Context {Espec : OracleKind}.

Lemma init_semax DS (F : list Z) (mx : Z) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  readable_share shf -> 0 < Zlength F <= 258 -> Forall (fun f => 0 <= f < 2 ^ 23) F ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _i (Vint (Int.repr 0));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at_ Tsh (tarray tint 516) v_weight;
          data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    init_loop
    (normal_ret_assert
      (EX wc : list val,
       PROP (Zlength wc = 516; agree 1 (Zlength F) wc (mcl_init F (length F) (w_start F));
             forall j, 1 <= j <= Zlength F ->
               leaf_ok mcl_rounds (mcl_get (mcl_init F (length F) (w_start F)) j))
       LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros SHf HA HF.
  assert (HaA : Zlength F = Z.of_nat (length F)) by apply Zlength_correct.
  unfold init_loop, mcl_Delta. abbreviate_semax.
  forward_loop
    (EX i : Z, EX wc : list val,
      PROP (0 <= i <= Zlength F; Zlength wc = 516;
            agree 1 i wc (mcl_init F (Z.to_nat i) (w_start F));
            forall j, 1 <= j <= i -> leaf_ok mcl_rounds (mcl_get (mcl_init F (Z.to_nat i) (w_start F)) j))
      LOCAL (temp _i (Vint (Int.repr i));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    continue:
    (EX i : Z, EX wc : list val,
      PROP (0 <= i < Zlength F; Zlength wc = 516;
            agree 1 (i + 1) wc (mcl_init F (Z.to_nat (i + 1)) (w_start F));
            forall j, 1 <= j <= i + 1 ->
              leaf_ok mcl_rounds (mcl_get (mcl_init F (Z.to_nat (i + 1)) (w_start F)) j))
      LOCAL (temp _i (Vint (Int.repr i));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
    (EX wc : list val,
      PROP (Zlength wc = 516; agree 1 (Zlength F) wc (mcl_init F (length F) (w_start F));
            forall j, 1 <= j <= Zlength F ->
              leaf_ok mcl_rounds (mcl_get (mcl_init F (length F) (w_start F)) j))
      LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists 0 (Zrepeat Vundef 516). entailer!.
    all: try split; intros j Hj; lia.
  - (* a pass *)
    Intros i wc.
    forward_if.
    + (* i < alphaSize *)
      assert (HFi : 0 <= Znth i F < 2 ^ 23) by (eapply Forall_Znth; [exact HF | lia]).
      forward. (* t'40 = freq[i] *)
      { entailer!. rewrite Znth_ints by lia. exact I. }
      rewrite Znth_ints by lia.
      forward_if (PROP ()
        LOCAL (temp _t'1 (Vint (Int.repr (if Znth i F =? 0 then 1 else Znth i F)));
               temp _i (Vint (Int.repr i));
               lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
               lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
               temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
        SEP (data_at_ Tsh (tarray tint 516) v_parent; data_at Tsh (tarray tint 516) wc v_weight;
             data_at_ Tsh (tarray tint 260) v_heap; data_at_ shl (tarray tuchar (Zlength F)) lenp;
             data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
      * (* freq[i] == 0 *)
        forward. entailer!. destruct (Z.eqb_spec (Znth i F) 0) as [|Hne]; [reflexivity|].
        exfalso. apply Hne. apply repr_inj_signed; rep_lia.
      * (* freq[i] != 0 *)
        forward. { entailer!. rewrite Znth_ints by lia. exact I. }
        rewrite Znth_ints by lia.
        forward. entailer!. destruct (Z.eqb_spec (Znth i F) 0); [exfalso; lia | reflexivity].
      * forward. (* weight[i+1] = t'1 << 8 *)
        Exists i (upd_Znth (i + 1) wc (Vint (Int.repr (init_val (mcl_get F i))))).
        rewrite init_val_eq by (auto; lia).
        entailer!.
        split; [apply init_step; auto; lia | apply init_leaves; auto; lia].
    + (* i >= alphaSize: the loop ends *)
      forward.
      assert (i = Zlength F) by lia. subst i.
      Exists wc. rewrite HaA, Nat2Z.id in *. entailer!.
  - (* i++ *)
    Intros i wc. forward. Exists (i + 1) wc. entailer!.
  - (* after the loop: its exit is the postcondition *)
    apply ENTAIL_refl.
Qed.

End Weights.
