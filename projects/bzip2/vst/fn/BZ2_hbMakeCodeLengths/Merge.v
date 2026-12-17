(** One pass of the merge loop (huffman.c:101-109), [merge_pass]: from the merge loop's invariant
    [merge_inv] (Defs.v) with [nHeap > 1], the body leads back to [merge_inv], at the copy's
    state after one more [mcl_merge_step]; or, when the merged weight is [2 ^ 31] or more, never
    ends (Up.v, [up3_doomed_semax]). Its two [DOWNHEAP] loops are Down.v's, its [UPHEAP] loop
    Up.v's. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Down.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Up.

(** * [ADDWEIGHTS] (huffman.c:29-31) in [Int32] *)

Lemma and_repr_nonneg x m :
  0 <= x <= Int.max_unsigned -> 0 <= m <= Int.max_unsigned ->
  Int.and (Int.repr x) (Int.repr m) = Int.repr (Z.land x m).
Proof. intros. unfold Int.and. rewrite !Int.unsigned_repr by lia. reflexivity. Qed.

Lemma or_repr_nonneg x y :
  0 <= x <= Int.max_unsigned -> 0 <= y <= Int.max_unsigned ->
  Int.or (Int.repr x) (Int.repr y) = Int.repr (Z.lor x y).
Proof. intros. unfold Int.or. rewrite !Int.unsigned_repr by lia. reflexivity. Qed.

(** [WEIGHTOF] (huffman.c:25): the mask [0xffffff00] is the [unsigned] constant, [-256] in
    Clight's [Int32]. *)
Lemma weightof_repr x :
  0 <= x <= Int.max_unsigned ->
  Int.and (Int.repr x) (Int.repr (-256)) = Int.repr (Z.land x 0xffffff00).
Proof.
  intros. unfold Int.and. rewrite (Int.unsigned_repr x) by rep_lia.
  change (Int.unsigned (Int.repr (-256))) with 0xffffff00. reflexivity.
Qed.

(** The C's [ADDWEIGHTS(w1, w2)] (huffman.c:29-31) of two weights below [2 ^ 31], given the
    [MYMAX] of their depths, is the copy's [mcl_addweights] in [Int32]. *)
Lemma addweights_repr w1 w2 :
  0 <= w1 < 2 ^ 31 -> 0 <= w2 < 2 ^ 31 ->
  Int.or (Int.add (Int.and (Int.repr w1) (Int.repr (-256))) (Int.and (Int.repr w2) (Int.repr (-256))))
         (Int.add (Int.repr 1) (Int.repr (Z.max (Z.land w1 255) (Z.land w2 255)))) =
  Int.repr (mcl_addweights w1 w2).
Proof.
  intros H1 H2. destruct (addweights_bounds w1 w2 H1 H2) as (B1 & B2 & B3).
  rewrite !weightof_repr by rep_lia. rewrite !add_repr.
  rewrite or_repr_nonneg by rep_lia. reflexivity.
Qed.

(** The C's [parent] after [parent[n1] = parent[n2] = nNodes] and [parent[nNodes] = -1]
    (huffman.c:104, 106), [nNodes] already [nn + 1], holds the copy's parents after its pass. *)
Lemma pagree_merge pc p nn n1 n2 :
  pagree 1 nn pc p -> parent_ok p nn -> 0 <= nn -> 1 <= n1 <= nn -> 1 <= n2 <= nn ->
  (Z.to_nat nn < length p)%nat -> nn + 1 < Zlength pc ->
  pagree 1 (nn + 1)
    (upd_Znth (nn + 1)
       (upd_Znth n1 (upd_Znth n2 pc (Vint (Int.repr (nn + 1)))) (Vint (Int.repr (nn + 1))))
       (Vint (Int.repr (-1))))
    (mcl_set (mcl_set p n1 (nn + 1)) n2 (nn + 1)).
Proof.
  intros Ha [Hp1 Hp2] Hnn Hn1 Hn2 Hl Hc j Hj.
  assert (Hcpar : cpar (nn + 1) = nn + 1) by (unfold cpar; destruct (Z.eqb_spec (nn + 1) 0); lia).
  rewrite !mcl_get_set by (rewrite ?mcl_set_length; lia).
  destruct (Z.eq_dec j (nn + 1)) as [->|Hne].
  - rewrite upd_Znth_same by (rewrite !Zlength_upd_Znth; lia).
    destruct (Z.eqb_spec n2 (nn + 1)); [lia|]. destruct (Z.eqb_spec n1 (nn + 1)); [lia|].
    rewrite Hp2 by lia. reflexivity.
  - rewrite upd_Znth_diff by (rewrite ?Zlength_upd_Znth; lia).
    destruct (Z.eq_dec j n1) as [->|Hne1].
    + rewrite upd_Znth_same by (rewrite ?Zlength_upd_Znth; lia).
      destruct (Z.eqb_spec n2 n1); rewrite ?Z.eqb_refl; rewrite Hcpar; reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Zlength_upd_Znth; lia).
      destruct (Z.eq_dec j n2) as [->|Hne2].
      * rewrite upd_Znth_same by lia. rewrite Z.eqb_refl, Hcpar. reflexivity.
      * rewrite upd_Znth_diff by lia.
        destruct (Z.eqb_spec n2 j); [lia|]. destruct (Z.eqb_spec n1 j); [lia|].
        apply Ha. lia.
Qed.

(** A load whose value [E] gives: its side condition (the value is an [int]) and the value. *)
Ltac load E := forward; try (rewrite E; solve [entailer!]); try rewrite E.

Section Merge.
Context {Espec : OracleKind}.

Lemma merge_pass DS (F : list Z) (mx : Z) (w : list Z) (stb st : mcl_state)
    (hc wc pc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  Zlength F <= 258 -> merge_ok F w stb st hc wc pc -> ms_nheap st > 1 ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _nHeap (Vint (Int.repr (ms_nheap st)));
            temp _nNodes (Vint (Int.repr (ms_nnodes st)));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    merge_body
    (normal_ret_assert (merge_inv F mx w stb shl shf lc lenp freqp v_heap v_weight v_parent)).
Proof.
  intros HA258 MO Hgt.
  destruct MO as [Mloop Mnh Msum Mheap Mw Mp Mleaves Mhl Mwl Mpl Mhc Mwc Mpc Mhcl Mwcl Mpcl].
  assert (HA : Z.of_nat (length F) = Zlength F) by (symmetry; apply Zlength_correct).
  assert (Mloop' : mcl_merge_loop (mcl_merge_step st) = mcl_merge_loop stb)
    by (rewrite <- mcl_merge_loop_step by exact Hgt; exact Mloop).
  remember (ms_nheap st) as nh eqn:Hnh. remember (ms_nnodes st) as nn eqn:Hnn.
  remember (ms_heap st) as h eqn:Hh. remember (ms_weight st) as wt eqn:Hwt.
  remember (ms_parent st) as p eqn:Hp.
  unfold merge_body, mcl_Delta. abbreviate_semax.
  (* n1 = heap[1] *)
  assert (Hn1 := proj2 Mheap 1 ltac:(lia)).
  assert (E1 := agree_get _ _ _ _ 1 Mhc ltac:(lia)).
  load E1.
  (* heap[1] = heap[nHeap]; nHeap-- *)
  assert (Hnhv := proj2 Mheap nh ltac:(lia)).
  assert (E2 := agree_get _ _ _ _ nh Mhc ltac:(lia)).
  load E2. forward. forward.
  forward. (* zz__1 = 1 *)
  set (tmp1 := mcl_get h nh) in *.
  set (h1 := mcl_set h 1 tmp1).
  assert (E3 : @Znth val Vundef 1 (upd_Znth 1 hc (Vint (Int.repr tmp1))) = Vint (Int.repr tmp1))
    by (apply upd_Znth_same; lia).
  load E3.
  assert (DP1 : down_pre F wt nn (nh - 1) tmp1 h1 (upd_Znth 1 hc (Vint (Int.repr tmp1))) wc).
  { constructor; try lia; try assumption.
    - apply (heap_ok_mono _ nh nn); [|lia|lia]. apply heap_ok_set; [exact Mheap|lia|lia|lia].
    - unfold h1. rewrite mcl_set_length. exact Mhl.
    - apply agree_upd with (lo := 0) (hi := Zlength F); [exact Mhc | lia ..].
    - rewrite Zlength_upd_Znth. exact Mhcl. }
  apply seq_assoc1. eapply semax_seq'.
  { eapply semax_pre; [| apply (down1_semax DS F wt mx nn (nh - 1) tmp1 (mcl_get h 1) h1 _ wc pc lc
                                  shl shf lenp freqp v_heap v_weight v_parent DP1)].
    rewrite sub_repr. entailer!. }
  remember (mcl_down_loop wt (nh - 1) tmp1 (Z.to_nat (nh - 1)) h1 1) as R1 eqn:HR1.
  Intros hc1'.
  match goal with H : down_post _ _ _ _ _ |- _ => destruct H as [Q1hc Q1heap Q1zz Q1hlen Q1hcl] end.
  forward. (* heap[zz__1] = tmp__1 *)
  assert (G1 : mcl_get h1 1 = tmp1) by (unfold h1; apply mcl_get_set_eq; lia).
  assert (Hpop1 : pop wt h nh = mcl_set (fst R1) (snd R1) tmp1).
  { unfold pop. change (mcl_set h 1 (mcl_get h nh)) with h1.
    rewrite mcl_downheap_eq, G1, <- HR1. reflexivity. }
  set (heap1 := pop wt h nh).
  assert (A1 : agree 0 (Zlength F) (upd_Znth (snd R1) hc1' (Vint (Int.repr tmp1))) heap1).
  { unfold heap1. rewrite Hpop1. apply agree_upd with (lo := 0) (hi := Zlength F); [exact Q1hc | lia ..]. }
  assert (H1ok : heap_ok heap1 (nh - 1) nn).
  { unfold heap1. rewrite Hpop1. apply heap_ok_set; [exact Q1heap | lia ..]. }
  assert (H1len : length heap1 = (length F + 2)%nat).
  { unfold heap1. rewrite Hpop1, mcl_set_length. exact Q1hlen. }
  assert (H1cl : Zlength (upd_Znth (snd R1) hc1' (Vint (Int.repr tmp1))) = 260).
  { rewrite Zlength_upd_Znth. exact Q1hcl. }
  remember (upd_Znth (snd R1) hc1' (Vint (Int.repr tmp1))) as hc1 eqn:Ehc1.
  (* n2 = heap[1] *)
  assert (Hn2 := proj2 H1ok 1 ltac:(lia)).
  assert (E4 := agree_get _ _ _ _ 1 A1 ltac:(lia)).
  load E4.
  (* heap[1] = heap[nHeap]; nHeap-- *)
  assert (Htmp2 := proj2 H1ok (nh - 1) ltac:(lia)).
  assert (E5 := agree_get _ _ _ _ (nh - 1) A1 ltac:(lia)).
  load E5. forward. forward.
  forward. (* zz__2 = 1 *)
  set (tmp2 := mcl_get heap1 (nh - 1)) in *.
  set (h2 := mcl_set heap1 1 tmp2).
  assert (E6 : @Znth val Vundef 1 (upd_Znth 1 hc1 (Vint (Int.repr tmp2))) = Vint (Int.repr tmp2))
    by (apply upd_Znth_same; lia).
  load E6.
  assert (DP2 : down_pre F wt nn (nh - 1 - 1) tmp2 h2 (upd_Znth 1 hc1 (Vint (Int.repr tmp2))) wc).
  { constructor; try lia; try assumption.
    - apply (heap_ok_mono _ (nh - 1) nn); [|lia|lia]. apply heap_ok_set; [exact H1ok|lia|lia|lia].
    - unfold h2. rewrite mcl_set_length. exact H1len.
    - apply agree_upd with (lo := 0) (hi := Zlength F); [exact A1 | lia ..].
    - rewrite Zlength_upd_Znth. exact H1cl. }
  apply seq_assoc1. eapply semax_seq'.
  { eapply semax_pre; [| apply (down2_semax DS F wt mx nn (nh - 1 - 1) tmp2 (mcl_get h 1) (mcl_get heap1 1) h2 _ wc pc lc
                                  shl shf lenp freqp v_heap v_weight v_parent DP2)].
    rewrite sub_repr. entailer!. }
  remember (mcl_down_loop wt (nh - 1 - 1) tmp2 (Z.to_nat (nh - 1 - 1)) h2 1) as R2 eqn:HR2.
  Intros hc2'.
  match goal with H : down_post _ _ _ _ _ |- _ => destruct H as [Q2hc Q2heap Q2zz Q2hlen Q2hcl] end.
  forward. (* heap[zz__2] = tmp__2 *)
  assert (G2 : mcl_get h2 1 = tmp2) by (unfold h2; apply mcl_get_set_eq; lia).
  assert (Hpop2 : pop wt heap1 (nh - 1) = mcl_set (fst R2) (snd R2) tmp2).
  { unfold pop. change (mcl_set heap1 1 (mcl_get heap1 (nh - 1))) with h2.
    rewrite mcl_downheap_eq, G2, <- HR2. reflexivity. }
  set (heap2 := pop wt heap1 (nh - 1)).
  assert (A2 : agree 0 (Zlength F) (upd_Znth (snd R2) hc2' (Vint (Int.repr tmp2))) heap2).
  { unfold heap2. rewrite Hpop2. apply agree_upd with (lo := 0) (hi := Zlength F); [exact Q2hc | lia ..]. }
  assert (H2ok : heap_ok heap2 (nh - 1 - 1) nn).
  { unfold heap2. rewrite Hpop2. apply heap_ok_set; [exact Q2heap | lia ..]. }
  assert (H2len : length heap2 = (length F + 2)%nat).
  { unfold heap2. rewrite Hpop2, mcl_set_length. exact Q2hlen. }
  assert (H2cl : Zlength (upd_Znth (snd R2) hc2' (Vint (Int.repr tmp2))) = 260).
  { rewrite Zlength_upd_Znth. exact Q2hcl. }
  remember (upd_Znth (snd R2) hc2' (Vint (Int.repr tmp2))) as hc2 eqn:Ehc2.
  (* nNodes++; parent[n1] = parent[n2] = nNodes *)
  forward. rewrite add_repr.
  forward. forward. forward.
  (* weight[nNodes] = ADDWEIGHTS(weight[n1], weight[n2]) *)
  assert (Hw1 := weights_ok_get _ _ (mcl_get h 1) Mw ltac:(lia)).
  assert (Hw2 := weights_ok_get _ _ (mcl_get heap1 1) Mw ltac:(lia)).
  assert (EW1 := agree_get _ _ _ _ (mcl_get h 1) Mwc ltac:(lia)).
  assert (EW2 := agree_get _ _ _ _ (mcl_get heap1 1) Mwc ltac:(lia)).
  set (w1 := mcl_get wt (mcl_get h 1)) in *.
  set (w2 := mcl_get wt (mcl_get heap1 1)) in *.
  load EW1. load EW2.
  pose proof (land_bounds w1 255 ltac:(lia) ltac:(lia)).
  pose proof (land_bounds w2 255 ltac:(lia) ltac:(lia)).
  forward_if (temp _t'5 (Vint (Int.repr (Z.max (Z.land w1 255) (Z.land w2 255))))).
  { load EW1. forward.
    match goal with H : Int.lt _ _ = true |- _ => rename H into Hlt end.
    rewrite !and_repr_nonneg in * by rep_lia. rewrite lt_repr_eq in Hlt by rep_lia.
    apply Z.ltb_lt in Hlt. rewrite Z.max_l by lia. entailer!. }
  { load EW2. forward.
    match goal with H : Int.lt _ _ = false |- _ => rename H into Hlt end.
    rewrite !and_repr_nonneg in * by rep_lia. rewrite lt_repr_eq in Hlt by rep_lia.
    apply Z.ltb_ge in Hlt. rewrite Z.max_r by lia. entailer!. }
  load EW1. load EW2.
  forward. (* weight[nNodes] = ADDWEIGHTS(...) *)
  rewrite addweights_repr by assumption.
  destruct (addweights_bounds w1 w2 Hw1 Hw2) as (_ & _ & HXb).
  set (X := mcl_addweights w1 w2) in *.
  forward. (* parent[nNodes] = -1 *)
  rewrite neg_repr. change (- (1)) with (-1).
  forward. (* nHeap++ *)
  rewrite add_repr.
  forward. (* heap[nHeap] = nNodes *)
  forward. (* zz__3 = nHeap *)
  assert (E7 : @Znth val Vundef (nh - 1 - 1 + 1) (upd_Znth (nh - 1 - 1 + 1) hc2 (Vint (Int.repr (nn + 1))))
               = Vint (Int.repr (nn + 1)))
    by (apply upd_Znth_same; lia).
  load E7.
  assert (Hpc' := pagree_merge pc p nn (mcl_get h 1) (mcl_get heap1 1) Mpc Mp ltac:(lia) ltac:(lia)
                    ltac:(lia) ltac:(lia) ltac:(lia)).
  set (n1 := mcl_get h 1) in *. set (n2 := mcl_get heap1 1) in *.
  set (p' := mcl_set (mcl_set p n1 (nn + 1)) n2 (nn + 1)) in *.
  remember (upd_Znth (nn + 1) (upd_Znth n1 (upd_Znth n2 pc (Vint (Int.repr (nn + 1))))
              (Vint (Int.repr (nn + 1)))) (Vint (Int.repr (-1)))) as pc' eqn:Epc'.
  assert (Hpcl' : Zlength pc' = 516) by (subst pc'; rewrite !Zlength_upd_Znth; lia).
  assert (Hwcl' : Zlength (upd_Znth (nn + 1) wc (Vint (Int.repr X))) = 516)
    by (rewrite Zlength_upd_Znth; lia).
  assert (Hhcl3 : Zlength (upd_Znth (nh - 1 - 1 + 1) hc2 (Vint (Int.repr (nn + 1)))) = 260)
    by (rewrite Zlength_upd_Znth; lia).
  destruct (Z_lt_le_dec X (2 ^ 31)) as [HX|HX].
  2:{ (* the merged weight is negative in Int32: UPHEAP never ends *)
    assert (UD : up_doomed F (nn + 1) (nh - 1 - 1 + 1) (upd_Znth (nh - 1 - 1 + 1) hc2 (Vint (Int.repr (nn + 1))))
                   (upd_Znth (nn + 1) wc (Vint (Int.repr X)))).
    { constructor; try lia; try assumption.
      - intros q Hq. rewrite upd_Znth_diff by lia. rewrite (agree_get _ _ _ _ q A2) by lia.
        exists (mcl_get heap2 q). split; [|reflexivity].
        pose proof (heap_ok_get heap2 (nh - 1 - 1) nn q H2ok ltac:(lia) ltac:(lia)). lia.
      - intros q Hq. rewrite upd_Znth_diff by lia. rewrite (agree_get _ _ _ _ q Mwc) by lia.
        exists (mcl_get wt q). split; [|reflexivity].
        pose proof (weights_ok_get wt nn q Mw ltac:(lia)). rep_lia.
      - exists X. split; [rep_lia|]. apply upd_Znth_same. lia. }
    eapply semax_seq'.
    { eapply semax_pre; [| apply (up3_doomed_semax DS F mx (nn + 1) (nh - 1 - 1 + 1) _ _ pc' lc
                                    shl shf lenp freqp v_heap v_weight v_parent UD)].
      entailer!. }
    Intros. contradiction. }
  (* the merged weight fits: UPHEAP(nHeap) *)
  set (w' := mcl_set wt (nn + 1) X) in *.
  set (h3 := mcl_set heap2 (nh - 1 - 1 + 1) (nn + 1)) in *.
  assert (Ww' : weights_ok w' (nn + 1)) by (apply weights_ok_push; [exact Mw | lia ..]).
  assert (Aw' : agree 0 (nn + 1) (upd_Znth (nn + 1) wc (Vint (Int.repr X))) w').
  { apply agree_upd with (lo := 0) (hi := nn); [exact Mwc | lia ..]. }
  assert (UP : up_pre F w' (nn + 1) (nh - 1 - 1 + 1) h3
                 (upd_Znth (nh - 1 - 1 + 1) hc2 (Vint (Int.repr (nn + 1))))
                 (upd_Znth (nn + 1) wc (Vint (Int.repr X)))).
  { constructor; try lia; try assumption.
    - apply heap_ok_push; [| lia ..].
      apply (heap_ok_mono _ (nh - 1 - 1) nn); [exact H2ok | lia | lia].
    - unfold h3. rewrite mcl_set_length. exact H2len.
    - apply agree_upd with (lo := 0) (hi := Zlength F); [exact A2 | lia ..]. }
  eapply semax_seq'.
  { eapply semax_pre; [| apply (up3_semax DS F w' mx (nn + 1) (nh - 1 - 1 + 1) h3 _ _ pc' lc
                                  shl shf lenp freqp v_heap v_weight v_parent UP)].
    entailer!. }
  remember (mcl_up_loop w' (nn + 1) (Z.to_nat (nh - 1 - 1 + 1)) h3 (nh - 1 - 1 + 1)) as R3 eqn:HR3.
  Intros hc3'.
  assert (U3 : up_post F (nn + 1) (nh - 1 - 1 + 1) R3 hc3') by assumption.
  destruct U3 as [Q3hc Q3heap Q3zz Q3hlen Q3hcl].
  unfold MORE_COMMANDS, abbreviate.
  forward. (* heap[zz__3] = tmp__3 *)
  (* the copy's state after the pass *)
  assert (G3 : mcl_get h3 (nh - 1 - 1 + 1) = nn + 1) by (unfold h3; apply mcl_get_set_eq; lia).
  assert (Hup : mcl_upheap h3 w' (nh - 1 - 1 + 1) = mcl_set (fst R3) (snd R3) (nn + 1)).
  { rewrite mcl_upheap_eq, G3, <- HR3. reflexivity. }
  assert (Hst' : mcl_merge_step st =
            {| ms_heap := mcl_upheap h3 w' (nh - 1 - 1 + 1); ms_weight := w'; ms_parent := p';
               ms_nheap := nh - 1 - 1 + 1; ms_nnodes := nn + 1 |}).
  { rewrite mcl_merge_step_eq. rewrite <- Hnh, <- Hnn, <- Hh, <- Hwt, <- Hp. reflexivity. }
  assert (MO' : merge_ok F w stb (mcl_merge_step st)
                  (upd_Znth (snd R3) hc3' (Vint (Int.repr (nn + 1))))
                  (upd_Znth (nn + 1) wc (Vint (Int.repr X))) pc').
  { rewrite Hst'. rewrite Hst' in Mloop'.
    constructor; cbn [ms_heap ms_weight ms_parent ms_nheap ms_nnodes]; try lia; try assumption.
    - rewrite Hup. apply heap_ok_set; [exact Q3heap | lia ..].
    - unfold p'. apply parent_ok_merge; [exact Mp | lia ..].
    - intros j Hj. unfold w'. rewrite mcl_get_set by lia.
      destruct (Z.eqb_spec (nn + 1) j); [lia|]. apply Mleaves. exact Hj.
    - rewrite Hup, mcl_set_length. exact Q3hlen.
    - unfold w'. rewrite mcl_set_length. exact Mwl.
    - unfold p'. rewrite !mcl_set_length. exact Mpl.
    - rewrite Hup. apply agree_upd with (lo := 0) (hi := Zlength F); [exact Q3hc | lia ..].
    - rewrite Zlength_upd_Znth. exact Q3hcl. }
  unfold merge_inv. Exists (mcl_merge_step st) (upd_Znth (snd R3) hc3' (Vint (Int.repr (nn + 1))))
    (upd_Znth (nn + 1) wc (Vint (Int.repr X))) pc'.
  rewrite Hst'. cbn [ms_heap ms_weight ms_parent ms_nheap ms_nnodes]. rewrite <- Hst'.
  subst pc'. entailer!.
Qed.

End Merge.
