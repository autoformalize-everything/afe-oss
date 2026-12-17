(** The loops of the two [DOWNHEAP(1)] of the merge loop (huffman.c:101 and 102, the macro at
    44-59), each as the copy's [mcl_down_loop] (rocqspec/theories/MakeCodeLengths.v) from
    position 1 with [nHeap] passes: [down1_semax] and [down2_semax]. The two loops differ only in
    the names of their temporaries ([zz__1], [yy], [tmp__1], [t'2] and [zz__2], [yy__1], [tmp__2],
    [t'3]), and the second has [n2] live as well, so they share the proof script [down_body]. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

(** [yy = zz << 1] (huffman.c:49): [zz] is a heap position, at most 258, so the shift fits. *)
Lemma down_shift_fits zz : 1 <= zz <= 258 -> 0 <= zz * 2 <= Int.max_signed.
Proof. intros. rep_lia. Qed.

Lemma shl1_repr zz : 1 <= zz <= 258 -> Int.shl (Int.repr zz) (Int.repr 1) = Int.repr (zz * 2).
Proof.
  intros H. pose proof (down_shift_fits zz H).
  rewrite shl_fits by (rewrite ?Z.pow_1_r; lia). rewrite Z.pow_1_r. reflexivity.
Qed.

(** One pass that goes on (huffman.c:55-56) keeps the loop's facts, with one pass less. *)
Lemma down_go w nh nn tmp m h zz (R : list Z * Z) hc A a :
  mcl_down_loop w nh tmp m h zz = R -> 1 <= zz -> zz * 2 <= nh -> nh - zz < Z.of_nat m ->
  heap_ok h nh nn -> length h = (a + 2)%nat -> Z.of_nat a = A -> nh <= A -> A <= 258 ->
  agree 0 A hc h -> Zlength hc = 260 ->
  ~ (mcl_get w tmp < mcl_get w (mcl_get h (down_child w h nh zz))) ->
  exists m',
    mcl_down_loop w nh tmp m' (mcl_set h zz (mcl_get h (down_child w h nh zz)))
      (down_child w h nh zz) = R /\
    1 <= down_child w h nh zz <= Z.max 1 nh /\ nh - down_child w h nh zz < Z.of_nat m' /\
    heap_ok (mcl_set h zz (mcl_get h (down_child w h nh zz))) nh nn /\
    length (mcl_set h zz (mcl_get h (down_child w h nh zz))) = (a + 2)%nat /\
    agree 0 A (upd_Znth zz hc (Vint (Int.repr (mcl_get h (down_child w h nh zz)))))
      (mcl_set h zz (mcl_get h (down_child w h nh zz))).
Proof.
  intros HR Hzz Hyy Hm Hok Hl Ha HA HA' Hag Hhc Hgo.
  destruct m as [|m']; [lia|]. exists m'.
  assert (Hc : zz * 2 <= down_child w h nh zz <= zz * 2 + 1 /\ down_child w h nh zz <= nh).
  { unfold down_child. destruct (zz * 2 <? nh) eqn:E; simpl.
    - apply Z.ltb_lt in E. destruct (_ <? _); lia.
    - lia. }
  assert (1 <= mcl_get h (down_child w h nh zz) <= nn) by (apply (proj2 Hok); lia).
  split; [rewrite <- down_loop_go by (assumption || lia); exact HR|].
  split; [lia|]. split; [lia|]. split; [apply heap_ok_set; auto; lia|].
  split; [rewrite mcl_set_length; exact Hl|].
  apply (agree_upd 0 A); auto; lia.
Qed.

(** The [if (yy < nHeap && weight[heap[yy+1]] < weight[heap[yy]]) yy++] of huffman.c:51-53. *)
Lemma down_child_eq w h nh zz :
  (if ((zz * 2 <? nh) && (mcl_get w (mcl_get h (zz * 2 + 1)) <? mcl_get w (mcl_get h (zz * 2))))%bool
   then zz * 2 + 1 else zz * 2) = down_child w h nh zz.
Proof. reflexivity. Qed.

(** The loop's body, from its invariant to its invariant or its exit. *)
Ltac down_body :=
  let zz := fresh "zz" in let h' := fresh "h'" in let m := fresh "m" in let hc' := fresh "hc'" in
  let HR := fresh "HR" in
  Intros zz h' m hc';
  match goal with
  | H : mcl_down_loop _ _ _ m h' zz = _ |- _ => rename H into HR end;
  assert (Hzz : 1 <= zz <= 258) by lia;
  forward; (* yy = zz << 1 *)
  rewrite shl1_repr by exact Hzz;
  forward_if;
  [ (* yy > nHeap: the loop ends *)
    forward;
    match goal with |- context [EX _ : list val, _] => Exists hc' end;
    match type of HR with _ = ?R =>
      let HRe := fresh "HRe" in
      assert (HRe : R = (h', zz)) by (rewrite <- HR; apply down_loop_out; lia);
      rewrite HRe end;
    entailer!; constructor; simpl; auto; lia
  | (* yy <= nHeap *)
    idtac ].

Lemma b2z_zlt a b : Vint (Int.repr (Z.b2z (a <? b))) = bool2val (zlt a b).
Proof. unfold bool2val. destruct (zlt a b), (Z.ltb_spec a b); try lia; reflexivity. Qed.

(** A load whose value [E] gives: its side condition (the value is an [int]) and the value. *)
Ltac load E := forward; try (rewrite E; solve [entailer!]); try rewrite E.

Section Down.
Context {Espec : OracleKind}.

Lemma down1_semax DS (F w : list Z) (mx nn nh tmp n1 : Z) (h : list Z)
    (hc wc pc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  down_pre F w nn nh tmp h hc wc ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _tmp__1 (Vint (Int.repr tmp)); temp _zz__1 (Vint (Int.repr 1));
            temp _nHeap (Vint (Int.repr nh)); temp _n1 (Vint (Int.repr n1));
            temp _nNodes (Vint (Int.repr nn));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    down1_loop
    (normal_ret_assert
      (EX hc' : list val,
       PROP (down_post F nn nh (mcl_down_loop w nh tmp (Z.to_nat nh) h 1) hc')
       LOCAL (temp _tmp__1 (Vint (Int.repr tmp));
              temp _zz__1 (Vint (Int.repr (snd (mcl_down_loop w nh tmp (Z.to_nat nh) h 1))));
              temp _nHeap (Vint (Int.repr nh)); temp _n1 (Vint (Int.repr n1));
              temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros [HA258 Hnh Hnn Htmp Hheap Hhlen Hhc Hhcl Hw Hwlen Hwc Hwcl].
  assert (HA : Z.of_nat (length F) = Zlength F) by (symmetry; apply Zlength_correct).
  unfold down1_loop, mcl_Delta. abbreviate_semax.
  remember (mcl_down_loop w nh tmp (Z.to_nat nh) h 1) as R eqn:HR0.
  forward_loop
    (EX zz : Z, EX h' : list Z, EX m : nat, EX hc' : list val,
      PROP (mcl_down_loop w nh tmp m h' zz = R; 1 <= zz <= Z.max 1 nh; nh - zz < Z.of_nat m;
            heap_ok h' nh nn; length h' = (length F + 2)%nat; agree 0 (Zlength F) hc' h';
            Zlength hc' = 260)
      LOCAL (temp _tmp__1 (Vint (Int.repr tmp)); temp _zz__1 (Vint (Int.repr zz));
             temp _nHeap (Vint (Int.repr nh)); temp _n1 (Vint (Int.repr n1));
             temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
      (EX hc' : list val,
       PROP (down_post F nn nh R hc')
       LOCAL (temp _tmp__1 (Vint (Int.repr tmp)); temp _zz__1 (Vint (Int.repr (snd R)));
              temp _nHeap (Vint (Int.repr nh)); temp _n1 (Vint (Int.repr n1));
              temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists 1 h (Z.to_nat nh) hc. entailer!.
  - (* a pass *)
    down_body.
    match goal with H : heap_ok h' _ _ |- _ => rename H into Hok end.
    match goal with H : agree 0 _ hc' h' |- _ => rename H into Hag end.
    forward_if (temp _t'2 (Vint (Int.repr (Z.b2z ((zz * 2 <? nh) &&
      (mcl_get w (mcl_get h' (zz * 2 + 1)) <? mcl_get w (mcl_get h' (zz * 2))))%bool)))).
    + (* yy < nHeap *)
      assert (Hp1 := proj2 Hok (zz * 2 + 1) ltac:(lia)).
      assert (Hp2 := proj2 Hok (zz * 2) ltac:(lia)).
      assert (E1 := agree_get _ _ _ _ (zz * 2 + 1) Hag ltac:(lia)).
      assert (E2 := agree_get _ _ _ _ (zz * 2) Hag ltac:(lia)).
      assert (E3 := agree_get _ _ _ _ (mcl_get h' (zz * 2 + 1)) Hwc ltac:(lia)).
      assert (E4 := agree_get _ _ _ _ (mcl_get h' (zz * 2)) Hwc ltac:(lia)).
      assert (B3 := weights_ok_get _ _ (mcl_get h' (zz * 2 + 1)) Hw ltac:(lia)).
      assert (B4 := weights_ok_get _ _ (mcl_get h' (zz * 2)) Hw ltac:(lia)).
      load E1. load E3. load E2. load E4.
      forward.
      entailer!.
      replace (zz * 2 <? nh) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite andb_true_l. apply b2z_zlt.
    + (* yy = nHeap *)
      forward. entailer!.
      replace (zz * 2 <? nh) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + forward_if (temp _yy (Vint (Int.repr (down_child w h' nh zz)))).
      * forward. entailer!. rewrite <- down_child_eq.
        destruct (_ && _)%bool; [reflexivity | discriminate].
      * forward. entailer!. rewrite <- down_child_eq.
        destruct (_ && _)%bool; [discriminate | reflexivity].
      * assert (Hc : zz * 2 <= down_child w h' nh zz <= nh).
        { unfold down_child. destruct (zz * 2 <? nh) eqn:E; simpl;
            [apply Z.ltb_lt in E; destruct (_ <? _); lia | lia]. }
        assert (Hpc := proj2 Hok (down_child w h' nh zz) ltac:(lia)).
        assert (E5 := agree_get _ _ _ _ tmp Hwc ltac:(lia)).
        assert (E6 := agree_get _ _ _ _ (down_child w h' nh zz) Hag ltac:(lia)).
        assert (E7 := agree_get _ _ _ _ (mcl_get h' (down_child w h' nh zz)) Hwc ltac:(lia)).
        assert (B5 := weights_ok_get _ _ tmp Hw ltac:(lia)).
        assert (B7 := weights_ok_get _ _ (mcl_get h' (down_child w h' nh zz)) Hw ltac:(lia)).
        load E5. load E6. load E7.
        forward_if.
        -- (* tmp is lighter: the loop ends *)
           forward. Exists hc'.
           destruct m as [|m']; [lia|].
           assert (HRe : R = (h', zz)) by (rewrite <- HR; apply down_loop_stop; lia).
           rewrite HRe. entailer!. constructor; simpl; auto; lia.
        -- (* down one level *)
           load E6. forward. forward.
           destruct (down_go w nh nn tmp m h' zz R hc' (Zlength F) (length F)) as
             (m' & G1 & G2 & G3 & G4 & G5 & G6); auto; try lia.
           Exists (down_child w h' nh zz) (mcl_set h' zz (mcl_get h' (down_child w h' nh zz))) m'
             (upd_Znth zz hc' (Vint (Int.repr (mcl_get h' (down_child w h' nh zz))))).
           entailer!.
Qed.

(** The same for the second [DOWNHEAP(1)] (huffman.c:102), with [n2] live as well. *)
Lemma down2_semax DS (F w : list Z) (mx nn nh tmp n1 n2 : Z) (h : list Z)
    (hc wc pc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  down_pre F w nn nh tmp h hc wc ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _tmp__2 (Vint (Int.repr tmp)); temp _zz__2 (Vint (Int.repr 1));
            temp _nHeap (Vint (Int.repr nh)); temp _n2 (Vint (Int.repr n2)); temp _n1 (Vint (Int.repr n1));
            temp _nNodes (Vint (Int.repr nn));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    down2_loop
    (normal_ret_assert
      (EX hc' : list val,
       PROP (down_post F nn nh (mcl_down_loop w nh tmp (Z.to_nat nh) h 1) hc')
       LOCAL (temp _tmp__2 (Vint (Int.repr tmp));
              temp _zz__2 (Vint (Int.repr (snd (mcl_down_loop w nh tmp (Z.to_nat nh) h 1))));
              temp _nHeap (Vint (Int.repr nh)); temp _n2 (Vint (Int.repr n2)); temp _n1 (Vint (Int.repr n1));
              temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros [HA258 Hnh Hnn Htmp Hheap Hhlen Hhc Hhcl Hw Hwlen Hwc Hwcl].
  assert (HA : Z.of_nat (length F) = Zlength F) by (symmetry; apply Zlength_correct).
  unfold down2_loop, mcl_Delta. abbreviate_semax.
  remember (mcl_down_loop w nh tmp (Z.to_nat nh) h 1) as R eqn:HR0.
  forward_loop
    (EX zz : Z, EX h' : list Z, EX m : nat, EX hc' : list val,
      PROP (mcl_down_loop w nh tmp m h' zz = R; 1 <= zz <= Z.max 1 nh; nh - zz < Z.of_nat m;
            heap_ok h' nh nn; length h' = (length F + 2)%nat; agree 0 (Zlength F) hc' h';
            Zlength hc' = 260)
      LOCAL (temp _tmp__2 (Vint (Int.repr tmp)); temp _zz__2 (Vint (Int.repr zz));
             temp _nHeap (Vint (Int.repr nh)); temp _n2 (Vint (Int.repr n2)); temp _n1 (Vint (Int.repr n1));
             temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
      (EX hc' : list val,
       PROP (down_post F nn nh R hc')
       LOCAL (temp _tmp__2 (Vint (Int.repr tmp)); temp _zz__2 (Vint (Int.repr (snd R)));
              temp _nHeap (Vint (Int.repr nh)); temp _n2 (Vint (Int.repr n2)); temp _n1 (Vint (Int.repr n1));
              temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists 1 h (Z.to_nat nh) hc. entailer!.
  - (* a pass *)
    down_body.
    match goal with H : heap_ok h' _ _ |- _ => rename H into Hok end.
    match goal with H : agree 0 _ hc' h' |- _ => rename H into Hag end.
    forward_if (temp _t'3 (Vint (Int.repr (Z.b2z ((zz * 2 <? nh) &&
      (mcl_get w (mcl_get h' (zz * 2 + 1)) <? mcl_get w (mcl_get h' (zz * 2))))%bool)))).
    + (* yy < nHeap *)
      assert (Hp1 := proj2 Hok (zz * 2 + 1) ltac:(lia)).
      assert (Hp2 := proj2 Hok (zz * 2) ltac:(lia)).
      assert (E1 := agree_get _ _ _ _ (zz * 2 + 1) Hag ltac:(lia)).
      assert (E2 := agree_get _ _ _ _ (zz * 2) Hag ltac:(lia)).
      assert (E3 := agree_get _ _ _ _ (mcl_get h' (zz * 2 + 1)) Hwc ltac:(lia)).
      assert (E4 := agree_get _ _ _ _ (mcl_get h' (zz * 2)) Hwc ltac:(lia)).
      assert (B3 := weights_ok_get _ _ (mcl_get h' (zz * 2 + 1)) Hw ltac:(lia)).
      assert (B4 := weights_ok_get _ _ (mcl_get h' (zz * 2)) Hw ltac:(lia)).
      load E1. load E3. load E2. load E4.
      forward.
      entailer!.
      replace (zz * 2 <? nh) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite andb_true_l. apply b2z_zlt.
    + (* yy = nHeap *)
      forward. entailer!.
      replace (zz * 2 <? nh) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    + forward_if (temp _yy__1 (Vint (Int.repr (down_child w h' nh zz)))).
      * forward. entailer!. rewrite <- down_child_eq.
        destruct (_ && _)%bool; [reflexivity | discriminate].
      * forward. entailer!. rewrite <- down_child_eq.
        destruct (_ && _)%bool; [discriminate | reflexivity].
      * assert (Hc : zz * 2 <= down_child w h' nh zz <= nh).
        { unfold down_child. destruct (zz * 2 <? nh) eqn:E; simpl;
            [apply Z.ltb_lt in E; destruct (_ <? _); lia | lia]. }
        assert (Hpc := proj2 Hok (down_child w h' nh zz) ltac:(lia)).
        assert (E5 := agree_get _ _ _ _ tmp Hwc ltac:(lia)).
        assert (E6 := agree_get _ _ _ _ (down_child w h' nh zz) Hag ltac:(lia)).
        assert (E7 := agree_get _ _ _ _ (mcl_get h' (down_child w h' nh zz)) Hwc ltac:(lia)).
        assert (B5 := weights_ok_get _ _ tmp Hw ltac:(lia)).
        assert (B7 := weights_ok_get _ _ (mcl_get h' (down_child w h' nh zz)) Hw ltac:(lia)).
        load E5. load E6. load E7.
        forward_if.
        -- (* tmp is lighter: the loop ends *)
           forward. Exists hc'.
           destruct m as [|m']; [lia|].
           assert (HRe : R = (h', zz)) by (rewrite <- HR; apply down_loop_stop; lia).
           rewrite HRe. entailer!. constructor; simpl; auto; lia.
        -- (* down one level *)
           load E6. forward. forward.
           destruct (down_go w nh nn tmp m h' zz R hc' (Zlength F) (length F)) as
             (m' & G1 & G2 & G3 & G4 & G5 & G6); auto; try lia.
           Exists (down_child w h' nh zz) (mcl_set h' zz (mcl_get h' (down_child w h' nh zz))) m'
             (upd_Znth zz hc' (Vint (Int.repr (mcl_get h' (down_child w h' nh zz))))).
           entailer!.
Qed.

End Down.
