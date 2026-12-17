(** The loop of the [UPHEAP(nHeap)] of the merge loop (huffman.c:109, the macro at 33-42), which
    moves the new node [nn] up from position [nHeap]:
    - [up3_semax]: when every weight is below [2 ^ 31], it is the copy's [mcl_up_loop] with
      [nHeap] passes;
    - [up3_doomed_semax]: when the new node's merged weight is [2 ^ 31] or more, the C's [Int32]
      [weight[nn]] is negative while every other node's is not, so [weight[tmp] <
      weight[heap[zz >> 1]]] holds at every position, down to the sentinel [heap[0] = 0] and then
      at [zz = 0] for ever: the loop never ends (it stays in bounds), and its postcondition is
      [False]. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

Lemma shr1_repr zz : 0 <= zz <= 258 -> Int.shr (Int.repr zz) (Int.repr 1) = Int.repr (zz / 2).
Proof.
  intros H. rewrite shr_repr by rep_lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

(** An [Int32] holding an [unsigned] at or above [2 ^ 31] is negative: the C's merged weight
    when it does not fit (huffman.c:105). *)
Lemma signed_repr_neg x :
  Int.max_signed < x <= Int.max_unsigned -> Int.signed (Int.repr x) = x - Int.modulus.
Proof.
  intros Hx. unfold Int.signed. rewrite Int.unsigned_repr by rep_lia.
  destruct (zlt x Int.half_modulus); [|reflexivity].
  exfalso. unfold Int.max_signed in Hx. lia.
Qed.

(** A load whose value [E] gives: its side condition (the value is an [int]) and the value. *)
Ltac load E := forward; try (rewrite E; solve [entailer!]); try rewrite E.

Section Up.
Context {Espec : OracleKind}.

Lemma up3_semax DS (F w : list Z) (mx nn nh : Z) (h : list Z)
    (hc wc pc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  up_pre F w nn nh h hc wc ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _tmp__3 (Vint (Int.repr nn)); temp _zz__3 (Vint (Int.repr nh));
            temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    up3_loop
    (normal_ret_assert
      (EX hc' : list val,
       PROP (up_post F nn nh (mcl_up_loop w nn (Z.to_nat nh) h nh) hc')
       LOCAL (temp _tmp__3 (Vint (Int.repr nn));
              temp _zz__3 (Vint (Int.repr (snd (mcl_up_loop w nn (Z.to_nat nh) h nh))));
              temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros [HA258 Hnh Hnn Hheap Hhlen Hhc Hhcl Hw Hwc Hwcl].
  assert (HA : Z.of_nat (length F) = Zlength F) by (symmetry; apply Zlength_correct).
  unfold up3_loop, mcl_Delta. abbreviate_semax.
  remember (mcl_up_loop w nn (Z.to_nat nh) h nh) as R eqn:HR0.
  forward_loop
    (EX zz : Z, EX h' : list Z, EX m : nat, EX hc' : list val,
      PROP (mcl_up_loop w nn m h' zz = R; 1 <= zz <= nh; zz <= Z.of_nat m;
            heap_ok h' nh nn; length h' = (length F + 2)%nat; agree 0 (Zlength F) hc' h';
            Zlength hc' = 260)
      LOCAL (temp _tmp__3 (Vint (Int.repr nn)); temp _zz__3 (Vint (Int.repr zz));
             temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
      (EX hc' : list val,
       PROP (up_post F nn nh R hc')
       LOCAL (temp _tmp__3 (Vint (Int.repr nn)); temp _zz__3 (Vint (Int.repr (snd R)));
              temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc' v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists nh h (Z.to_nat nh) hc. entailer!.
  - (* a pass *)
    Intros zz h' m hc'.
    match goal with H : mcl_up_loop _ _ m h' zz = _ |- _ => rename H into HR end.
    match goal with H : heap_ok h' _ _ |- _ => rename H into Hok end.
    match goal with H : agree 0 _ hc' h' |- _ => rename H into Hag end.
    assert (Hz2 := shr1_repr zz ltac:(lia)).
    assert (Hzz2 : 0 <= zz / 2 <= nh) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
    assert (Hhz := heap_ok_get h' nh nn (zz / 2) Hok ltac:(lia) Hzz2).
    assert (E1 := agree_get _ _ _ _ nn Hwc ltac:(lia)).
    assert (E2 := agree_get _ _ _ _ (zz / 2) Hag ltac:(lia)).
    assert (E3 := agree_get _ _ _ _ (mcl_get h' (zz / 2)) Hwc ltac:(lia)).
    assert (B1 := weights_ok_get _ _ nn Hw ltac:(lia)).
    assert (B3 := weights_ok_get _ _ (mcl_get h' (zz / 2)) Hw Hhz).
    load E1.
    forward. (* t'10 = heap[zz >> 1] *)
    { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
    { rewrite Hz2, Int.signed_repr by rep_lia. rewrite E2. entailer!. }
    rewrite Hz2, Int.signed_repr by rep_lia. rewrite E2.
    load E3.
    forward_if.
    + (* lighter than its parent: up one level *)
      assert (Hzz : 2 <= zz).
      { destruct (Z.eq_dec zz 1) as [->|]; [|lia].
        change (1 / 2) with 0 in *. rewrite (proj1 Hok) in *. rewrite (proj1 Hw) in *. lia. }
      assert (Hzz2' : 1 <= zz / 2) by (apply Z.div_le_lower_bound; lia).
      assert (Hzz2'' : zz / 2 <= zz - 1) by (apply Z.div_le_upper_bound; lia).
      forward. (* t'8 = heap[zz >> 1] *)
      { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
      { rewrite Hz2, Int.signed_repr by rep_lia. rewrite E2. entailer!. }
      rewrite Hz2, Int.signed_repr by rep_lia. rewrite E2.
      forward. (* heap[zz] = t'8 *)
      forward. (* zz = zz >> 1 *)
      destruct m as [|m']; [lia|].
      assert (1 <= mcl_get h' (zz / 2) <= nn) by (apply (proj2 Hok); lia).
      assert (F1 : mcl_up_loop w nn m' (mcl_set h' zz (mcl_get h' (zz / 2))) (zz / 2) = R)
        by (rewrite <- up_loop_go by lia; assumption).
      assert (F2 : heap_ok (mcl_set h' zz (mcl_get h' (zz / 2))) nh nn)
        by (apply heap_ok_set; auto; lia).
      assert (F3 : length (mcl_set h' zz (mcl_get h' (zz / 2))) = (length F + 2)%nat)
        by (rewrite mcl_set_length; assumption).
      assert (F4 : agree 0 (Zlength F) (upd_Znth zz hc' (Vint (Int.repr (mcl_get h' (zz / 2)))))
                     (mcl_set h' zz (mcl_get h' (zz / 2))))
        by (apply (agree_upd 0 (Zlength F)); auto; lia).
      Exists (zz / 2) (mcl_set h' zz (mcl_get h' (zz / 2))) m'
        (upd_Znth zz hc' (Vint (Int.repr (mcl_get h' (zz / 2))))).
      rewrite Hz2. entailer!.
    + (* not lighter: the loop ends *)
      forward.
      assert (HRe : R = (h', zz)).
      { rewrite <- HR. destruct m as [|m']; [lia|]. apply up_loop_stop. lia. }
      Exists hc'. rewrite HRe. entailer!. constructor; simpl; auto; lia.
Qed.

Lemma up3_doomed_semax DS (F : list Z) (mx nn nh : Z)
    (hc wc pc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  up_doomed F nn nh hc wc ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _tmp__3 (Vint (Int.repr nn)); temp _zz__3 (Vint (Int.repr nh));
            temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    up3_loop
    (normal_ret_assert (PROP (False) LOCAL () SEP ())).
Proof.
  intros [HA258 Hnh Hnn Hheap Hhcl Hwc [x [Hx Ex]] Hwcl].
  unfold up3_loop, mcl_Delta. abbreviate_semax.
  forward_loop
    (EX zz : Z, EX hc' : list val,
      PROP (0 <= zz <= nh; Zlength hc' = 260;
            forall p, 0 <= p <= nh -> p = 0 \/ p < zz ->
              exists q, 0 <= q < nn /\ @Znth val Vundef p hc' = Vint (Int.repr q))
      LOCAL (temp _tmp__3 (Vint (Int.repr nn)); temp _zz__3 (Vint (Int.repr zz));
             temp _nHeap (Vint (Int.repr nh)); temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break: (PROP (False) LOCAL () SEP ()).
  - (* entry *)
    Exists nh hc. entailer!. intros p Hp Hp'. apply Hheap. lia.
  - (* a pass *)
    Intros zz hc'.
    match goal with H : forall p : Z, 0 <= p <= nh -> _ |- _ => rename H into Hh end.
    assert (Hz2 := shr1_repr zz ltac:(lia)).
    assert (Hzz2 : 0 <= zz / 2 <= nh) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
    destruct (Hh (zz / 2) Hzz2) as (q & Hq & Eq).
    { destruct (Z.eq_dec zz 0) as [->|]; [left; reflexivity | right; apply Z.div_lt; lia]. }
    destruct (Hwc q Hq) as (y & Hy & Ey).
    load Ex.
    forward. (* t'10 = heap[zz >> 1] *)
    { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
    { rewrite Hz2, Int.signed_repr by rep_lia. rewrite Eq. entailer!. }
    rewrite Hz2, Int.signed_repr by rep_lia. rewrite Eq.
    load Ey.
    forward_if.
    + (* always: up one level *)
      forward. (* t'8 = heap[zz >> 1] *)
      { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
      { rewrite Hz2, Int.signed_repr by rep_lia. rewrite Eq. entailer!. }
      rewrite Hz2, Int.signed_repr by rep_lia. rewrite Eq.
      forward. (* heap[zz] = t'8 *)
      forward. (* zz = zz >> 1 *)
      Exists (zz / 2) (upd_Znth zz hc' (Vint (Int.repr q))).
      rewrite Hz2. entailer!.
      intros p Hp Hp'. destruct (Z.eq_dec p zz) as [->|Hne].
      * exists q. split; [lia|]. rewrite upd_Znth_same by lia. reflexivity.
      * rewrite upd_Znth_diff by lia. apply Hh; [lia|].
        destruct Hp' as [->|Hp']; [left; reflexivity|].
        right. assert (zz / 2 <= zz) by (apply Z.div_le_upper_bound; lia). lia.
    + (* never *)
      exfalso. rewrite signed_repr_neg in * by lia. change Int.modulus with 4294967296 in *. rep_lia.
Qed.

End Up.
