(** The heap-building loop of a round (huffman.c:91-96), [build_semax]: for [i] in
    [1..alphaSize], [parent[i] = -1; nHeap++; heap[nHeap] = i; UPHEAP(nHeap)] (the macro at
    huffman.c:33-42). This is the copy's [mcl_build] from the round's start [st0] on
    [heap[0..alphaSize]], each pass's [UPHEAP] loop the copy's [mcl_up_loop] ([build_heap_eq],
    bridge.v), and [parent[1..alphaSize]] are -1 afterwards. The weights of the nodes [0..alphaSize]
    are in [0 .. 2^31) ([weights_ok]), so the C's [Int32] comparisons are the copy's. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

(** The heap-building loop (huffman.c:91-96), after its [i = 1]: the only loop of the body whose
    body starts with [parent[i] = ...] (huffman.c:92). *)
Definition build_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with
  | context [Sloop (Ssequence ?c (Ssequence (Sassign (Ederef (Ebinop Oadd (Evar _parent ?t)
                                     (Etempvar _i tint) ?tp) tint) ?v) ?r)) ?inc] =>
    exact (Sloop (Ssequence c (Ssequence (Sassign (Ederef (Ebinop Oadd (Evar _parent t)
                                (Etempvar _i tint) tp) tint) v) r)) inc) end).

Section Build.
Context {Espec : OracleKind}.

Lemma build_semax DS (F : list Z) (mx : Z) (st0 : mcl_state) (wc hc pc lc : list val)
    (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  Zlength F <= 258 -> ms_nheap st0 = 0 ->
  length (ms_heap st0) = (length F + 2)%nat -> mcl_get (ms_heap st0) 0 = 0 ->
  agree 0 (Zlength F) wc (ms_weight st0) -> weights_ok (ms_weight st0) (Zlength F) ->
  Zlength hc = 260 -> Zlength pc = 516 -> @Znth val Vundef 0 hc = Vint (Int.repr 0) ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _i (Vint (Int.repr 1)); temp _nHeap (Vint (Int.repr 0));
            temp _nNodes (Vint (Int.repr (Zlength F)));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    build_loop
    (normal_ret_assert
      (EX hc' : list val, EX pc' : list val,
        PROP (Zlength hc' = 260; Zlength pc' = 516;
              agree 0 (Zlength F) hc' (ms_heap (mcl_build (length F) st0));
              heap_ok (ms_heap (mcl_build (length F) st0)) (Zlength F) (Zlength F);
              length (ms_heap (mcl_build (length F) st0)) = (length F + 2)%nat;
              forall j, 1 <= j <= Zlength F -> Znth j pc' = Vint (Int.repr (-1)))
        LOCAL (temp _nHeap (Vint (Int.repr (Zlength F)));
               temp _nNodes (Vint (Int.repr (Zlength F)));
               lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
               lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
               temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
        SEP (data_at Tsh (tarray tint 516) pc' v_parent; data_at Tsh (tarray tint 516) wc v_weight;
             data_at Tsh (tarray tint 260) hc' v_heap;
             data_at shl (tarray tuchar (Zlength F)) lc lenp;
             data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros HA Hst0h Hst0hl Hst0h0 HW HWok Hhcl Hpcl Hhc0.
  assert (HaA : Zlength F = Z.of_nat (length F)) by apply Zlength_correct.
  unfold build_loop, mcl_Delta. abbreviate_semax.
  forward_loop
    (EX i : Z, EX hc' : list val, EX pc' : list val,
      PROP (1 <= i <= Zlength F + 1; Zlength hc' = 260; Zlength pc' = 516;
            agree 0 (i - 1) hc' (ms_heap (mcl_build (Z.to_nat (i - 1)) st0));
            heap_ok (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)) (i - 1) (Zlength F);
            length (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)) = (length F + 2)%nat;
            forall j, 1 <= j <= i - 1 -> Znth j pc' = Vint (Int.repr (-1)))
      LOCAL (temp _i (Vint (Int.repr i)); temp _nHeap (Vint (Int.repr (i - 1)));
             temp _nNodes (Vint (Int.repr (Zlength F)));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc' v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    continue:
    (EX i : Z, EX hc' : list val, EX pc' : list val,
      PROP (1 <= i <= Zlength F; Zlength hc' = 260; Zlength pc' = 516;
            agree 0 i hc' (ms_heap (mcl_build (Z.to_nat i) st0));
            heap_ok (ms_heap (mcl_build (Z.to_nat i) st0)) i (Zlength F);
            length (ms_heap (mcl_build (Z.to_nat i) st0)) = (length F + 2)%nat;
            forall j, 1 <= j <= i -> Znth j pc' = Vint (Int.repr (-1)))
      LOCAL (temp _i (Vint (Int.repr i)); temp _nHeap (Vint (Int.repr i));
             temp _nNodes (Vint (Int.repr (Zlength F)));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc' v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
    (EX hc' : list val, EX pc' : list val,
      PROP (Zlength hc' = 260; Zlength pc' = 516;
            agree 0 (Zlength F) hc' (ms_heap (mcl_build (length F) st0));
            heap_ok (ms_heap (mcl_build (length F) st0)) (Zlength F) (Zlength F);
            length (ms_heap (mcl_build (length F) st0)) = (length F + 2)%nat;
            forall j, 1 <= j <= Zlength F -> Znth j pc' = Vint (Int.repr (-1)))
      LOCAL (temp _nHeap (Vint (Int.repr (Zlength F)));
             temp _nNodes (Vint (Int.repr (Zlength F)));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc' v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc' v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry: i = 1, nothing built yet *)
    Exists 1 hc pc.
    replace (Z.to_nat (1 - 1)) with O by reflexivity. cbn [mcl_build].
    entailer!. split.
    + intros j Hj. assert (j = 0) by lia. subst j. rewrite Hst0h0. exact Hhc0.
    + split; [exact Hst0h0 | intros; lia].
  - (* a pass *)
    Intros i hc' pc'.
    match goal with H : forall j, 1 <= j <= i - 1 -> Znth j pc' = _ |- _ => rename H into Hpc end.
    forward_if.
    + (* i <= alphaSize *)
      forward. (* parent[i] = -1 *)
      forward. (* nHeap++ *)
      rewrite add_repr, Z.sub_add.
      forward. (* heap[nHeap] = i *)
      forward. (* zz = nHeap *)
      forward. (* tmp = heap[zz] *)
      { entailer!. rewrite upd_Znth_same by lia. exact I. }
      rewrite upd_Znth_same by lia.
      remember (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)) as hb eqn:Hhb.
      remember (mcl_up_loop (ms_weight st0) i (Z.to_nat i) (mcl_set hb i i) i) as R eqn:HR.
      (* UPHEAP(nHeap), huffman.c:33-42 *)
      forward_loop
        (EX zz : Z, EX h : list Z, EX m : nat, EX hc2 : list val,
          PROP (mcl_up_loop (ms_weight st0) i m h zz = R; 1 <= zz <= i; zz <= Z.of_nat m;
                heap_ok h i (Zlength F); length h = (length F + 2)%nat;
                agree 0 i hc2 h; Zlength hc2 = 260)
          LOCAL (temp _tmp (Vint (Int.repr i)); temp _zz (Vint (Int.repr zz));
                 temp _nHeap (Vint (Int.repr i));
                 temp _i (Vint (Int.repr i)); temp _nNodes (Vint (Int.repr (Zlength F)));
                 lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
                 lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
                 temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
          SEP (data_at Tsh (tarray tint 516) (upd_Znth i pc' (Vint (Int.neg (Int.repr 1)))) v_parent;
               data_at Tsh (tarray tint 516) wc v_weight;
               data_at Tsh (tarray tint 260) hc2 v_heap;
               data_at shl (tarray tuchar (Zlength F)) lc lenp;
               data_at shf (tarray tint (Zlength F)) (ints F) freqp))
        break:
        (EX hc2 : list val,
          PROP (agree 0 i hc2 (fst R); heap_ok (fst R) i (Zlength F); 1 <= snd R <= i;
                length (fst R) = (length F + 2)%nat; Zlength hc2 = 260)
          LOCAL (temp _tmp (Vint (Int.repr i)); temp _zz (Vint (Int.repr (snd R)));
                 temp _nHeap (Vint (Int.repr i));
                 temp _i (Vint (Int.repr i)); temp _nNodes (Vint (Int.repr (Zlength F)));
                 lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
                 lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
                 temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
          SEP (data_at Tsh (tarray tint 516) (upd_Znth i pc' (Vint (Int.neg (Int.repr 1)))) v_parent;
               data_at Tsh (tarray tint 516) wc v_weight;
               data_at Tsh (tarray tint 260) hc2 v_heap;
               data_at shl (tarray tuchar (Zlength F)) lc lenp;
               data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
      * (* entry *)
        Exists i (mcl_set hb i i) (Z.to_nat i) (upd_Znth i hc' (Vint (Int.repr i))).
        entailer!. split; [|split].
        -- apply heap_ok_push; auto; lia.
        -- rewrite mcl_set_length. assumption.
        -- apply (agree_upd 0 (i - 1)); auto; lia.
      * (* a pass of UPHEAP *)
        Intros zz h m hc2.
        match goal with H : mcl_up_loop _ _ m h zz = R |- _ => rename H into HupR end.
        match goal with H : heap_ok h i _ |- _ => rename H into Hhok end.
        match goal with H : agree 0 i hc2 h |- _ => rename H into Hagh end.
        match goal with H : length h = _ |- _ => rename H into Hhlen end.
        forward. (* t'37 = weight[tmp] *)
        { rewrite (agree_get 0 (Zlength F) _ _ i HW) by lia. entailer!. }
        rewrite (agree_get 0 (Zlength F) _ _ i HW) by lia.
        assert (Hz2 : Int.shr (Int.repr zz) (Int.repr 1) = Int.repr (zz / 2)).
        { rewrite shr_repr by rep_lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
        assert (Hzz2 : 0 <= zz / 2 <= i) by (split; [apply Z.div_pos | apply Z.div_le_upper_bound]; lia).
        pose proof (heap_ok_get h i (Zlength F) (zz / 2) Hhok ltac:(lia) Hzz2) as Hhz.
        forward. (* t'38 = heap[zz >> 1] *)
        { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
        { rewrite Hz2, Int.signed_repr by rep_lia. rewrite (agree_get 0 i _ _ (zz / 2) Hagh) by lia.
          entailer!. }
        rewrite Hz2, Int.signed_repr by rep_lia. rewrite (agree_get 0 i _ _ (zz / 2) Hagh) by lia.
        forward. (* t'39 = weight[t'38] *)
        { rewrite (agree_get 0 (Zlength F) _ _ _ HW) by lia. entailer!. }
        rewrite (agree_get 0 (Zlength F) _ _ _ HW) by lia.
        pose proof (weights_ok_get _ _ i HWok ltac:(lia)) as Hwi.
        pose proof (weights_ok_get _ _ _ HWok Hhz) as Hwz.
        forward_if.
        -- (* lighter than its parent: up one level *)
           assert (Hzz : 2 <= zz).
           { destruct (Z.eq_dec zz 1) as [->|]; [|lia].
             change (1 / 2) with 0 in *. rewrite (proj1 Hhok) in *.
             rewrite (proj1 HWok) in *. lia. }
           assert (Hzz2' : 1 <= zz / 2) by (apply Z.div_le_lower_bound; lia).
           assert (Hzz2'' : zz / 2 <= zz - 1) by (apply Z.div_le_upper_bound; lia).
           forward. (* t'36 = heap[zz >> 1] *)
           { entailer!. rewrite Hz2, Int.signed_repr by rep_lia. lia. }
           { rewrite Hz2, Int.signed_repr by rep_lia.
             rewrite (agree_get 0 i _ _ (zz / 2) Hagh) by lia. entailer!. }
           rewrite Hz2, Int.signed_repr by rep_lia.
           rewrite (agree_get 0 i _ _ (zz / 2) Hagh) by lia.
           forward. (* heap[zz] = t'36 *)
           forward. (* zz = zz >> 1 *)
           destruct m as [|m']; [lia|].
           assert (1 <= mcl_get h (zz / 2) <= Zlength F) by (apply (proj2 Hhok); lia).
           assert (F1 : mcl_up_loop (ms_weight st0) i m' (mcl_set h zz (mcl_get h (zz / 2)))
                          (zz / 2) = R) by (rewrite <- up_loop_go by lia; assumption).
           assert (F2 : heap_ok (mcl_set h zz (mcl_get h (zz / 2))) i (Zlength F))
             by (apply heap_ok_set; auto; lia).
           assert (F3 : length (mcl_set h zz (mcl_get h (zz / 2))) = (length F + 2)%nat)
             by (rewrite mcl_set_length; assumption).
           assert (F4 : agree 0 i (upd_Znth zz hc2 (Vint (Int.repr (mcl_get h (zz / 2)))))
                          (mcl_set h zz (mcl_get h (zz / 2))))
             by (apply (agree_upd 0 i); auto; lia).
           Exists (zz / 2) (mcl_set h zz (mcl_get h (zz / 2))) m'
             (upd_Znth zz hc2 (Vint (Int.repr (mcl_get h (zz / 2))))).
           rewrite Hz2. entailer!.
        -- (* not lighter: the loop ends *)
           forward.
           assert (HRe : R = (h, zz)).
           { rewrite <- HupR. destruct m as [|m']; [lia|]. apply up_loop_stop. lia. }
           Exists hc2. rewrite HRe. cbn [fst snd]. entailer!.
      * (* heap[zz] = tmp *)
        Intros hc2.
        forward.
        Exists i (upd_Znth (snd R) hc2 (Vint (Int.repr i))) (upd_Znth i pc' (Vint (Int.neg (Int.repr 1)))).
        assert (Hb : ms_heap (mcl_build (Z.to_nat i) st0) = mcl_set (fst R) (snd R) i).
        { rewrite HR. subst hb. apply build_heap_eq; auto; lia. }
        rewrite Hb.
        match goal with H : agree 0 i hc2 (fst R) |- _ => rename H into HagR end.
        match goal with H : heap_ok (fst R) i _ |- _ => rename H into HokR end.
        match goal with H : length (fst R) = _ |- _ => rename H into HlenR end.
        assert (F1 : agree 0 i (upd_Znth (snd R) hc2 (Vint (Int.repr i))) (mcl_set (fst R) (snd R) i))
          by (apply (agree_upd 0 i); auto; lia).
        assert (F2 : heap_ok (mcl_set (fst R) (snd R) i) i (Zlength F))
          by (apply heap_ok_set; auto; lia).
        assert (F3 : length (mcl_set (fst R) (snd R) i) = (length F + 2)%nat)
          by (rewrite mcl_set_length; assumption).
        assert (F4 : forall j, 1 <= j <= i ->
                  Znth j (upd_Znth i pc' (Vint (Int.neg (Int.repr 1)))) = Vint (Int.repr (-1))).
        { intros j Hj. destruct (Z.eq_dec j i) as [->|].
          - rewrite upd_Znth_same by lia. reflexivity.
          - rewrite upd_Znth_diff by lia. apply Hpc. lia. }
        entailer!.
    + (* i > alphaSize: the loop ends *)
      forward.
      assert (i = Zlength F + 1) by lia. subst i.
      replace (Z.to_nat (Zlength F + 1 - 1)) with (length F) in * by lia.
      Exists hc' pc'. entailer!.
      replace (Zlength F + 1 - 1) with (Zlength F) in * by lia. auto.
  - (* i++ *)
    Intros i hc' pc'. forward. Exists (i + 1) hc' pc'.
    replace (i + 1 - 1) with i by lia. entailer!.
  - (* after the loop: its exit is the postcondition *)
    apply ENTAIL_refl.
Qed.

End Build.
