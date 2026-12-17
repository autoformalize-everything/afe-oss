(** The VST proof of [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148) against
    [BZ2_hbMakeCodeLengths_spec] (Spec.v): when the C returns, [len] holds the Rocq copy's
    [make_code_lengths F maxLen].

    The weights' initialisation (huffman.c:79-80) and the heap-building loop (huffman.c:91-96)
    are proved here; the merge loop's body (huffman.c:101-109) is Merge.v's [merge_pass], the
    lengths' loop (huffman.c:115-121) Lens.v's [lens_semax], the rescaling (huffman.c:142-146)
    Scale.v's [scale_semax].

    The outer loop [while (True)] (huffman.c:82-147) keeps [n], the rounds the copy has left,
    and the copy's weights [w] and lengths [lo] with [make_code_lengths F mx = mcl_loop A mx n w
    lo]. A round whose lengths are all at most [maxLen] ends the loop with them (huffman.c:123,
    [mcl_loop_done]). Otherwise the C rescales; with [n > 0] so does the copy
    ([mcl_loop_again]); with [n = 0] the copy has stopped, and the C goes on with leaf weights
    that the rescaling left as they were ([leaf_ok 0], [leaf_ok_stable], bridge.v), so the same
    [w] and [lo] still describe it: if it ever returns, it returns the copy's lengths.

    Neither [AssertH] (huffman.c:98, 112) can fail: [nHeap = alphaSize <= 258] after the heap
    is built and [nNodes = 2 * alphaSize - 1 <= 515] after the merges, so the body calls no
    function and [Gprog] holds only this function's spec. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Merge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Lens.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Scale.

Definition Gprog : funspecs := ltac:(with_library prog [BZ2_hbMakeCodeLengths_spec]).

(** * The weights' initialisation (huffman.c:79-80) *)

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

(** * The function *)

Lemma body_BZ2_hbMakeCodeLengths :
  semax_body Vprog Gprog f_BZ2_hbMakeCodeLengths BZ2_hbMakeCodeLengths_spec.
Proof.
start_function.
assert (HaA : Zlength F = Z.of_nat (length F)) by apply Zlength_correct.
pose proof (w_start_length F) as Hw0.
(* huffman.c:79-80 *)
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
  forward. Exists 0 (Zrepeat Vundef 516). entailer!.
  all: try split; intros j Hj; lia.
- (* body *)
  Intros i wc.
  forward_if.
  + (* i < alphaSize *)
    assert (HFi : 0 <= Znth i F < 2 ^ 23) by (eapply Forall_Znth; [exact H0 | lia]).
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
    * forward. entailer!. destruct (Z.eqb_spec (Znth i F) 0); [reflexivity|].
      exfalso. apply n. apply repr_inj_signed; rep_lia.
    * forward. { entailer!. rewrite Znth_ints by lia. exact I. }
      rewrite Znth_ints by lia.
      forward. entailer!. destruct (Z.eqb_spec (Znth i F) 0); [|reflexivity].
      exfalso. apply H7. rewrite e. reflexivity.
    * forward. (* weight[i+1] = t'1 << 8 *)
      Exists i (upd_Znth (i + 1) wc (Vint (Int.repr (init_val (mcl_get F i))))).
      rewrite init_val_eq by (auto; lia).
      entailer!.
      split; [apply init_step; auto; lia | apply init_leaves; auto; lia].
  + (* i >= alphaSize: break *)
    forward.
    assert (i = Zlength F) by lia. subst i.
    Exists wc. rewrite HaA, Nat2Z.id in *. entailer!.
- (* i++ *)
  Intros i wc. forward. Exists (i + 1) wc. entailer!.
- (* the outer loop, huffman.c:82-147 *)
  Intros wc0.
  forward_loop
    (EX n : nat, EX w : list Z, EX lo : list Z,
     EX wc : list val, EX hc : list val, EX pc : list val, EX lc : list val,
      PROP (make_code_lengths F mx = mcl_loop (length F) mx n w lo;
            length w = (length F * 2 + 2)%nat; length lo = length F;
            forall j, 1 <= j <= Zlength F -> leaf_ok n (mcl_get w j);
            Zlength wc = 516; Zlength hc = 260; Zlength pc = 516; Zlength lc = Zlength F;
            agree 1 (Zlength F) wc w)
      LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
    (EX wc : list val, EX hc : list val, EX pc : list val,
      PROP (Forall (fun x => 0 <= x <= mx) (make_code_lengths F mx))
      LOCAL (lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc v_heap;
           data_at shl (tarray tuchar (Zlength F)) (len_bytes (make_code_lengths F mx)) lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  + (* entry *)
    Exists mcl_rounds (mcl_init F (length F) (w_start F)) (len_start F)
      wc0 (Zrepeat Vundef 260) (Zrepeat Vundef 516) (Zrepeat Vundef (Zlength F)).
    entailer!.
    split; [rewrite mcl_init_length; exact Hw0|].
    split; [apply len_start_length | list_solve].
  + (* a round *)
    clear dependent wc0.
    Intros n w lo wc hc pc lc.
    match goal with H : make_code_lengths F mx = _ |- _ => rename H into Hloop end.
    match goal with H : length w = _ |- _ => rename H into Hwlen end.
    match goal with H : length lo = _ |- _ => rename H into Hlolen end.
    match goal with H : forall j, _ -> leaf_ok n _ |- _ => rename H into Hleaf end.
    match goal with H : agree 1 _ wc w |- _ => rename H into Hag end.
    forward. (* nNodes = alphaSize *)
    forward. (* nHeap = 0 *)
    forward. (* heap[0] = 0 *)
    forward. (* weight[0] = 0 *)
    forward. (* parent[0] = -2 *)
    remember (mcl_start (length F) w) as st0 eqn:Hst0.
    assert (Hst0h : ms_nheap st0 = 0) by (subst st0; reflexivity).
    assert (Hst0n : ms_nnodes st0 = Zlength F) by (subst st0; cbn; lia).
    assert (Hst0hl : length (ms_heap st0) = (length F + 2)%nat)
      by (subst st0; apply mcl_start_heap_length).
    assert (Hst0hg : forall j, mcl_get (ms_heap st0) j = 0)
      by (subst st0; intros; apply mcl_start_heap_get).
    assert (Hst0pl : length (ms_parent st0) = (length F * 2 + 2)%nat)
      by (subst st0; apply mcl_start_parent_length).
    assert (Hst0pg : forall j, mcl_get (ms_parent st0) j = 0)
      by (subst st0; intros; apply mcl_start_parent_get).
    assert (Hst0wl : length (ms_weight st0) = (length F * 2 + 2)%nat)
      by (subst st0; cbn; rewrite mcl_set_length; exact Hwlen).
    assert (HW : agree 0 (Zlength F) (upd_Znth 0 wc (Vint (Int.repr 0))) (ms_weight st0)).
    { subst st0. cbn [ms_weight mcl_start]. intros j Hj. destruct (Z.eq_dec j 0) as [->|].
      - rewrite upd_Znth_same by lia. rewrite mcl_get_set_eq by lia. reflexivity.
      - rewrite upd_Znth_diff by lia. rewrite mcl_get_set_ne by lia. apply Hag; lia. }
    assert (HWok : weights_ok (ms_weight st0) (Zlength F)).
    { subst st0. cbn [ms_weight mcl_start]. split.
      - rewrite mcl_get_set_eq by lia. reflexivity.
      - intros j Hj. rewrite mcl_get_set by lia. destruct (Z.eqb_spec 0 j); [lia|].
        pose proof (leaf_ok_bounds n (mcl_get w j) (Hleaf j ltac:(lia))). lia. }
    assert (HWleaf : forall j, 1 <= j <= Zlength F -> mcl_get (ms_weight st0) j = mcl_get w j).
    { subst st0. cbn [ms_weight mcl_start]. intros j Hj. apply mcl_get_set_ne; lia. }
    (* huffman.c:91-96: the heap *)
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
        SEP (data_at Tsh (tarray tint 516) pc' v_parent;
             data_at Tsh (tarray tint 516) (upd_Znth 0 wc (Vint (Int.repr 0))) v_weight;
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
        SEP (data_at Tsh (tarray tint 516) pc' v_parent;
             data_at Tsh (tarray tint 516) (upd_Znth 0 wc (Vint (Int.repr 0))) v_weight;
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
        SEP (data_at Tsh (tarray tint 516) pc' v_parent;
             data_at Tsh (tarray tint 516) (upd_Znth 0 wc (Vint (Int.repr 0))) v_weight;
             data_at Tsh (tarray tint 260) hc' v_heap;
             data_at shl (tarray tuchar (Zlength F)) lc lenp;
             data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
    * (* entry: i = 1 *)
      forward.
      Exists 1 (upd_Znth 0 hc (Vint (Int.repr 0))) (upd_Znth 0 pc (Vint (Int.neg (Int.repr 2)))).
      entailer!. simpl. split.
      -- intros j Hj. assert (j = 0) by lia. subst j. rewrite upd_Znth_same by lia.
         rewrite Hst0hg. reflexivity.
      -- split; [apply Hst0hg | intros; lia].
    * (* body *)
      Intros i hc' pc'.
      forward_if.
      -- (* i <= alphaSize *)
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
                 data_at Tsh (tarray tint 516) (upd_Znth 0 wc (Vint (Int.repr 0))) v_weight;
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
                 data_at Tsh (tarray tint 516) (upd_Znth 0 wc (Vint (Int.repr 0))) v_weight;
                 data_at Tsh (tarray tint 260) hc2 v_heap;
                 data_at shl (tarray tuchar (Zlength F)) lc lenp;
                 data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
        ++ (* entry *)
          Exists i (mcl_set hb i i) (Z.to_nat i) (upd_Znth i hc' (Vint (Int.repr i))).
          entailer!. split; [|split].
          ** apply heap_ok_push; auto; lia.
          ** rewrite mcl_set_length. assumption.
          ** apply (agree_upd 0 (i - 1)); auto; lia.
        ++ (* body *)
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
          ** (* lighter than its parent: up one level *)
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
          ** (* not lighter: stop *)
             forward.
             assert (HRe : R = (h, zz)).
             { rewrite <- HupR. destruct m as [|m']; [lia|]. apply up_loop_stop. lia. }
             Exists hc2. rewrite HRe. cbn [fst snd]. entailer!.
        ++ (* heap[zz] = tmp *)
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
            - rewrite upd_Znth_diff by lia. apply H13. lia. }
          entailer!.
      -- (* i > alphaSize: break *)
        forward.
        assert (i = Zlength F + 1) by lia. subst i.
        replace (Z.to_nat (Zlength F + 1 - 1)) with (length F) in * by lia.
        Exists hc' pc'. entailer!.
        replace (Zlength F + 1 - 1) with (Zlength F) in * by lia. auto.
    * (* i++ *)
      Intros i hc' pc'. forward. Exists (i + 1) hc' pc'.
      replace (i + 1 - 1) with i by lia. entailer!.
    * (* AssertH(nHeap < 260, 2001), huffman.c:98: it holds *)
      Intros hcb pcb.
      remember (mcl_build (length F) st0) as stb eqn:Hstb.
      destruct (mcl_build_fields (length F) st0) as (Hbw & Hbp & Hbn & Hbh).
      rewrite <- Hstb in Hbw, Hbp, Hbn, Hbh.
      forward_if True.
      { (* nHeap = alphaSize <= 258 *)
        exfalso.
        match goal with H : Int.repr (Z.b2z (Int.lt _ _)) = Int.zero |- _ => rename H into Hc end.
        rewrite add_repr, lt_repr_eq in Hc by rep_lia.
        destruct (Z.ltb_spec (Zlength F) (258 + 2)); [|lia].
        apply Int.one_not_zero. exact Hc. }
      { forward. entailer!. }
      Intros.
      (* huffman.c:100-110: the merge loop, its body Merge.v's [merge_pass] *)
      forward_loop (merge_inv F mx w stb shl shf lc lenp freqp v_heap v_weight v_parent)
        break:
        (EX hc2 : list val, EX wc2 : list val, EX pc2 : list val,
          PROP (ms_nnodes (mcl_merge_loop stb) = 2 * Zlength F - 1;
                parent_ok (ms_parent (mcl_merge_loop stb)) (ms_nnodes (mcl_merge_loop stb));
                forall j, 1 <= j <= Zlength F -> mcl_get (ms_weight (mcl_merge_loop stb)) j = mcl_get w j;
                length (ms_weight (mcl_merge_loop stb)) = (length F * 2 + 2)%nat;
                length (ms_parent (mcl_merge_loop stb)) = (length F * 2 + 2)%nat;
                agree 0 (ms_nnodes (mcl_merge_loop stb)) wc2 (ms_weight (mcl_merge_loop stb));
                pagree 1 (ms_nnodes (mcl_merge_loop stb)) pc2 (ms_parent (mcl_merge_loop stb));
                Zlength hc2 = 260; Zlength wc2 = 516; Zlength pc2 = 516)
          LOCAL (temp _nNodes (Vint (Int.repr (ms_nnodes (mcl_merge_loop stb))));
                 lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
                 lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
                 temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
          SEP (data_at Tsh (tarray tint 516) pc2 v_parent;
               data_at Tsh (tarray tint 516) wc2 v_weight;
               data_at Tsh (tarray tint 260) hc2 v_heap;
               data_at shl (tarray tuchar (Zlength F)) lc lenp;
               data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
      -- (* entry *)
        assert (F1 : weights_ok (ms_weight stb) (ms_nnodes stb)) by (rewrite Hbw, Hbn, Hst0n; exact HWok).
        assert (F2 : parent_ok (ms_parent stb) (ms_nnodes stb)).
        { rewrite Hbp, Hbn, Hst0n. split; intros; left + idtac; apply Hst0pg. }
        assert (F3 : forall j, 1 <= j <= Zlength F -> mcl_get (ms_weight stb) j = mcl_get w j)
          by (rewrite Hbw; exact HWleaf).
        assert (F4 : length (ms_weight stb) = (length F * 2 + 2)%nat) by (rewrite Hbw; exact Hst0wl).
        assert (F5 : length (ms_parent stb) = (length F * 2 + 2)%nat) by (rewrite Hbp; exact Hst0pl).
        assert (F6 : agree 0 (ms_nnodes stb) (upd_Znth 0 wc (Vint (Int.repr 0))) (ms_weight stb))
          by (rewrite Hbw, Hbn, Hst0n; exact HW).
        assert (F7 : pagree 1 (ms_nnodes stb) pcb (ms_parent stb)).
        { rewrite Hbp, Hbn, Hst0n. intros j Hj. rewrite Hst0pg.
          match goal with H : forall j, 1 <= j <= Zlength F -> Znth j pcb = _ |- _ => rewrite H by lia end.
          reflexivity. }
        assert (F8 : ms_nheap stb = Zlength F) by (rewrite Hbh, Hst0h; lia).
        assert (F9 : ms_nnodes stb = Zlength F) by (rewrite Hbn, Hst0n; reflexivity).
        assert (MO : merge_ok F w stb stb hcb (upd_Znth 0 wc (Vint (Int.repr 0))) pcb).
        { rewrite F9 in F1, F2, F6, F7.
          constructor; rewrite ?F8, ?F9, ?Zlength_upd_Znth; first [reflexivity | lia | assumption]. }
        unfold merge_inv. Exists stb hcb (upd_Znth 0 wc (Vint (Int.repr 0))) pcb.
        rewrite F8, F9. entailer!.
      -- (* a pass *)
        unfold merge_inv. Intros st hc2 wc2 pc2.
        match goal with H : merge_ok _ _ _ _ _ _ _ |- _ => rename H into MO end.
        pose proof MO as MO'.
        destruct MO' as [Mloop Mnh Msum Mheap Mw Mp Mleaves Mhl Mwl Mpl Mhc Mwc Mpc Mhcl Mwcl Mpcl].
        forward_if.
        ++ (* nHeap > 1 *)
          assert (Hgt : ms_nheap st > 1).
          { first [ lia
                  | match goal with H : Int.lt _ _ = true |- _ =>
                      rewrite lt_repr_eq in H by rep_lia; apply Z.ltb_lt in H; lia end ]. }
          eapply semax_pre; [| apply (merge_pass Delta_specs F mx w stb st hc2 wc2 pc2 lc
                                  shl shf lenp freqp v_heap v_weight v_parent ltac:(lia) MO Hgt)].
          entailer!.
        ++ (* nHeap <= 1: the loop ends *)
          assert (Hle : ms_nheap st <= 1).
          { first [ lia
                  | match goal with H : Int.lt _ _ = false |- _ =>
                      rewrite lt_repr_eq in H by rep_lia; apply Z.ltb_ge in H; lia end ]. }
          forward.
          rewrite <- Mloop, mcl_merge_loop_done by lia.
          Exists hc2 wc2 pc2. entailer!.
      -- (* AssertH(nNodes < 516, 2002), huffman.c:112: it holds *)
        Intros hcm wcm pcm.
        remember (mcl_merge_loop stb) as stm eqn:Hstm.
        match goal with H : ms_nnodes stm = _ |- _ => rename H into Hnnm end.
        match goal with H : parent_ok (ms_parent stm) _ |- _ => rename H into Hpm end.
        match goal with H : forall j, _ -> mcl_get (ms_weight stm) j = _ |- _ => rename H into Hleafm end.
        match goal with H : length (ms_weight stm) = _ |- _ => rename H into Hwlm end.
        match goal with H : length (ms_parent stm) = _ |- _ => rename H into Hplm end.
        match goal with H : agree 0 _ wcm _ |- _ => rename H into Hwcm end.
        match goal with H : pagree 1 _ pcm _ |- _ => rename H into Hpcm end.
        forward_if True.
        { (* nNodes = 2 * alphaSize - 1 <= 515 *)
          exfalso.
          match goal with H : Int.repr (Z.b2z (Int.lt _ _)) = Int.zero |- _ => rename H into Hc end.
          rewrite ?mul_repr, ?add_repr, lt_repr_eq in Hc by rep_lia.
          destruct (Z.ltb_spec (ms_nnodes stm) (258 * 2)); [|lia].
          apply Int.one_not_zero. exact Hc. }
        { forward. entailer!. }
        Intros.
        (* huffman.c:114-121: the lengths, Lens.v's [lens_semax] *)
        forward. (* tooLong = False *)
        replace (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 0))) with (Int.repr 0) by reflexivity.
        apply seq_assoc1. unfold Sfor at 1. apply seq_assoc1.
        forward. (* i = 1 *)
        eapply semax_seq'.
        { eapply semax_pre; [| apply (lens_semax Delta_specs F mx (ms_parent stm) lo (ms_nnodes stm) pcm wcm hcm lc
                                  shl shf lenp freqp v_heap v_weight v_parent ltac:(assumption)
                                  ltac:(assumption) ltac:(lia) Hnnm Hpm Hplm Hpcm ltac:(assumption)
                                  Hlolen ltac:(assumption))].
          entailer!. }
        Intros lc'.
        remember (mcl_lens (ms_parent stm) mx (length F) (lo, false)) as LT eqn:Elens.
        destruct LT as [l' tl]. cbn [fst snd] in *.
        try match goal with H : lc' = len_bytes l' |- _ => subst lc' end.
        match goal with H : lens_ok mx (l', tl) _ |- _ => rename H into Hlok end.
        assert (Hround : mcl_round (length F) mx w lo = (stm, (l', tl))).
        { rewrite mcl_round_eq, <- Hst0, <- Hstb, <- Hstm, <- Elens. reflexivity. }
        assert (Hl'len : length l' = length F).
        { pose proof (mcl_lens_length (ms_parent stm) mx (length F) (lo, false)) as Hll.
          rewrite <- Elens in Hll. cbn [fst] in Hll. rewrite Hll. exact Hlolen. }
        forward_if.
        ++ (* tooLong unset: the loop ends with this round's lengths (huffman.c:123) *)
          match goal with H : Int.repr (Z.b2z tl) = Int.zero |- _ => rename H into Hz end.
          assert (Htl : tl = false).
          { destruct tl; [|reflexivity]. exfalso. apply Int.one_not_zero. exact Hz. }
          subst tl.
          assert (Hres : make_code_lengths F mx = l')
            by (rewrite Hloop; eapply mcl_loop_done; exact Hround).
          assert (Hall : Forall (fun x => 0 <= x <= mx) l')
            by (apply (lens_ok_all mx l' (Zlength F)); [exact Hlok | lia]).
          forward. (* break *)
          Exists wcm hcm pcm. rewrite Hres. entailer!.
        ++ (* tooLong set: the rescaling, Scale.v's [scale_semax] (huffman.c:142-146) *)
          match goal with H : Int.repr (Z.b2z tl) <> Int.zero |- _ => rename H into Hz end.
          assert (Htl : tl = true).
          { destruct tl; [reflexivity|]. exfalso. apply Hz. reflexivity. }
          subst tl.
          unfold Sfor. forward. (* i = 1 *)
          assert (Hagw : agree 1 (Zlength F) wcm w).
          { intros j Hj. rewrite (agree_get _ _ _ _ j Hwcm) by lia. rewrite Hleafm by lia. reflexivity. }
          eapply semax_post'; [| eapply semax_pre; [| apply (scale_semax Delta_specs F mx w n wcm pcm hcm
                                   (len_bytes l') shl shf lenp freqp v_heap v_weight v_parent ltac:(lia)
                                   ltac:(assumption) Hagw Hleaf)]].
          ** (* the next round *)
            Intros wc'.
            match goal with H : forall j, 1 <= j <= Zlength F -> Znth j wc' = _ |- _ => rename H into Hsc end.
            assert (Hlcl : Zlength (len_bytes l') = Zlength F)
              by (unfold len_bytes; rewrite Zlength_map, !Zlength_correct, Hl'len; reflexivity).
            destruct n as [|n'].
            --- (* the copy has stopped; rescaling leaves its leaf weights as they are *)
              assert (Hag' : agree 1 (Zlength F) wc' w).
              { intros j Hj. rewrite Hsc by exact Hj.
                rewrite leaf_ok_stable by (apply Hleaf; exact Hj). reflexivity. }
              Exists 0%nat w lo wc' hcm pcm (len_bytes l'). entailer!.
            --- (* the copy rescales too, huffman.c:142-146 *)
              set (w' := mcl_scale (length F) (ms_weight stm)).
              assert (Hw'get : forall j, 1 <= j <= Zlength F -> mcl_get w' j = scale_val (mcl_get w j)).
              { intros j Hj. unfold w'. rewrite mcl_scale_get by lia.
                replace ((1 <=? j) && (j <=? Z.of_nat (length F)))%bool with true
                  by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
                rewrite Hleafm by exact Hj. reflexivity. }
              assert (Hloop' : make_code_lengths F mx = mcl_loop (length F) mx n' w' l').
              { rewrite Hloop. apply (mcl_loop_again _ _ _ _ _ stm). exact Hround. }
              assert (Hw'len : length w' = (length F * 2 + 2)%nat)
                by (unfold w'; rewrite mcl_scale_length; exact Hwlm).
              assert (Hleaf' : forall j, 1 <= j <= Zlength F -> leaf_ok n' (mcl_get w' j)).
              { intros j Hj. rewrite Hw'get by exact Hj. apply leaf_ok_scale. apply Hleaf. exact Hj. }
              assert (Hag' : agree 1 (Zlength F) wc' w').
              { intros j Hj. rewrite Hsc by exact Hj. rewrite Hw'get by exact Hj. reflexivity. }
              Exists n' w' l' wc' hcm pcm (len_bytes l'). entailer!.
          ** entailer!.
  + (* the outer loop ends: the function returns *)
    Intros wcf hcf pcf. forward.
    (* the frame: the three local arrays, whatever they hold *)
    cancel.
Qed.
