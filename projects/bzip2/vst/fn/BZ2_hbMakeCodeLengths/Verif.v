(** The VST proof of [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148) against
    [BZ2_hbMakeCodeLengths_spec] (Spec.v): when the C returns, [len] holds the Rocq copy's
    [make_code_lengths F maxLen].

    Each loop is proved in its own file and put together here: the weights' initialisation
    (huffman.c:79-80) is Weights.v's [init_semax], the heap-building loop (huffman.c:91-96)
    Build.v's [build_semax], the merge loop's body (huffman.c:101-109) Merge.v's [merge_pass],
    the lengths' loop (huffman.c:115-121) Lens.v's [lens_semax], the rescaling (huffman.c:142-146)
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
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Weights.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Build.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Merge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Lens.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Scale.

Definition Gprog : funspecs := ltac:(with_library prog [BZ2_hbMakeCodeLengths_spec]).

(** * The function *)

Lemma body_BZ2_hbMakeCodeLengths :
  semax_body Vprog Gprog f_BZ2_hbMakeCodeLengths BZ2_hbMakeCodeLengths_spec.
Proof.
start_function.
assert (HaA : Zlength F = Z.of_nat (length F)) by apply Zlength_correct.
pose proof (w_start_length F) as Hw0.
(* huffman.c:79-80: Weights.v's [init_semax] *)
apply seq_assoc1.
forward. (* i = 0 *)
eapply semax_seq'.
{ eapply semax_pre; [| apply (init_semax Delta_specs F mx shl shf lenp freqp v_heap v_weight v_parent
                              ltac:(assumption) ltac:(lia) ltac:(assumption))].
  entailer!. }
Intros wc0. abbreviate_semax.
(* the outer loop, huffman.c:82-147 *)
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
- (* entry *)
  Exists mcl_rounds (mcl_init F (length F) (w_start F)) (len_start F)
    wc0 (Zrepeat Vundef 260) (Zrepeat Vundef 516) (Zrepeat Vundef (Zlength F)).
  entailer!.
  split; [rewrite mcl_init_length; exact Hw0|].
  split; [apply len_start_length | list_solve].
- (* a round *)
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
  (* huffman.c:91-96: the heap, Build.v's [build_semax] *)
  apply seq_assoc1. apply seq_assoc1.
  forward. (* i = 1 *)
  eapply semax_seq'.
  { eapply semax_pre; [| apply (build_semax Delta_specs F mx st0 (upd_Znth 0 wc (Vint (Int.repr 0)))
                              (upd_Znth 0 hc (Vint (Int.repr 0))) (upd_Znth 0 pc (Vint (Int.neg (Int.repr 2))))
                              lc shl shf lenp freqp v_heap v_weight v_parent ltac:(lia) Hst0h Hst0hl
                              (Hst0hg 0) HW HWok ltac:(rewrite Zlength_upd_Znth; lia)
                              ltac:(rewrite Zlength_upd_Znth; lia) ltac:(apply upd_Znth_same; lia))].
    entailer!. }
  (* AssertH(nHeap < 260, 2001), huffman.c:98: it holds *)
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
- (* the outer loop ends: the function returns *)
  Intros wcf hcf pcf.
  (* The frame: the three local arrays, whatever they hold. They are weakened to [data_at_]
     first, so that the return's entailment with [stackframe_of] finds them as they are. Left
     to [forward] and [cancel] as [data_at] of their contents, the [forward] alone took about
     65 s and the [cancel] more than 4 minutes; this way, about 3 s together. *)
  sep_apply (data_at_data_at_ Tsh (tarray tint 516) pcf v_parent).
  sep_apply (data_at_data_at_ Tsh (tarray tint 516) wcf v_weight).
  sep_apply (data_at_data_at_ Tsh (tarray tint 260) hcf v_heap).
  forward.
  cancel.
Qed.
