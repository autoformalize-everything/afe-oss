(** What the postcondition of [BZ2_hbAssignCodes_spec] (Spec.v) gives a caller whose lengths all
    lie in [[minLen, maxLen]], as sendMTFValues's do: it computes [minLen] and [maxLen] as the
    least and greatest of the [alphaSize] lengths it passes (compress.c:482-487). Then [code]
    ends as the Oracle's codes for those lengths followed by its old contents:
    [code[0..alphaSize) = assignCodes length[0..alphaSize) minLen maxLen] (trial/oracle-map.tsv).
    A lemma about the spec, not the C: callers use it after [forward_call]. *)
Require Import VST.floyd.proofauto.
From Bzip2Spec Require Import AssignCodes.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.bridge.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.Spec.

Lemma post_all_in_range (L : list Z) (mn mx a : Z) (cv cv' : list val) :
  0 <= a <= Zlength L -> a <= Zlength cv ->
  Forall (fun x => mn <= x <= mx) (sublist 0 a L) ->
  Zlength cv' = Zlength cv ->
  (forall i, 0 <= i < Zlength cv ->
     Znth i cv' =
       if ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool
       then Vint (Int.repr (Znth i (assign_codes (sublist 0 a L) mn mx)))
       else Znth i cv) ->
  cv' = ints (assign_codes (sublist 0 a L) mn mx) ++ sublist a (Zlength cv) cv.
Proof.
  intros Ha Hc Hin Hlen Hcv.
  assert (Hz : Zlength (ints (assign_codes (sublist 0 a L) mn mx)) = a).
  { unfold ints. rewrite !Zlength_map, Zlength_assign_codes, Zlength_sublist; lia. }
  apply Znth_eq_ext.
  { rewrite Zlength_app, Hz, Zlength_sublist; lia. }
  intros i Hi. rewrite Hcv by lia.
  destruct (Z_lt_dec i a).
  - rewrite Znth_app1 by lia.
    assert (HLi : mn <= Znth i L <= mx).
    { rewrite Forall_forall in Hin.
      replace (Znth i L) with (Znth i (sublist 0 a L)) by (rewrite Znth_sublist by lia; f_equal; lia).
      apply Hin. apply Znth_In. rewrite Zlength_sublist; lia. }
    replace ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool with true.
    2: { symmetry. rewrite !andb_true_iff, Z.ltb_lt, !Z.leb_le. lia. }
    rewrite Znth_ints; [reflexivity|].
    rewrite Zlength_assign_codes, Zlength_sublist; lia.
  - rewrite Znth_app2 by lia. rewrite Hz.
    replace ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool with false.
    2: { symmetry. rewrite !andb_false_iff, Z.ltb_ge. lia. }
    rewrite Znth_sublist by lia. f_equal. lia.
Qed.
