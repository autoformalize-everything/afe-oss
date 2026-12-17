(** The lengths' loop (huffman.c:115-121), [lens_semax]: for [i] in [1..alphaSize], the walk
    [while (parent[k] >= 0) { k = parent[k]; j++; }] from leaf [i] (huffman.c:118) counts its
    depth [j], which goes to [len[i-1]] (as a byte, huffman.c:119) and sets [tooLong] if it is
    above [maxLen]. This is the copy's [mcl_lens] over the parents [P] the merge loop left, from
    the lengths [lo]; every entry it writes is a depth, and at most [maxLen] if [tooLong] stays
    unset ([lens_ok], bridge.v). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Defs.

(** A load whose value [E] gives: its side condition (the value is an [int]) and the value. *)
Ltac load E := forward; try (rewrite E; solve [entailer!]); try rewrite E.

Lemma cpar_cases P nn k :
  parent_ok P nn -> 1 <= k <= nn ->
  (mcl_get P k = 0 /\ cpar (mcl_get P k) = -1) \/
  (k < mcl_get P k <= nn /\ cpar (mcl_get P k) = mcl_get P k).
Proof.
  intros [H _] Hk. unfold cpar. destruct (H k Hk) as [E|E].
  - left. rewrite E. split; reflexivity.
  - right. split; [exact E|]. destruct (Z.eqb_spec (mcl_get P k) 0); [lia | reflexivity].
Qed.

(** The lengths' state after the pass for [i], from that after [i - 1] passes. *)
Lemma lens_succ P mx lo i :
  1 <= i ->
  mcl_lens P mx (Z.to_nat i) (lo, false) =
    (mcl_set (fst (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))) (i - 1)
       (mcl_walk P (length P) i 0),
     (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false)) ||
      (mx <? mcl_walk P (length P) i 0))%bool).
Proof. intros Hi. rewrite mcl_lens_Z by exact Hi. apply mcl_len_step_eq. Qed.

Section Lens.
Context {Espec : OracleKind}.

Lemma lens_semax DS (F : list Z) (mx : Z) (P lo : list Z) (nn : Z)
    (pc wc hc lc : list val) (shl shf : share) (lenp freqp v_heap v_weight v_parent : val) :
  writable_share shl -> Int.min_signed <= mx <= Int.max_signed ->
  1 <= Zlength F <= 258 -> nn = 2 * Zlength F - 1 ->
  parent_ok P nn -> length P = (length F * 2 + 2)%nat -> pagree 1 nn pc P -> Zlength pc = 516 ->
  length lo = length F -> Zlength lc = Zlength F ->
  semax (mcl_Delta DS)
    (PROP ()
     LOCAL (temp _i (Vint (Int.repr 1)); temp _tooLong (Vint (Int.repr 0));
            temp _nNodes (Vint (Int.repr nn));
            lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
            lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
            temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
     SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
          data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
          data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    lens_loop
    (normal_ret_assert
      (EX lc' : list val,
       PROP (lc' = len_bytes (fst (mcl_lens P mx (length F) (lo, false)));
             lens_ok mx (mcl_lens P mx (length F) (lo, false)) (Zlength F))
       LOCAL (temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (length F) (lo, false))))));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc' lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp))).
Proof.
  intros SH Hmx HA Hnn Hpok HPl Hpag Hpcl Hlo Hlcl.
  assert (HaA : Z.of_nat (length F) = Zlength F) by (symmetry; apply Zlength_correct).
  unfold lens_loop, mcl_Delta. abbreviate_semax.
  forward_loop
    (EX i : Z, EX lc' : list val,
      PROP (1 <= i <= Zlength F + 1; Zlength lc' = Zlength F;
            forall q, 0 <= q < i - 1 ->
              @Znth val Vundef q lc' =
                Vint (Int.zero_ext 8 (Int.repr
                  (mcl_get (fst (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))) q)));
            lens_ok mx (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false)) (i - 1))
      LOCAL (temp _i (Vint (Int.repr i));
             temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))))));
             temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc' lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    continue:
    (EX i : Z, EX lc' : list val,
      PROP (1 <= i <= Zlength F; Zlength lc' = Zlength F;
            forall q, 0 <= q < i ->
              @Znth val Vundef q lc' =
                Vint (Int.zero_ext 8 (Int.repr
                  (mcl_get (fst (mcl_lens P mx (Z.to_nat i) (lo, false))) q)));
            lens_ok mx (mcl_lens P mx (Z.to_nat i) (lo, false)) i)
      LOCAL (temp _i (Vint (Int.repr i));
             temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (Z.to_nat i) (lo, false))))));
             temp _nNodes (Vint (Int.repr nn));
             lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
             lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
             temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
      SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
           data_at Tsh (tarray tint 260) hc v_heap;
           data_at shl (tarray tuchar (Zlength F)) lc' lenp;
           data_at shf (tarray tint (Zlength F)) (ints F) freqp))
    break:
      (EX lc' : list val,
       PROP (lc' = len_bytes (fst (mcl_lens P mx (length F) (lo, false)));
             lens_ok mx (mcl_lens P mx (length F) (lo, false)) (Zlength F))
       LOCAL (temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (length F) (lo, false))))));
              lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
              lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
              temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
       SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
            data_at Tsh (tarray tint 260) hc v_heap;
            data_at shl (tarray tuchar (Zlength F)) lc' lenp;
            data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
  - (* entry *)
    Exists 1 lc. entailer!. intros q' Hq'. lia.
  - (* a pass *)
    Intros i lc'.
    match goal with H : forall q, 0 <= q < i - 1 -> _ |- _ => rename H into Hdone end.
    match goal with H : lens_ok _ _ (i - 1) |- _ => rename H into Hok end.
    forward_if.
    + (* i <= alphaSize *)
      forward. (* j = 0 *)
      forward. (* k = i *)
      forward_loop
        (EX k : Z, EX j : Z, EX m : nat,
          PROP (mcl_walk P (length P) i 0 = mcl_walk P m k j; i <= k <= nn; 0 <= j <= k - i;
                nn - k < Z.of_nat m)
          LOCAL (temp _k (Vint (Int.repr k)); temp _j (Vint (Int.repr j));
                 temp _i (Vint (Int.repr i));
                 temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))))));
                 temp _nNodes (Vint (Int.repr nn));
                 lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
                 lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
                 temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
          SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
               data_at Tsh (tarray tint 260) hc v_heap;
               data_at shl (tarray tuchar (Zlength F)) lc' lenp;
               data_at shf (tarray tint (Zlength F)) (ints F) freqp))
        break:
        (PROP ()
          LOCAL (temp _j (Vint (Int.repr (mcl_walk P (length P) i 0)));
                 temp _i (Vint (Int.repr i));
                 temp _tooLong (Vint (Int.repr (Z.b2z (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))))));
                 temp _nNodes (Vint (Int.repr nn));
                 lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
                 lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
                 temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
          SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
               data_at Tsh (tarray tint 260) hc v_heap;
               data_at shl (tarray tuchar (Zlength F)) lc' lenp;
               data_at shf (tarray tint (Zlength F)) (ints F) freqp)).
      * (* entry *)
        Exists i 0 (length P). entailer!.
      * (* a step of the walk *)
        Intros k j m.
        match goal with H : mcl_walk _ _ i 0 = mcl_walk _ m k j |- _ => rename H into HW end.
        assert (E := Hpag k ltac:(lia)).
        destruct (cpar_cases P nn k Hpok ltac:(lia)) as [[Hp0 Hc] | [Hp Hc]]; rewrite Hc in E.
        -- (* no parent: the root *)
           load E.
           forward_if; [lia|].
           forward.
           destruct m as [|m']; [lia|].
           rewrite walk_stop in HW by exact Hp0. rewrite HW. entailer!.
        -- (* up to the parent *)
           load E.
           forward_if; [|lia].
           load E.
           forward.
           destruct m as [|m']; [lia|].
           rewrite walk_go in HW by lia.
           Exists (mcl_get P k) (j + 1) m'. entailer!.
      * (* len[i-1] = j; tooLong *)
        assert (HJ := walk_bound P nn i Hpok ltac:(lia) ltac:(lia)).
        forward. (* len[i-1] = j *)
        forward_if (temp _tooLong (Vint (Int.repr (Z.b2z
          (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false)) ||
           (mx <? mcl_walk P (length P) i 0))%bool)))).
        -- forward. entailer!.
           destruct (Z.ltb_spec mx (mcl_walk P (length P) i 0)); [|lia].
           rewrite orb_true_r. reflexivity.
        -- forward. entailer!.
           destruct (Z.ltb_spec mx (mcl_walk P (length P) i 0)); [lia|].
           rewrite orb_false_r. reflexivity.
        -- assert (Hlen : length (fst (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false))) = length F)
             by (rewrite mcl_lens_length; exact Hlo).
           assert (F1 : forall q, 0 <= q < i ->
             @Znth val Vundef q
               (upd_Znth (i - 1) lc' (Vint (Int.zero_ext 8 (Int.repr (mcl_walk P (length P) i 0))))) =
             Vint (Int.zero_ext 8 (Int.repr (mcl_get (fst (mcl_lens P mx (Z.to_nat i) (lo, false))) q)))).
           { intros q Hq. rewrite lens_succ by lia. cbn [fst]. destruct (Z.eq_dec q (i - 1)) as [->|Hne].
             - rewrite upd_Znth_same by lia. rewrite mcl_get_set_eq by lia. reflexivity.
             - rewrite upd_Znth_diff by lia. rewrite mcl_get_set_ne by lia. apply Hdone. lia. }
           assert (F2 : lens_ok mx (mcl_lens P mx (Z.to_nat i) (lo, false)) i).
           { rewrite mcl_lens_Z by lia. apply lens_ok_step; [lia | lia | exact Hok]. }
           assert (F3 : snd (mcl_lens P mx (Z.to_nat i) (lo, false)) =
                        (snd (mcl_lens P mx (Z.to_nat (i - 1)) (lo, false)) ||
                         (mx <? mcl_walk P (length P) i 0))%bool)
             by (rewrite lens_succ by lia; reflexivity).
           Exists i (upd_Znth (i - 1) lc' (Vint (Int.zero_ext 8 (Int.repr (mcl_walk P (length P) i 0))))).
           rewrite F3. entailer!.
    + (* i > alphaSize: the loop ends *)
      forward.
      assert (i = Zlength F + 1) by lia. subst i.
      replace (Zlength F + 1 - 1) with (Zlength F) in * by lia.
      replace (Z.to_nat (Zlength F)) with (length F) in * by lia.
      assert (Hlen : length (fst (mcl_lens P mx (length F) (lo, false))) = length F)
        by (rewrite mcl_lens_length; exact Hlo).
      assert (F1 : lc' = len_bytes (fst (mcl_lens P mx (length F) (lo, false)))).
      { unfold len_bytes. apply map_mcl_get.
        - rewrite (Zlength_correct (fst _)), Hlen. lia.
        - rewrite (Zlength_correct (fst _)), Hlen. intros q Hq. apply Hdone. lia. }
      Exists lc'. entailer!.
  - (* i++ *)
    Intros i lc'. forward. Exists (i + 1) lc'.
    replace (i + 1 - 1) with i by lia. entailer!.
  - (* after the loop: its exit is the postcondition *)
    apply ENTAIL_refl.
Qed.

End Lens.
