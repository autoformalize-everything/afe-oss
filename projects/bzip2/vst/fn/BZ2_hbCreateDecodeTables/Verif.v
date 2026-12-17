(** VST proof of [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200) against its funspec
    (Spec.v), about the Clight that clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]).

    Each loop's invariant fixes the arrays to the state of the Rocq copy of the Oracle function
    ([Bzip2Spec.CreateDecodeTables]) at the C's loop variable, as bridge.v names it: [perm_st]
    (huffman.c:180-183), [cnt_st] (186), [sum_st] (188), [lim_st] (191-197), [fix_st] (198-199);
    the clearing loops (185, 190) write the copy's 23 zeros. At the end, bridge.v's
    [create_decode_tables_st] turns these states into the Oracle function
    [create_decode_tables] on the first [alphaSize] lengths, as the funspec states it.

    The function calls nothing, so [Gprog] holds only its own spec (with VST's library). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import CreateDecodeTables.
Require Import Bzip2VST.Fn.BZ2_hbCreateDecodeTables.bridge.
Require Import Bzip2VST.Fn.BZ2_hbCreateDecodeTables.Spec.

Definition Gprog : funspecs := ltac:(with_library prog [BZ2_hbCreateDecodeTables_spec]).

(** * Arrays of ints *)

Lemma Zlength_ints l : Zlength (ints l) = Zlength l.
Proof. unfold ints. rewrite !Zlength_map. reflexivity. Qed.

Lemma Znth_ints l i : 0 <= i < Zlength l -> Znth i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros. unfold ints. rewrite Znth_map by (rewrite Zlength_map; lia).
  rewrite Znth_map by lia. reflexivity.
Qed.

(** The first 23 entries of [limit] and [base] are the copy's; the rest as on entry. *)
Lemma Znth_ints_app l r i :
  0 <= i < Zlength l -> Znth i (ints l ++ r) = Vint (Int.repr (Znth i l)).
Proof. intros. rewrite Znth_app1 by (rewrite Zlength_ints; lia). apply Znth_ints. auto. Qed.

Lemma upd_Znth_ints_app l r i v :
  0 <= i < Zlength l -> upd_Znth i (ints l ++ r) (Vint (Int.repr v)) = ints (upd_Znth i l v) ++ r.
Proof.
  intros. rewrite upd_Znth_app1 by (rewrite Zlength_ints; lia).
  unfold ints. rewrite <- !upd_Znth_map. reflexivity.
Qed.

(** [x << 1] on an [int] (huffman.c:196, 199): Clight's [Int.shl], which wraps; on the values the
    C shifts it is [x * 2]. *)
Lemma shl1_repr x :
  0 <= x <= Int.max_unsigned -> Int.shl (Int.repr x) (Int.repr 1) = Int.repr (x * 2).
Proof.
  intros. unfold Int.shl. rewrite !Int.unsigned_repr by rep_lia.
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

(** * No signed overflow in [<<] (huffman.c:196, 199)

    Clight defines [<<] on [int] as wrapping ([Int.shl]), so VST does not ask for these facts.
    C11 6.5.7p4 does: [E1 << 1] on a signed [E1] is defined only when [E1] is nonnegative and
    [E1 * 2] fits the type. The invariants fix both left operands to values of the copy's
    state; these lemmas bound those values, and the proof below uses them where it turns
    [Int.shl] into [* 2]. *)

(** huffman.c:196, [vec <<= 1] in the pass for length [i]: [vec] is then the value set at
    huffman.c:194, the state's [vec] plus [base[i+1] - base[i]]. *)
Lemma vec_shift_fits L a mn i :
  0 <= a <= Zlength L -> a <= 258 -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= mn <= i -> i <= 21 ->
  0 <= snd (lim_st L a mn i) + (Znth (i + 1) (B_of L a) - Znth i (B_of L a)) /\
  (snd (lim_st L a mn i) + (Znth (i + 1) (B_of L a) - Znth i (B_of L a))) * 2 <= Int.max_signed.
Proof.
  intros Ha Ha' HL Hmn Hi.
  pose proof (lim_st_bounds L a mn i Ha Ha' HL Hmn Hi) as (Hv & Hd & Hvd).
  change (258 * 2 ^ 21) with 541065216 in Hvd. rep_lia.
Qed.

(** huffman.c:199, [(limit[i-1] + 1) << 1] in the pass for length [i]: [limit[i-1] + 1] is half
    the [vec] the loop of huffman.c:193 had when it reached [i] ([lim_of_Znth]). *)
Lemma limit_shift_fits L a mn mx i :
  0 <= a <= Zlength L -> a <= 258 -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= mn -> mn + 1 <= i <= mx -> mx <= 21 ->
  0 <= Znth (i - 1) (lim_of L a mn mx) + 1 /\
  (Znth (i - 1) (lim_of L a mn mx) + 1) * 2 <= Int.max_signed.
Proof.
  intros Ha Ha' HL Hmn Hi Hmx.
  pose proof (lim_of_Znth L a mn mx i Hmn Hi Hmx) as Hlim.
  pose proof (lim_st_bounds L a mn i Ha Ha' HL ltac:(lia) ltac:(lia)) as (Hv & Hd & Hvd).
  change (258 * 2 ^ 21) with 541065216 in Hvd. rep_lia.
Qed.

(** * [perm] *)

(** [perm] holds the copy's first [pp] entries, then its contents on entry. *)
Definition perm_vals (pv : list val) (st : list Z * Z) : list val :=
  ints (sublist 0 (snd st) (fst st)) ++ sublist (snd st) (Zlength pv) pv.

Lemma perm_vals_start pv X : perm_vals pv (X, 0) = pv.
Proof.
  unfold perm_vals. cbn [fst snd]. rewrite sublist_nil.
  rewrite sublist_same by lia. reflexivity.
Qed.

(** [perm[pp] = j; pp++]. *)
Lemma perm_vals_hit pv st j :
  0 <= snd st < Zlength (fst st) -> snd st < Zlength pv ->
  perm_vals pv (upd_Znth (snd st) (fst st) j, snd st + 1) =
    upd_Znth (snd st) (perm_vals pv st) (Vint (Int.repr j)).
Proof.
  destruct st as [X pp]. intros. unfold perm_vals, ints. cbn [fst snd] in *. list_solve.
Qed.

(** * The proof *)

(** The end of the function: its stack frame is empty (no addressed locals), so the
    postcondition with the frame, [fun rho => Q rho * emp], is [Q]. Round 0's
    [drop_empty_frame] (fn/BZ2_hbAssignCodes/Verif.v) does this for a postcondition with an
    [EX]; this one has none. *)
Lemma drop_empty_frame (P Q : environ -> mpred) : P |-- Q -> P |-- (fun rho => Q rho * emp).
Proof. intros HPQ rho. rewrite sepcon_emp. apply HPQ. Qed.

(** The states stay folded, and so does the Oracle function in the postcondition, until
    [create_decode_tables_st] rewrites it at the end. *)
Opaque perm_st cnt_st sum_st B_of lim_st lim_of fix_st create_decode_tables.

Lemma body_BZ2_hbCreateDecodeTables :
  semax_body Vprog Gprog f_BZ2_hbCreateDecodeTables BZ2_hbCreateDecodeTables_spec.
Proof.
start_function.
assert (HL : Forall (fun x => 0 <= x <= 21) (sublist 0 a L)).
{ rewrite Forall_forall in *. intros x Hx. split; [|auto].
  match goal with H : forall x, In x L -> _ |- _ => apply H end.
  apply sublist_In in Hx. exact Hx. }
assert (Ha : 0 <= a <= Zlength L) by lia.
forward. (* pp = 0 *)
(* huffman.c:181-183: perm *)
forward_loop
  (EX i : Z,
    PROP (mn <= i <= Z.max mn (mx + 1))
    LOCAL (temp _pp (Vint (Int.repr (snd (perm_st L a mn i 0)))); temp _i (Vint (Int.repr i));
           temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
           temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
           temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
         data_at sh (tarray tint (Zlength bv)) bv basep;
         data_at sh (tarray tint (Zlength pv)) (perm_vals pv (perm_st L a mn i 0)) permp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  continue:
  (EX i : Z,
    PROP (mn <= i <= mx)
    LOCAL (temp _pp (Vint (Int.repr (snd (perm_st L a mn (i + 1) 0))));
           temp _i (Vint (Int.repr i));
           temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
           temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
           temp _alphaSize (Vint (Int.repr a)))
    SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
         data_at sh (tarray tint (Zlength bv)) bv basep;
         data_at sh (tarray tint (Zlength pv)) (perm_vals pv (perm_st L a mn (i + 1) 0)) permp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
  break:
  (PROP ()
   LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
          temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
          temp _alphaSize (Vint (Int.repr a)))
   SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
        data_at sh (tarray tint (Zlength bv)) bv basep;
        data_at sh (tarray tint (Zlength pv)) (perm_vals pv (perm_st L a mn (mx + 1) 0)) permp;
        data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
- (* entry: i = minLen *)
  forward.
  Exists mn. rewrite perm_st_start, perm_vals_start. entailer!.
- (* outer body *)
  Intros i.
  forward_if.
  + (* i <= maxLen *)
    forward_for_simple_bound a
      (EX j : Z,
        PROP ()
        LOCAL (temp _pp (Vint (Int.repr (snd (perm_st L a mn i j))));
               temp _i (Vint (Int.repr i));
               temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
               temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
               temp _alphaSize (Vint (Int.repr a)))
        SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
             data_at sh (tarray tint (Zlength bv)) bv basep;
             data_at sh (tarray tint (Zlength pv)) (perm_vals pv (perm_st L a mn i j)) permp;
             data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
    * (* inner entry *)
      entailer!.
    * (* inner body *)
      rename i0 into j.
      assert (HLj : 0 <= Znth j L <= Byte.max_unsigned)
        by (apply (sublist.Forall_Znth (fun x => 0 <= x <= Byte.max_unsigned) L j);
            [lia | assumption]).
      forward. (* t'10 = length[j] *)
      { entailer!. rewrite Znth_ints by lia. simpl. rewrite Int.unsigned_repr; rep_lia. }
      rewrite Znth_ints by lia.
      pose proof (perm_st_pp_bounds L a mn i j Ha ltac:(lia) ltac:(lia)) as Hpp.
      forward_if
        (PROP ()
         LOCAL (temp _pp (Vint (Int.repr (snd (perm_st L a mn i (j + 1)))));
                temp _j (Vint (Int.repr j)); temp _i (Vint (Int.repr i));
                temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
                temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
                temp _alphaSize (Vint (Int.repr a)))
         SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
              data_at sh (tarray tint (Zlength bv)) bv basep;
              data_at sh (tarray tint (Zlength pv)) (perm_vals pv (perm_st L a mn i (j + 1))) permp;
              data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
      -- (* length[j] == i: perm[pp] = j; pp++ *)
         match goal with H : Znth j L = i |- _ => rename H into Hji end.
         pose proof (perm_st_pp_hit L a mn i j Ha ltac:(lia) ltac:(lia) Hji) as Hhit.
         forward. (* perm[pp] = j *)
         forward. (* pp++ *)
         rewrite (perm_st_step L a mn i j) by lia. rewrite Hji, Z.eqb_refl.
         rewrite perm_vals_hit by (rewrite ?Zlength_perm_st; lia).
         entailer!.
      -- (* length[j] != i *)
         forward.
         match goal with H : Znth j L <> i |- _ => rename H into Hji end.
         rewrite (perm_st_step L a mn i j) by lia. rewrite (proj2 (Z.eqb_neq _ _) Hji).
         entailer!.
      -- entailer!.
    * (* end of the pass for length i *)
      Exists i. rewrite perm_st_next by lia. entailer!.
  + (* i > maxLen: break *)
    forward.
    rewrite (perm_st_exit L a mn mx i) by lia. entailer!.
- (* i++ *)
  Intros i. forward. Exists (i + 1). entailer!.
- (* after the loop *)
  remember (perm_vals pv (perm_st L a mn (mx + 1) 0)) as PV eqn:HPV.
  (* huffman.c:185: base[i] = 0 *)
  forward_for_simple_bound 23
    (EX k : Z,
      PROP ()
      LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
           data_at sh (tarray tint (Zlength bv))
             (Zrepeat (Vint (Int.repr 0)) k ++ sublist k (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
  { replace (Zrepeat (Vint (Int.repr 0)) 0 ++ sublist 0 (Zlength bv) bv) with bv
      by (rewrite sublist_same by lia; reflexivity).
    entailer!. }
  { forward. entailer!. list_solve. }
  (* huffman.c:186: base[length[i]+1]++ *)
  forward_for_simple_bound a
    (EX k : Z,
      PROP ()
      LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
           data_at sh (tarray tint (Zlength bv))
             (ints (cnt_st L a k) ++ sublist 23 (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
  { rewrite cnt_st_0, zeros23.
    replace (ints (Zrepeat 0 23)) with (Zrepeat (Vint (Int.repr 0)) 23) by reflexivity.
    entailer!. }
  { assert (HLi : 0 <= Znth i L <= 21)
      by (apply (Forall_sublist_Znth L a i (fun x => 0 <= x <= 21) HL); lia).
    assert (Hk : 0 <= Znth i L + 1 < 23) by lia.
    pose proof (cnt_st_bounds L a i (Znth i L + 1) ltac:(lia) ltac:(lia) HL Hk) as Hc.
    pose proof (Zlength_cnt_st L a i) as Hlen.
    forward. (* t'7 = length[i] *)
    { entailer!. rewrite Znth_ints by lia. simpl. rewrite Int.unsigned_repr; rep_lia. }
    forward. (* t'8 = length[i] *)
    rewrite Znth_ints by lia.
    forward. (* t'9 = base[t'8 + 1] *)
    { entailer!. rewrite Znth_ints_app by lia. exact I. }
    rewrite Znth_ints_app by lia.
    forward. (* base[t'7 + 1] = t'9 + 1 *)
    rewrite (cnt_st_succ L a i) by lia.
    rewrite <- upd_Znth_ints_app by lia.
    entailer!. }
  (* huffman.c:188: base[i] += base[i-1] *)
  forward_for_simple_bound 23
    (EX k : Z,
      PROP ()
      LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
           data_at sh (tarray tint (Zlength bv))
             (ints (sum_st L a k) ++ sublist 23 (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
  { rewrite sum_st_1. entailer!. }
  { pose proof (Zlength_sum_st L a i) as Hlen.
    pose proof (sum_st_bounds L a i i ltac:(lia) Ha HL ltac:(lia)) as Hi.
    pose proof (sum_st_bounds L a i (i - 1) ltac:(lia) Ha HL ltac:(lia)) as Hi1.
    forward. (* t'5 = base[i] *)
    { entailer!. rewrite Znth_ints_app by lia. exact I. }
    rewrite Znth_ints_app by lia.
    forward. (* t'6 = base[i - 1] *)
    { entailer!. rewrite Znth_ints_app by lia. exact I. }
    rewrite Znth_ints_app by lia.
    forward. (* base[i] = t'5 + t'6 *)
    rewrite (sum_st_succ L a i) by lia.
    rewrite <- upd_Znth_ints_app by lia.
    entailer!. }
  (* huffman.c:190: limit[i] = 0 *)
  forward_for_simple_bound 23
    (EX k : Z,
      PROP ()
      LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv))
             (Zrepeat (Vint (Int.repr 0)) k ++ sublist k (Zlength lv) lv) limp;
           data_at sh (tarray tint (Zlength bv))
             (ints (B_of L a) ++ sublist 23 (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
  { replace (Zrepeat (Vint (Int.repr 0)) 0 ++ sublist 0 (Zlength lv) lv) with lv
      by (rewrite sublist_same by lia; reflexivity).
    rewrite B_of_def. entailer!. }
  { forward. entailer!. list_solve. }
  forward. (* vec = 0 *)
  (* huffman.c:193-197: limit *)
  forward_loop
    (EX k : Z,
      PROP (mn <= k <= Z.max mn (mx + 1))
      LOCAL (temp _vec (Vint (Int.repr (snd (lim_st L a mn k)))); temp _i (Vint (Int.repr k));
             temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv))
             (ints (fst (lim_st L a mn k)) ++ sublist 23 (Zlength lv) lv) limp;
           data_at sh (tarray tint (Zlength bv))
             (ints (B_of L a) ++ sublist 23 (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
    continue:
    (EX k : Z,
      PROP (mn <= k <= mx)
      LOCAL (temp _vec (Vint (Int.repr (snd (lim_st L a mn (k + 1)))));
             temp _i (Vint (Int.repr k));
             temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
             temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
             temp _alphaSize (Vint (Int.repr a)))
      SEP (data_at sh (tarray tint (Zlength lv))
             (ints (fst (lim_st L a mn (k + 1))) ++ sublist 23 (Zlength lv) lv) limp;
           data_at sh (tarray tint (Zlength bv))
             (ints (B_of L a) ++ sublist 23 (Zlength bv) bv) basep;
           data_at sh (tarray tint (Zlength pv)) PV permp;
           data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
    break:
    (PROP ()
     LOCAL (temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
            temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
            temp _alphaSize (Vint (Int.repr a)))
     SEP (data_at sh (tarray tint (Zlength lv))
            (ints (lim_of L a mn mx) ++ sublist 23 (Zlength lv) lv) limp;
          data_at sh (tarray tint (Zlength bv))
            (ints (B_of L a) ++ sublist 23 (Zlength bv) bv) basep;
          data_at sh (tarray tint (Zlength pv)) PV permp;
          data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
  -- (* entry: i = minLen *)
    forward. Exists mn. rewrite lim_st_start, zeros23.
    replace (ints (Zrepeat 0 23)) with (Zrepeat (Vint (Int.repr 0)) 23) by reflexivity.
    entailer!.
  -- (* body *)
    Intros k.
    forward_if.
    ++ (* k <= maxLen *)
      pose proof (lim_st_bounds L a mn k Ha ltac:(lia) HL ltac:(lia) ltac:(lia)) as (Hv & Hd & Hvd).
      pose proof (vec_shift_fits L a mn k Ha ltac:(lia) HL ltac:(lia) ltac:(lia)) as [Hsh0 Hsh1].
      pose proof (Zlength_lim_st L a mn k) as Hlen.
      pose proof (Zlength_B_of L a) as HlenB.
      pose proof (B_of_bounds L a k Ha HL ltac:(lia)) as HBk.
      pose proof (B_of_bounds L a (k + 1) Ha HL ltac:(lia)) as HBk1.
      forward. (* t'3 = base[k + 1] *)
      { entailer!. rewrite Znth_ints_app by lia. exact I. }
      rewrite Znth_ints_app by lia.
      forward. (* t'4 = base[k] *)
      { entailer!. rewrite Znth_ints_app by lia. exact I. }
      rewrite Znth_ints_app by lia.
      forward. (* vec = vec + (t'3 - t'4) *)
      forward. (* limit[k] = vec - 1 *)
      forward. (* vec = vec << 1 *)
      Exists k.
      rewrite (lim_st_succ L a mn k) by lia. cbn [fst snd].
      rewrite sub_repr, add_repr, sub_repr.
      rewrite shl1_repr by rep_lia. (* by vec_shift_fits (Hsh0, Hsh1): the shift is * 2 *)
      rewrite <- upd_Znth_ints_app by lia.
      entailer!.
    ++ (* k > maxLen: break *)
      forward.
      rewrite lim_of_def, <- (lim_st_exit L a mn mx k) by lia. entailer!.
  -- (* i++ *)
    Intros k. forward. Exists (k + 1). entailer!.
  -- (* huffman.c:198-199: the fix-up of base *)
    forward_loop
      (EX k : Z,
        PROP (mn + 1 <= k <= Z.max (mn + 1) (mx + 1))
        LOCAL (temp _i (Vint (Int.repr k));
               temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
               temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
               temp _alphaSize (Vint (Int.repr a)))
        SEP (data_at sh (tarray tint (Zlength lv))
               (ints (lim_of L a mn mx) ++ sublist 23 (Zlength lv) lv) limp;
             data_at sh (tarray tint (Zlength bv))
               (ints (fix_st L a mn mx k) ++ sublist 23 (Zlength bv) bv) basep;
             data_at sh (tarray tint (Zlength pv)) PV permp;
             data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
      continue:
      (EX k : Z,
        PROP (mn + 1 <= k <= mx)
        LOCAL (temp _i (Vint (Int.repr k));
               temp _limit limp; temp _base basep; temp _perm permp; temp _length lp;
               temp _minLen (Vint (Int.repr mn)); temp _maxLen (Vint (Int.repr mx));
               temp _alphaSize (Vint (Int.repr a)))
        SEP (data_at sh (tarray tint (Zlength lv))
               (ints (lim_of L a mn mx) ++ sublist 23 (Zlength lv) lv) limp;
             data_at sh (tarray tint (Zlength bv))
               (ints (fix_st L a mn mx (k + 1)) ++ sublist 23 (Zlength bv) bv) basep;
             data_at sh (tarray tint (Zlength pv)) PV permp;
             data_at shl (tarray tuchar (Zlength L)) (ints L) lp))
      break:
      (PROP ()
       LOCAL ()
       SEP (data_at sh (tarray tint (Zlength lv))
              (ints (lim_of L a mn mx) ++ sublist 23 (Zlength lv) lv) limp;
            data_at sh (tarray tint (Zlength bv))
              (ints (fix_st L a mn mx (mx + 1)) ++ sublist 23 (Zlength bv) bv) basep;
            data_at sh (tarray tint (Zlength pv)) PV permp;
            data_at shl (tarray tuchar (Zlength L)) (ints L) lp)).
    ** (* entry: i = minLen + 1 *)
      forward. Exists (mn + 1). rewrite fix_st_start. entailer!.
    ** (* body *)
      Intros k.
      forward_if.
      +++ (* k <= maxLen *)
        pose proof (limit_shift_fits L a mn mx k Ha ltac:(lia) HL ltac:(lia) ltac:(lia) ltac:(lia))
          as [Hsh0 Hsh1].
        pose proof (fix_st_Znth_here L a mn mx k ltac:(lia) ltac:(lia)) as Hfk.
        pose proof (B_of_bounds L a k Ha HL ltac:(lia)) as HBk.
        pose proof (Zlength_lim_of L a mn mx) as Hlen.
        pose proof (Zlength_fix_st L a mn mx k) as HlenF.
        forward. (* t'1 = limit[k - 1] *)
        { entailer!. rewrite Znth_ints_app by lia. exact I. }
        rewrite Znth_ints_app by lia.
        forward. (* t'2 = base[k] *)
        { entailer!. rewrite Znth_ints_app by lia. exact I. }
        rewrite Znth_ints_app by lia.
        forward. (* base[k] = ((t'1 + 1) << 1) - t'2 *)
        { (* no overflow in the subtraction; limit_shift_fits: the shift is * 2 *)
          entailer!. rewrite shl1_repr by rep_lia. rewrite Int.signed_repr by rep_lia. rep_lia. }
        Exists k.
        rewrite (fix_st_succ L a mn mx k) by lia.
        rewrite add_repr.
        rewrite shl1_repr by rep_lia. (* by limit_shift_fits (Hsh0, Hsh1) *)
        rewrite sub_repr.
        rewrite <- upd_Znth_ints_app by lia.
        entailer!.
      +++ (* k > maxLen: break *)
        forward.
        rewrite (fix_st_exit L a mn mx k) by lia. entailer!.
    ** (* i++ *)
      Intros k. forward. Exists (k + 1). entailer!.
    ** (* after the loop: the function returns, with the Oracle's tables in the arrays *)
      subst PV.
      unfold abbreviate in POSTCONDITION. subst POSTCONDITION.
      simpl RA_normal. unfold stackframe_of. simpl fn_vars. simpl fold_right.
      rewrite (create_decode_tables_st L a mn mx Ha). cbn [dt_limit dt_base dt_perm].
      replace (n_coded L a mn mx) with (snd (perm_st L a mn (mx + 1) 0))
        by (rewrite perm_st_final_pp by lia; reflexivity).
      apply drop_empty_frame.
      unfold perm_vals. entailer!.
Qed.
