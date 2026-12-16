(** VST proof of [mainGtU] (upstream/blocksort.c:345-469) against its funspec (Spec.v), about
    the Clight that clightgen makes of blocksort.c ([Bzip2VST.Clight.blocksort], [f_mainGtU]).

    The postcondition is the Rocq copy of the Oracle function, [main_gt]
    ([Bzip2Spec.Gt.main_gt]). The proof carries the equation
    "[main_gt] of the arguments = what is left of it from the C's current variables", in the
    terms bridge.v names:
    - through the twelve comparisons (blocksort.c:359-406), the hypothesis [Hst] says
      [main_gt B Q n i1 i2 budget = mgt_rest12 B Q n m (i1 + t) (i2 + t) budget], with [m]
      comparisons left after [t = 12 - m] (the C's [i1] and [i2] are [i1 + t] and [i2 + t]);
    - at the head of the do-while loop (blocksort.c:410), the invariant says
      [main_gt B Q n i1 i2 budget = mgt_loop B Q n i j k bc], for the C's [i1 = i], [i2 = j],
      [k] and [*budget = bc]; through the eight comparisons of a round (blocksort.c:411-458),
      [Hst] says [... = mgt_rest8 B Q n m (i + t) (j + t) k bc];
    - after [( *budget)--] (blocksort.c:464), before the test [k >= 0] (466), the [continue:]
      assertion says [... = if k < 0 then (false, bc) else mgt_loop B Q n i j k bc]; the
      [break:] assertion, that the result is [false] and [*budget] holds the copy's budget.
    Each [return (c1 > c2)] and [return (s1 > s2)] returns [main_gt]'s first component
    (bridge.v's [mgt_rest12_ne], [mgt_rest8_ne_block], [mgt_rest8_ne_quadrant]), and
    [return False] (blocksort.c:468) the [false] of the [break:] assertion.

    VST's checks along the way (each [forward]): every read [block[i1]], [block[i2]],
    [quadrant[i1]], [quadrant[i2]] is in its array, [0 <= place < nblock + 34] (the places
    are at most [i1 + 11 <= nblock + 25] in the twelve comparisons, and at most
    [nblock + 33] in a round, which starts at a place of at most [nblock + 26], Gt.v's
    [mgt_wrap_range]); every read is of an initialized value of its type ([tc_val_uchar_ints],
    [tc_val_ushort_ints]); [k -= 8] (blocksort.c:463) and [( *budget) - 1] (464) do not
    overflow an [int]: [k] stays in [-8 .. nblock + 8], and [*budget] stays at least
    [Int.min_signed + (k + 8) / 8], which the precondition on [budget] gives at the start
    ([k = nblock + 8]). [i1++], [i2++] (unsigned) never wrap: the places stay in
    [0 .. nblock + 34]. [k = nblock + 8] (408) is an unsigned sum stored in an [int]; with
    [nblock + 8 <= Int.max_signed] it is the number [nblock + 8].

    [mainGtU] calls nothing (its Clight has no [Scall]; the [AssertD] of blocksort.c:358 is
    empty without [BZ_DEBUG], bzlib_private.h:70), so [Gprog] holds only its own spec (with
    VST's library). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.blocksort_env.
From Bzip2Spec Require Import Gt.
Require Import Bzip2VST.Fn.mainGtU.Spec.
Require Import Bzip2VST.Fn.mainGtU.bridge.

Definition Gprog : funspecs := ltac:(with_library prog [mainGtU_spec]).

(** * The arrays' entries *)

(** A load from [data_at sh (tarray t N) (ints l) p] gives [Znth i (ints l)], with VST's
    default for [val] as written in the goal. *)
Lemma Znth_ints d l i : 0 <= i < Zlength l -> @Znth val d i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros Hi. unfold ints, Znth. destruct (Z_lt_dec i 0); [lia|].
  rewrite (nth_indep _ d (Vint (Int.repr 0)))
    by (rewrite !length_map; rewrite Zlength_correct in Hi; lia).
  rewrite map_map. rewrite (map_nth (fun x => Vint (Int.repr x)) l 0). reflexivity.
Qed.

Lemma Znth_range lo hi l i :
  Forall (fun x => lo <= x <= hi) l -> 0 <= i < Zlength l -> lo <= Znth i l <= hi.
Proof. intros HF Hi. exact (proj1 (Forall_Znth _ _) HF i Hi). Qed.

(** The values loaded are initialized values of the element type: an [unsigned char] of the
    block, an [unsigned short] of the quadrant. *)
Lemma tc_val_uchar_ints d l i :
  Forall (fun x => 0 <= x <= Byte.max_unsigned) l -> 0 <= i < Zlength l ->
  tc_val tuchar (@Znth val d i (ints l)).
Proof.
  intros HF Hi. rewrite Znth_ints by lia.
  pose proof (Znth_range _ _ l i HF Hi).
  simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma tc_val_ushort_ints d l i :
  Forall (fun x => 0 <= x <= 65535) l -> 0 <= i < Zlength l ->
  tc_val tushort (@Znth val d i (ints l)).
Proof.
  intros HF Hi. rewrite Znth_ints by lia.
  pose proof (Znth_range _ _ l i HF Hi).
  simpl. change (two_power_pos 16) with 65536. rewrite Int.unsigned_repr by rep_lia. lia.
Qed.

(** The casts [c1 = (UChar) t] and [s1 = (UInt16) t] that clightgen's [-normalize] puts after
    each load leave the values unchanged. *)
Lemma zero_ext_8 x : 0 <= x <= Byte.max_unsigned -> Int.zero_ext 8 (Int.repr x) = Int.repr x.
Proof.
  intros. change Byte.max_unsigned with 255 in *. apply zero_ext_inrange.
  change (two_p 8) with 256. rewrite Int.unsigned_repr by rep_lia. lia.
Qed.

Lemma zero_ext_16 x : 0 <= x <= 65535 -> Int.zero_ext 16 (Int.repr x) = Int.repr x.
Proof.
  intros. apply zero_ext_inrange.
  change (two_p 16) with 65536. rewrite Int.unsigned_repr by rep_lia. lia.
Qed.

(** [return (c1 > c2)] and [return (s1 > s2)]: the [int] comparison, cast to the return type
    [Bool] ([unsigned char]), is [Val.of_bool] of the copy's [x >? y]. *)
Lemma ret_gt x y :
  Int.min_signed <= x <= Int.max_signed -> Int.min_signed <= y <= Int.max_signed ->
  Vint (Int.zero_ext 8 (Int.repr (Z.b2z (Int.lt (Int.repr y) (Int.repr x))))) =
    Val.of_bool (Z.gtb x y).
Proof.
  intros. unfold Int.lt. rewrite !Int.signed_repr by lia.
  destruct (zlt y x); destruct (Z.gtb_spec x y); try lia; reflexivity.
Qed.

(** The side condition of a load, that the value is of its type, is a fact about no
    variable: it holds in any state. *)
Lemma entail_local_prop {cs : compspecs} (Delta : tycontext) (P : environ -> mpred) (Q : Prop) :
  Q -> ENTAIL Delta, P |-- local (liftx Q).
Proof. intros HQ rho. unfold local, lift1, liftx. simpl. apply prop_right. exact HQ. Qed.

(** [k / 8] before and after [k -= 8]: [(k + 8) / 8 = k / 8 + 1]. *)
Lemma div8_succ k : (k + 8) / 8 = k / 8 + 1.
Proof. rewrite <- (Z.div_add k 1 8) by lia. f_equal. Qed.

(** * One comparison *)

(** [t = block[i]; c = (UChar) t;] (one C read, two Clight statements). *)
Ltac load_byte :=
  forward; [ apply entail_local_prop; apply tc_val_uchar_ints; auto; lia | ];
  rewrite Znth_ints by lia;
  forward;
  rewrite zero_ext_8 by (apply Znth_range; auto; lia).

(** [t = quadrant[i]; s = (UInt16) t;] *)
Ltac load_ushort :=
  forward; [ apply entail_local_prop; apply tc_val_ushort_ints; auto; lia | ];
  rewrite Znth_ints by lia;
  forward;
  rewrite zero_ext_16 by (apply Znth_range; auto; lia).

(** The places as [x + t] with [t] a numeral: [x + t + 1] becomes [x + (t + 1)] everywhere. *)
Ltac norm_place x :=
  lazymatch goal with
  | |- context [x + ?t + 1] =>
      let t' := eval vm_compute in (t + 1) in
      let E := fresh "E" in
      assert (E : x + t + 1 = x + t') by lia; rewrite !E in *; clear E
  | |- _ => idtac
  end.

(** The [else] of [if (c1 != c2)] (or [s1 != s2]): [Int.repr x = Int.repr y] on two entries
    of the array [HR] bounds is [x = y]. *)
Ltac repr_eq_entries HR i j :=
  match goal with H : Int.repr _ = Int.repr _ |- _ =>
    apply repr_inj_unsigned in H;
    [ | pose proof (Znth_range _ _ _ i HR ltac:(lia)); rep_lia
      | pose proof (Znth_range _ _ _ j HR ltac:(lia)); rep_lia ]
  end.

(** The end of a [return (x > y)] on the entries [i] and [j] of the array [HR] bounds, once
    [main_gt] is rewritten to [(x >? y, budget)]. *)
Ltac return_gt HR i j :=
  cbn [fst snd];
  rewrite ret_gt by (pose proof (Znth_range _ _ _ i HR ltac:(lia));
                     pose proof (Znth_range _ _ _ j HR ltac:(lia)); rep_lia);
  entailer!.

Ltac clear_entry_eqs := repeat match goal with H : Znth _ _ = Znth _ _ |- _ => clear H end.

(** One of the twelve comparisons from the bases [a] and [b] (blocksort.c:360-362 and the
    eleven like it): [c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);
    i1++; i2++;]. [Hst] says [main_gt ... = mgt_rest12 B Q n (S m) i j budget] before, and
    [mgt_rest12 B Q n m (i + 1) (j + 1) budget] after. *)
Ltac cmp12_step a b HB Hst :=
  match goal with |- context [temp _i1 (Vint (Int.repr ?i))] =>
  match goal with |- context [temp _i2 (Vint (Int.repr ?j))] =>
  load_byte; load_byte;
  forward_if;
  [ (* c1 != c2 *)
    forward;
    rewrite Hst, mgt_rest12_ne by (try lia; intro; congruence);
    return_gt HB i j
  | (* c1 == c2 *)
    forward; forward;
    repr_eq_entries HB i j;
    rewrite mgt_rest12_eq in Hst by (try lia; assumption);
    clear_entry_eqs;
    rewrite !add_repr;
    deadvars!;
    norm_place a; norm_place b ]
  end end.

(** One of the eight comparisons of a round from the bases [a] and [b] (blocksort.c:412-416
    and the seven like it): [c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);
    s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2) return (s1 > s2); i1++; i2++;].
    [Hst] says [main_gt ... = mgt_rest8 B Q n (S m) i j k bc] before, and
    [mgt_rest8 B Q n m (i + 1) (j + 1) k bc] after. *)
Ltac cmp8_step a b HB HQ Hst :=
  match goal with |- context [temp _i1 (Vint (Int.repr ?i))] =>
  match goal with |- context [temp _i2 (Vint (Int.repr ?j))] =>
  load_byte; load_byte;
  forward_if;
  [ (* c1 != c2 *)
    forward;
    rewrite Hst, mgt_rest8_ne_block by (try lia; intro; congruence);
    return_gt HB i j
  | (* c1 == c2 *)
    repr_eq_entries HB i j;
    load_ushort; load_ushort;
    forward_if;
    [ (* s1 != s2 *)
      forward;
      rewrite Hst, mgt_rest8_ne_quadrant by (try lia; try assumption; intro; congruence);
      return_gt HQ i j
    | (* s1 == s2 *)
      forward; forward;
      repr_eq_entries HQ i j;
      rewrite mgt_rest8_eq in Hst by (try lia; assumption);
      clear_entry_eqs;
      rewrite !add_repr;
      deadvars!;
      norm_place a; norm_place b ] ]
  end end.

(** * The proof *)

Lemma body_mainGtU : semax_body Vprog Gprog f_mainGtU mainGtU_spec.
Proof.
start_function.
rename H5 into HB, H6 into HQ.
assert (Hst : main_gt B Q n i1 i2 budget = mgt_rest12 B Q n 12 i1 i2 budget)
  by apply main_gt_rest12.
(* blocksort.c:359-406: the twelve comparisons *)
do 12 cmp12_step i1 i2 HB Hst.
rewrite mgt_rest12_0 in Hst.
forward. (* k = nblock + 8, blocksort.c:408 *)
rewrite add_repr.
(* blocksort.c:410-466: do { ... } while (k >= 0); *)
forward_loop
  (EX i : Z, EX j : Z, EX k : Z, EX bc : Z,
    PROP (0 <= i <= n + 26; 0 <= j <= n + 26; 0 <= k <= n + 8;
          Int.min_signed + (k + 8) / 8 <= bc <= Int.max_signed;
          main_gt B Q n i1 i2 budget = mgt_loop B Q n i j k bc)
    LOCAL (temp _i1 (Vint (Int.repr i)); temp _i2 (Vint (Int.repr j));
           temp _k (Vint (Int.repr k)); temp _block bp; temp _quadrant qp;
           temp _nblock (Vint (Int.repr n)); temp _budget gp)
    SEP (data_at shb (tarray tuchar (n + 34)) (ints B) bp;
         data_at shq (tarray tushort (n + 34)) (ints Q) qp;
         data_at shg tint (Vint (Int.repr bc)) gp))
  continue:
  (EX i : Z, EX j : Z, EX k : Z, EX bc : Z,
    PROP (0 <= i <= n + 26; 0 <= j <= n + 26; -8 <= k <= n;
          Int.min_signed + (k + 8) / 8 <= bc <= Int.max_signed;
          main_gt B Q n i1 i2 budget =
            if Z_lt_dec k 0 then (false, bc) else mgt_loop B Q n i j k bc)
    LOCAL (temp _i1 (Vint (Int.repr i)); temp _i2 (Vint (Int.repr j));
           temp _k (Vint (Int.repr k)); temp _block bp; temp _quadrant qp;
           temp _nblock (Vint (Int.repr n)); temp _budget gp)
    SEP (data_at shb (tarray tuchar (n + 34)) (ints B) bp;
         data_at shq (tarray tushort (n + 34)) (ints Q) qp;
         data_at shg tint (Vint (Int.repr bc)) gp))
  break:
  (PROP (fst (main_gt B Q n i1 i2 budget) = false)
   LOCAL (temp _block bp; temp _quadrant qp; temp _nblock (Vint (Int.repr n));
          temp _budget gp)
   SEP (data_at shb (tarray tuchar (n + 34)) (ints B) bp;
        data_at shq (tarray tushort (n + 34)) (ints Q) qp;
        data_at shg tint (Vint (Int.repr (snd (main_gt B Q n i1 i2 budget)))) gp)).
- (* entry: i1 + 12, i2 + 12, k = nblock + 8, the budget as passed *)
  Exists (i1 + 12) (i2 + 12) (n + 8) budget.
  assert (Hd : (n + 8 + 8) / 8 = n / 8 + 2) by (rewrite div8_succ, div8_succ; lia).
  entailer!.
- (* a round: blocksort.c:411-464 *)
  clear Hst.
  Intros i j k bc.
  match goal with H : main_gt _ _ _ _ _ _ = mgt_loop _ _ _ _ _ _ _ |- _ =>
    rename H into Hst end.
  rewrite mgt_loop_rest8 in Hst.
  do 8 cmp8_step i j HB HQ Hst.
  rewrite mgt_rest8_0 in Hst.
  (* blocksort.c:460-461 *)
  forward_if (temp _i1 (Vint (Int.repr (mgt_wrap n (i + 8))))).
  { forward. rewrite (mgt_wrap_ge n (i + 8)) by lia. entailer!. }
  { forward. rewrite (mgt_wrap_lt n (i + 8)) by lia. entailer!. }
  forward_if (temp _i2 (Vint (Int.repr (mgt_wrap n (j + 8))))).
  { forward. rewrite (mgt_wrap_ge n (j + 8)) by lia. entailer!. }
  { forward. rewrite (mgt_wrap_lt n (j + 8)) by lia. entailer!. }
  (* blocksort.c:463-464: k -= 8 and ( *budget)--, which need k - 8 and bc - 1 to fit an
     int: bc >= Int.min_signed + k / 8 + 1 *)
  pose proof (div8_succ k) as Hk8.
  assert (0 <= k / 8) by (apply Z.div_pos; lia).
  forward. (* k -= 8 *)
  forward. (* t'1 = *budget *)
  forward. (* *budget = t'1 - 1 *)
  Exists (mgt_wrap n (i + 8)) (mgt_wrap n (j + 8)) (k - 8) (bc - 1).
  pose proof (mgt_wrap_range n i ltac:(lia) ltac:(lia)).
  pose proof (mgt_wrap_range n j ltac:(lia) ltac:(lia)).
  replace (k - 8 + 8) with k by lia.
  entailer!.
- (* the test, blocksort.c:466 *)
  clear Hst.
  Intros i j k bc.
  match goal with H : main_gt _ _ _ _ _ _ = (if Z_lt_dec _ _ then _ else _) |- _ =>
    rename H into Hst end.
  forward_if.
  + (* k >= 0: another round *)
    forward.
    destruct (Z_lt_dec k 0); [lia|].
    Exists i j k bc.
    entailer!.
  + (* k < 0: the loop ends with "not greater" *)
    forward.
    destruct (Z_lt_dec k 0); [|lia].
    rewrite Hst.
    entailer!.
- (* return False, blocksort.c:468 *)
  clear Hst.
  forward.
  match goal with H : fst (main_gt _ _ _ _ _ _) = false |- _ => rewrite H end.
  entailer!.
Qed.
