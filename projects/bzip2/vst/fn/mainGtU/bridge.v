(** The Rocq copy [Bzip2Spec.Gt] (rocqspec/theories/Gt.v) in the terms the VST proof of
    [mainGtU] (Verif.v) works with: VST's [Znth] for the copy's reads [mgt_get], [Z.gtb] and
    [Z_lt_dec] for its [bool_decide]s, and one lemma per C comparison. Kept in its own file, as
    round 0's fn/BZ2_hbAssignCodes/bridge.v is, so that the std++ notations are never imported
    next to VST's separation-logic notations (both define [!!]). Nothing here is about C.

    The C variables' values in the middle of [mainGtU] are named by what is left of
    [main_gt] from them (as round 0's [ac_before] names the state by the C's [n]):
    - [mgt_rest12 B Q n m i j budget]: [m] of the twelve comparisons still to do
      (blocksort.c:360-406), from [i1 = i] and [i2 = j], and then the loop;
    - [mgt_rest8 B Q n m i j k budget]: [m] of the eight comparisons of a round still to do
      (blocksort.c:412-458), from [i1 = i] and [i2 = j], and then the end of the round
      (blocksort.c:460-466) with [k] and [*budget = budget] as they were at its start.
    [main_gt_rest12] and [mgt_loop_rest8] start them; [mgt_rest12_ne], [mgt_rest12_eq],
    [mgt_rest8_ne_block], [mgt_rest8_ne_quadrant] and [mgt_rest8_eq] take one comparison;
    [mgt_rest12_0] and [mgt_rest8_0] end them. [mgt_loop_budget_le] bounds the budget the
    loop leaves, and [mgt_wrap_ge] and [mgt_wrap_lt] give [mgt_wrap] in its two cases. *)
From stdpp Require Import prelude.
From VST.zlist Require Import sublist.
From Bzip2Spec Require Import Gt.
Local Open Scope Z_scope.

(** [mgt_get] (the Oracle's [block.get! i] and [quadrant[i]!]) is VST's [Znth] at a place
    that is not negative. *)
Lemma mgt_get_Znth (l : list Z) (i : Z) : 0 <= i -> mgt_get l i = Znth i l.
Proof.
  intros Hi. rewrite mgt_get_nth. unfold Znth.
  destruct (Z_lt_dec i 0); [lia|reflexivity].
Qed.

Lemma bool_decide_Zgt (x y : Z) : bool_decide (x > y) = Z.gtb x y.
Proof.
  destruct (Z.gtb_spec x y); case_bool_decide; try reflexivity; lia.
Qed.

(** * The twelve comparisons (blocksort.c:360-406) *)

Definition mgt_rest12 (B Q : list Z) (n : Z) (m : nat) (i j budget : Z) : bool * Z :=
  match mgt_cmp12 B m i j with
  | Some r => (r, budget)
  | None => mgt_loop B Q n (i + Z.of_nat m) (j + Z.of_nat m) (n + 8) budget
  end.

(** [main_gt] is [mgt_rest12] with the twelve comparisons all to do, from [a] and [b]. *)
Lemma main_gt_rest12 B Q n a b budget :
  main_gt B Q n a b budget = mgt_rest12 B Q n 12 a b budget.
Proof. reflexivity. Qed.

(** [c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);] when the bytes differ. *)
Lemma mgt_rest12_ne B Q n m i j budget :
  0 <= i -> 0 <= j -> Znth i B <> Znth j B ->
  mgt_rest12 B Q n (S m) i j budget = (Z.gtb (Znth i B) (Znth j B), budget).
Proof.
  intros Hi Hj H. rewrite <- (mgt_get_Znth B i), <- (mgt_get_Znth B j) in * by assumption.
  unfold mgt_rest12. rewrite mgt_cmp12_S, bool_decide_true by exact H.
  rewrite bool_decide_Zgt. reflexivity.
Qed.

(** ... and when they are equal, then [i1++; i2++;]. *)
Lemma mgt_rest12_eq B Q n m i j budget :
  0 <= i -> 0 <= j -> Znth i B = Znth j B ->
  mgt_rest12 B Q n (S m) i j budget = mgt_rest12 B Q n m (i + 1) (j + 1) budget.
Proof.
  intros Hi Hj H. rewrite <- (mgt_get_Znth B i), <- (mgt_get_Znth B j) in H by assumption.
  unfold mgt_rest12. rewrite mgt_cmp12_S, bool_decide_false by (intros C; exact (C H)).
  destruct (mgt_cmp12 B m (i + 1) (j + 1)); [reflexivity|].
  f_equal; lia.
Qed.

(** After the twelve, the loop, entered with [k = nblock + 8] (blocksort.c:408). *)
Lemma mgt_rest12_0 B Q n i j budget :
  mgt_rest12 B Q n 0 i j budget = mgt_loop B Q n i j (n + 8) budget.
Proof. unfold mgt_rest12. simpl. f_equal; lia. Qed.

(** * A round of the loop (blocksort.c:411-464) *)

Definition mgt_rest8 (B Q : list Z) (n : Z) (m : nat) (i j k budget : Z) : bool * Z :=
  match mgt_cmp8 B Q m i j with
  | Some r => (r, budget)
  | None =>
      if Z_lt_dec (k - 8) 0 then (false, budget - 1)
      else mgt_loop B Q n (mgt_wrap n (i + Z.of_nat m)) (mgt_wrap n (j + Z.of_nat m)) (k - 8)
             (budget - 1)
  end.

(** A pass of the loop from [i1 = i], [i2 = j], [k] and [*budget = budget] is [mgt_rest8]
    with the eight comparisons all to do. *)
Lemma mgt_loop_rest8 B Q n i j k budget :
  mgt_loop B Q n i j k budget = mgt_rest8 B Q n 8 i j k budget.
Proof.
  rewrite mgt_loop_unfold. unfold mgt_rest8.
  destruct (mgt_cmp8 B Q 8 i j); [reflexivity|].
  case_bool_decide; destruct (Z_lt_dec (k - 8) 0); try lia; reflexivity.
Qed.

(** [c1 = block[i1]; c2 = block[i2]; if (c1 != c2) return (c1 > c2);] when the bytes differ. *)
Lemma mgt_rest8_ne_block B Q n m i j k budget :
  0 <= i -> 0 <= j -> Znth i B <> Znth j B ->
  mgt_rest8 B Q n (S m) i j k budget = (Z.gtb (Znth i B) (Znth j B), budget).
Proof.
  intros Hi Hj H. rewrite <- (mgt_get_Znth B i), <- (mgt_get_Znth B j) in * by assumption.
  unfold mgt_rest8. rewrite mgt_cmp8_S, bool_decide_true by exact H.
  rewrite bool_decide_Zgt. reflexivity.
Qed.

(** ... when they are equal: [s1 = quadrant[i1]; s2 = quadrant[i2];
    if (s1 != s2) return (s1 > s2);] when the quadrant values differ. *)
Lemma mgt_rest8_ne_quadrant B Q n m i j k budget :
  0 <= i -> 0 <= j -> Znth i B = Znth j B -> Znth i Q <> Znth j Q ->
  mgt_rest8 B Q n (S m) i j k budget = (Z.gtb (Znth i Q) (Znth j Q), budget).
Proof.
  intros Hi Hj H HQ.
  rewrite <- (mgt_get_Znth B i), <- (mgt_get_Znth B j) in H by assumption.
  rewrite <- (mgt_get_Znth Q i), <- (mgt_get_Znth Q j) in * by assumption.
  unfold mgt_rest8.
  rewrite mgt_cmp8_S, bool_decide_false by (intros C; exact (C H)).
  rewrite bool_decide_true by exact HQ.
  rewrite bool_decide_Zgt. reflexivity.
Qed.

(** ... and when both are equal, then [i1++; i2++;]. *)
Lemma mgt_rest8_eq B Q n m i j k budget :
  0 <= i -> 0 <= j -> Znth i B = Znth j B -> Znth i Q = Znth j Q ->
  mgt_rest8 B Q n (S m) i j k budget = mgt_rest8 B Q n m (i + 1) (j + 1) k budget.
Proof.
  intros Hi Hj H HQ.
  rewrite <- (mgt_get_Znth B i), <- (mgt_get_Znth B j) in H by assumption.
  rewrite <- (mgt_get_Znth Q i), <- (mgt_get_Znth Q j) in HQ by assumption.
  unfold mgt_rest8.
  rewrite mgt_cmp8_S, bool_decide_false by (intros C; exact (C H)).
  rewrite bool_decide_false by (intros C; exact (C HQ)).
  destruct (mgt_cmp8 B Q m (i + 1) (j + 1)); [reflexivity|].
  replace (i + Z.of_nat (S m)) with (i + 1 + Z.of_nat m) by lia.
  replace (j + Z.of_nat (S m)) with (j + 1 + Z.of_nat m) by lia.
  reflexivity.
Qed.

(** After the eight: [if (i1 >= nblock) i1 -= nblock; if (i2 >= nblock) i2 -= nblock;
    k -= 8; ( *budget)--;] and the test [while (k >= 0)] (blocksort.c:460-466). *)
Lemma mgt_rest8_0 B Q n i j k budget :
  mgt_rest8 B Q n 0 i j k budget =
    if Z_lt_dec (k - 8) 0 then (false, budget - 1)
    else mgt_loop B Q n (mgt_wrap n i) (mgt_wrap n j) (k - 8) (budget - 1).
Proof. unfold mgt_rest8. simpl. rewrite !Z.add_0_r. reflexivity. Qed.

(** The loop only lowers the budget: what it leaves is at most what it is entered with. So at
    [( *budget)--] (blocksort.c:464) the value it computes is at least what [mainGtU] leaves
    in the end, [(main_gt ...).2], which the funspec asks to be an [int] (Spec.v). *)
Lemma mgt_loop_budget_le B Q n i j k budget : snd (mgt_loop B Q n i j k budget) <= budget.
Proof. unfold mgt_loop. apply (proj2 (mgt_rounds_budget B Q n _ i j k budget)). Qed.

(** [mgt_wrap] (blocksort.c:460-461) in its two cases. *)
Lemma mgt_wrap_ge n i : n <= i -> mgt_wrap n i = i - n.
Proof. intros. unfold mgt_wrap. case_bool_decide; [reflexivity|lia]. Qed.

Lemma mgt_wrap_lt n i : i < n -> mgt_wrap n i = i.
Proof. intros. unfold mgt_wrap. case_bool_decide; [lia|reflexivity]. Qed.
