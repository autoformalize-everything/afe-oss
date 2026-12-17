(** Facts about the Rocq copy of the Oracle function of [mainGtU] (upstream/blocksort.c:345-469),
    [Bzip2Spec.Gt.main_gt], for the RefinedC proof in mainGtU.c. Nothing here is about C. *)
From stdpp Require Import prelude.
From Bzip2Spec Require Export Gt.
Local Open Scope Z_scope.

(** The rest of [main_gt] at the C's [while (k >= 0)] (blocksort.c:466), with [i1 = i],
    [i2 = j], [k] and [*budget = budget]: "not greater" and the budget if [k] is negative
    (blocksort.c:468), else the loop again from there. *)
Definition mgt_cond (block quadrant : list Z) (n i j k budget : Z) : bool * Z :=
  if bool_decide (k < 0) then (false, budget) else mgt_loop block quadrant n i j k budget.

Lemma mgt_cond_neg block quadrant n i j k budget :
  k < 0 → mgt_cond block quadrant n i j k budget = (false, budget).
Proof. intros. unfold mgt_cond. case_bool_decide; [reflexivity|lia]. Qed.

Lemma mgt_cond_nonneg block quadrant n i j k budget :
  0 ≤ k → mgt_cond block quadrant n i j k budget = mgt_loop block quadrant n i j k budget.
Proof. intros. unfold mgt_cond. case_bool_decide; [lia|reflexivity]. Qed.

(** One round of the do-while loop (blocksort.c:410-466), up to its condition: the eight
    comparisons, and if none answers, the state at [while (k >= 0)]. *)
Lemma mgt_loop_round block quadrant n i j k budget :
  mgt_loop block quadrant n i j k budget =
    match mgt_cmp8 block quadrant 8 i j with
    | Some r => (r, budget)
    | None => mgt_cond block quadrant n (mgt_wrap n (i + 8)) (mgt_wrap n (j + 8)) (k - 8)
                (budget - 1)
    end.
Proof. rewrite mgt_loop_unfold. reflexivity. Qed.

(** [main_gt] is the twelve comparisons, then the loop with [k = n + 8] (blocksort.c:408), from
    the places as the C computes them: [i1] and [i2] after twelve [i1++; i2++;]
    (blocksort.c:362-406), so that they are the same terms as in the C's reads. *)
Lemma main_gt_start block quadrant n a b budget :
  main_gt block quadrant n a b budget =
    match mgt_cmp12 block 12 a b with
    | Some r => (r, budget)
    | None => mgt_loop block quadrant n (a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
                (b + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (n + 8) budget
    end.
Proof.
  rewrite main_gt_unfold.
  replace (a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) with (a + 12) by lia.
  replace (b + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) with (b + 12) by lia.
  reflexivity.
Qed.

(** The reads: what the C reads at [i] is [mgt_get]'s entry [i]. *)
Lemma mgt_get_lookup (l : list Z) (i x : Z) : l !! Z.to_nat i = Some x → mgt_get l i = x.
Proof. unfold mgt_get. intros ->. reflexivity. Qed.

(** One of the twelve comparisons (blocksort.c:360-406), from the bytes [x] and [y] the C
    reads at [i] and [j]: the next one if they are equal, the answer if not. *)
Lemma mgt_cmp12_eq block m i j x y :
  block !! Z.to_nat i = Some x → block !! Z.to_nat j = Some y → x = y →
  mgt_cmp12 block (S m) i j = mgt_cmp12 block m (i + 1) (j + 1).
Proof.
  intros Hi Hj Hxy. rewrite mgt_cmp12_S, (mgt_get_lookup _ _ _ Hi), (mgt_get_lookup _ _ _ Hj).
  case_bool_decide; [congruence|reflexivity].
Qed.

Lemma mgt_cmp12_ne block m i j x y :
  block !! Z.to_nat i = Some x → block !! Z.to_nat j = Some y → x ≠ y →
  mgt_cmp12 block (S m) i j = Some (bool_decide (x > y)).
Proof.
  intros Hi Hj Hxy. rewrite mgt_cmp12_S, (mgt_get_lookup _ _ _ Hi), (mgt_get_lookup _ _ _ Hj).
  case_bool_decide; [reflexivity|congruence].
Qed.

(** One of the eight comparisons of a round (blocksort.c:412-458): the bytes [x] and [y], then
    the quadrant values [s] and [t]. *)
Lemma mgt_cmp8_ne block quadrant m i j x y :
  block !! Z.to_nat i = Some x → block !! Z.to_nat j = Some y → x ≠ y →
  mgt_cmp8 block quadrant (S m) i j = Some (bool_decide (x > y)).
Proof.
  intros Hi Hj Hxy. rewrite mgt_cmp8_S, (mgt_get_lookup _ _ _ Hi), (mgt_get_lookup _ _ _ Hj).
  case_bool_decide; [reflexivity|congruence].
Qed.

Lemma mgt_cmp8_eq block quadrant m i j x y s t :
  block !! Z.to_nat i = Some x → block !! Z.to_nat j = Some y →
  quadrant !! Z.to_nat i = Some s → quadrant !! Z.to_nat j = Some t → x = y → s = t →
  mgt_cmp8 block quadrant (S m) i j = mgt_cmp8 block quadrant m (i + 1) (j + 1).
Proof.
  intros Hi Hj Hqi Hqj Hxy Hst.
  rewrite mgt_cmp8_S, (mgt_get_lookup _ _ _ Hi), (mgt_get_lookup _ _ _ Hj).
  rewrite (mgt_get_lookup _ _ _ Hqi), (mgt_get_lookup _ _ _ Hqj).
  case_bool_decide; [congruence|]. case_bool_decide; [congruence|reflexivity].
Qed.

Lemma mgt_cmp8_qne block quadrant m i j x y s t :
  block !! Z.to_nat i = Some x → block !! Z.to_nat j = Some y →
  quadrant !! Z.to_nat i = Some s → quadrant !! Z.to_nat j = Some t → x = y → s ≠ t →
  mgt_cmp8 block quadrant (S m) i j = Some (bool_decide (s > t)).
Proof.
  intros Hi Hj Hqi Hqj Hxy Hst.
  rewrite mgt_cmp8_S, (mgt_get_lookup _ _ _ Hi), (mgt_get_lookup _ _ _ Hj).
  rewrite (mgt_get_lookup _ _ _ Hqi), (mgt_get_lookup _ _ _ Hqj).
  case_bool_decide; [congruence|]. case_bool_decide; [reflexivity|congruence].
Qed.

(** [if (i1 >= nblock) i1 -= nblock;] (blocksort.c:460-461). *)
Lemma mgt_wrap_ge n i : n ≤ i → mgt_wrap n i = i - n.
Proof. intros. unfold mgt_wrap. case_bool_decide; lia. Qed.

Lemma mgt_wrap_lt n i : i < n → mgt_wrap n i = i.
Proof. intros. unfold mgt_wrap. case_bool_decide; lia. Qed.

(** The budget only goes down: what is left after the loop is at most what it starts with
    (from [mgt_rounds_budget]). With the precondition that the Oracle's final budget is an
    [Int32], this gives [( *budget)--] (blocksort.c:464) its bound in each round that reaches it. *)
Lemma mgt_loop_budget_le block quadrant n i j k budget :
  (mgt_loop block quadrant n i j k budget).2 ≤ budget.
Proof. unfold mgt_loop. apply mgt_rounds_budget. Qed.

Lemma mgt_cond_budget_le block quadrant n i j k budget :
  (mgt_cond block quadrant n i j k budget).2 ≤ budget.
Proof.
  unfold mgt_cond. case_bool_decide; [simpl; lia|]. apply mgt_loop_budget_le.
Qed.
