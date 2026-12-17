(** Facts about the Rocq copy of the Oracle function of [BZ2_hbCreateDecodeTables]
    (upstream/huffman.c:170-200), [Bzip2Spec.CreateDecodeTables], for the RefinedC proof in
    BZ2_hbCreateDecodeTables.c. Nothing here is about C: these are lemmas about the copy's pure
    functions, and the few definitions the spec and the loop invariants name.

    - [cdt_cnt f L n] counts the symbols [j < n] whose length satisfies [f]; [cdt_nperm L a mn mx]
      is the number of the first [a] symbols with a length in [mn..mx], the entries of [perm] that
      the C sets (huffman.c:181-183).
    - [cdt_lens_ok L a]: each of the first [a] lengths is in [0..21]; with it [base[length[i]+1]]
      (huffman.c:186) is one of the 23 entries the C cleared (huffman.c:185).
    - [cdt_pst] (perm, pp), [cdt_C] (counts), [cdt_S] and [cdt_B] (prefix sums), [cdt_lst]
      (limit, vec), [cdt_bst] (base): the Oracle's state at a C loop head, as the loop invariants
      name it, sealed so that RefinedC's automation does not unfold it; [cdt_oracle_*] tie them to
      [create_decode_tables] itself.
    - Bounds: [pp < a] where the C writes [perm[pp]] ([cdt_pst_write_bound]), the counts and
      prefix sums in [0..a], and [vec] at most [a * 2^21] before it is doubled
      ([cdt_lst_vec_bound]), so no [Int32] operation overflows. *)
From stdpp Require Import prelude.
From Bzip2Spec Require Export CreateDecodeTables.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** * Counting symbols by length *)

(** 1 if symbol [j] has a length satisfying [f], else 0. *)
Definition cdt_hit (f : Z → bool) (L : list Z) (j : nat) : nat :=
  match L !! j with Some x => if f x then 1%nat else 0%nat | None => 0%nat end.

(** The number of symbols [j < n] whose length satisfies [f]. *)
Fixpoint cdt_cnt (f : Z → bool) (L : list Z) (n : nat) : nat :=
  match n with
  | O => 0%nat
  | S n => (cdt_cnt f L n + cdt_hit f L n)%nat
  end.

(** The number of the first [a] symbols whose length is in [mn..mx]: the entries of [perm] that
    the C sets (huffman.c:181-183); the C leaves the others as they were. *)
Definition cdt_nperm (L : list Z) (a : nat) (mn mx : Z) : nat :=
  cdt_cnt (λ x, bool_decide (mn ≤ x ≤ mx)) L a.

(** Each of the first [a] lengths is in [0..21] (they are bytes, so [0 ≤] holds of any). *)
Definition cdt_lens_ok (L : list Z) (a : nat) : Prop :=
  ∀ (j : nat) (x : Z), (j < a)%nat → L !! j = Some x → 0 ≤ x ≤ 21.

Lemma cdt_lens_ok_lookup L a (j : nat) x :
  cdt_lens_ok L a → L !! j = Some x → ((j < a)%nat → 0 ≤ x ≤ 21).
Proof. intros HL Hx Hj. exact (HL j x Hj Hx). Qed.

Lemma cdt_hit_le f L j : (cdt_hit f L j ≤ 1)%nat.
Proof. unfold cdt_hit. destruct (L !! j) as [x|]; [destruct (f x)|]; lia. Qed.

Lemma cdt_cnt_le f L n : (cdt_cnt f L n ≤ n)%nat.
Proof. induction n as [|n IH]; simpl; [lia|]. pose proof (cdt_hit_le f L n). lia. Qed.

Lemma cdt_cnt_split f L j n : (j ≤ n)%nat → (cdt_cnt f L n ≤ cdt_cnt f L j + (n - j))%nat.
Proof.
  induction n as [|n IH]; intros Hj.
  - replace j with 0%nat by lia. simpl. lia.
  - destruct (decide (j = S n)) as [->|Hne]; [lia|].
    simpl. pose proof (cdt_hit_le f L n). specialize (IH ltac:(lia)). lia.
Qed.

Lemma cdt_cnt_add (f g h : Z → bool) (L : list Z) (n : nat) :
  (∀ x : Z, (if f x then 1 else 0) + (if g x then 1 else 0) = if h x then 1 else 0)%nat →
  (cdt_cnt f L n + cdt_cnt g L n)%nat = cdt_cnt h L n.
Proof.
  intros Hx. induction n as [|n IH]; simpl; [done|].
  unfold cdt_hit. destruct (L !! n) as [x|]; [|lia].
  specialize (Hx x). destruct (f x), (g x), (h x); simpl in *; lia.
Qed.

Lemma cdt_cnt_ext f g L n :
  (∀ (j : nat) x, (j < n)%nat → L !! j = Some x → f x = g x) → cdt_cnt f L n = cdt_cnt g L n.
Proof.
  induction n as [|n IH]; intros Hfg; simpl; [done|].
  rewrite IH by (intros j x ? ?; apply (Hfg j x); [lia|done]).
  unfold cdt_hit. destruct (L !! n) as [x|] eqn:Hn; [|done].
  rewrite (Hfg n x); [done|lia|done].
Qed.

Lemma cdt_cnt_none f L n : (∀ x, f x = false) → cdt_cnt f L n = 0%nat.
Proof.
  intros Hf. induction n as [|n IH]; simpl; [done|].
  unfold cdt_hit. destruct (L !! n) as [x|]; [rewrite Hf|]; lia.
Qed.

(** When every one of the first [a] lengths is in [mn..mx], the C sets all of [perm[0..a)]. So it
    is in BZ2_decompress, which passes the least and the greatest length as [mn] and [mx]
    (decompress.c:339-350): there the spec's [perm] is the Oracle's [perm[0..a)]. *)
Lemma cdt_nperm_all L a mn mx :
  (a ≤ length L)%nat → (∀ (j : nat) x, (j < a)%nat → L !! j = Some x → mn ≤ x ≤ mx) →
  cdt_nperm L a mn mx = a.
Proof.
  unfold cdt_nperm. induction a as [|n IH]; intros Ha Hin; simpl; [done|].
  rewrite IH; [|lia|intros j x ? ?; apply (Hin j x); [lia|done]].
  unfold cdt_hit. destruct (L !! n) as [x|] eqn:Hn.
  - rewrite bool_decide_eq_true_2; [lia|]. apply (Hin n x); [lia|done].
  - apply lookup_ge_None in Hn. lia.
Qed.

(** * [perm] (huffman.c:180-183) *)

(** The Oracle's [(perm, pp)] when the C's outer loop is at length [i] and its inner loop at
    symbol [j]: [perm] starts as the Oracle's 258 zeros.

    This and the other loop states below ([cdt_C], [cdt_S], [cdt_B], [cdt_lst], [cdt_bst]) are
    sealed (stdpp's [seal]): in a RefinedC goal, Lithium's [simpl] unfolds any transparent
    constant whose value a [match] needs (for instance under the [fmap] of [`at_type`]),
    [Arguments ... : simpl never] notwithstanding, and unfolding the Oracle's loops on 23 or 258
    entries does not finish. The proofs below unfold them through [cdt_*_unseal]. *)
Definition cdt_pst_def (L : list Z) (a : nat) (mn i : Z) (j : nat) : list Z * Z :=
  cdt_perm_inner L i j (cdt_perm_before L a mn i (replicate cdt_max_alpha_size 0, 0)).
Definition cdt_pst_aux : seal (@cdt_pst_def). Proof. exists cdt_pst_def. reflexivity. Qed.
Definition cdt_pst := cdt_pst_aux.(unseal).
Lemma cdt_pst_unseal : cdt_pst = cdt_pst_def. Proof. exact cdt_pst_aux.(seal_eq). Qed.

Lemma cdt_pst_length L a mn i j : length (cdt_pst L a mn i j).1 = 258%nat.
Proof.
  rewrite cdt_pst_unseal. unfold cdt_pst_def.
  rewrite cdt_perm_inner_length, cdt_perm_before_length. done.
Qed.

Lemma cdt_perm_inner_pp L n j st :
  (cdt_perm_inner L n j st).2 = st.2 + cdt_cnt (λ x, bool_decide (x = n)) L j.
Proof.
  induction j as [|j IH]; [simpl; lia|].
  change (cdt_perm_inner L n (S j) st) with (cdt_perm_step L n (cdt_perm_inner L n j st) j).
  change (cdt_cnt (λ x, bool_decide (x = n)) L (S j))
    with (Nat.add (cdt_cnt (λ x, bool_decide (x = n)) L j) (cdt_hit (λ x, bool_decide (x = n)) L j)).
  unfold cdt_perm_step, cdt_hit. destruct (L !! j) as [x|]; [|lia].
  case_bool_decide; simpl; lia.
Qed.

Lemma cdt_perm_outer_pp L a mn k st :
  (cdt_perm_outer L a mn k st).2 = st.2 + cdt_cnt (λ x, bool_decide (mn ≤ x < mn + k)) L a.
Proof.
  induction k as [|k IH].
  - simpl. rewrite cdt_cnt_none; [lia|]. intros x. apply bool_decide_false. lia.
  - change (cdt_perm_outer L a mn (S k) st)
      with (cdt_perm_inner L (mn + k) a (cdt_perm_outer L a mn k st)).
    rewrite cdt_perm_inner_pp, IH.
    rewrite <- (cdt_cnt_add (λ x, bool_decide (mn ≤ x < mn + k))
                  (λ x, bool_decide (x = mn + k))
                  (λ x, bool_decide (mn ≤ x < mn + Z.of_nat (S k)))); [lia|].
    intros x. repeat case_bool_decide; lia.
Qed.

Lemma cdt_perm_before_pp L a mn i st :
  (cdt_perm_before L a mn i st).2 = st.2 + cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L a.
Proof.
  unfold cdt_perm_before. rewrite cdt_perm_outer_pp.
  rewrite (cdt_cnt_ext _ (λ x, bool_decide (mn ≤ x < i))); [done|].
  intros j x _ _. apply bool_decide_ext. lia.
Qed.

Lemma cdt_pst_pp L a mn i j :
  (cdt_pst L a mn i j).2 =
    cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L a + cdt_cnt (λ x, bool_decide (x = i)) L j.
Proof.
  rewrite cdt_pst_unseal. unfold cdt_pst_def.
  rewrite cdt_perm_inner_pp, cdt_perm_before_pp. simpl. lia.
Qed.

(** [pp] stays within [0..a] while the inner loop runs ([j ≤ a]). *)
Lemma cdt_pst_bound L a mn i j : (j ≤ a)%nat → 0 ≤ (cdt_pst L a mn i j).2 ≤ a.
Proof.
  intros Hj. rewrite cdt_pst_pp.
  pose proof (cdt_cnt_split (λ x, bool_decide (mn ≤ x < i)) L j a Hj).
  assert (Hadd : Nat.add (cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L j) (cdt_cnt (λ x, bool_decide (x = i)) L j)
                 = cdt_cnt (λ x, bool_decide (mn ≤ x < i ∨ x = i)) L j)
    by (apply cdt_cnt_add; intros x; repeat case_bool_decide; lia).
  pose proof (cdt_cnt_le (λ x, bool_decide (mn ≤ x < i ∨ x = i)) L j). lia.
Qed.

(** The same, as implications for [lia] (cdt_hook.v adds them to its context). *)
Lemma cdt_pst_bound_imp L a mn i j : ((j ≤ a)%nat → 0 ≤ (cdt_pst L a mn i j).2 ≤ a).
Proof. apply cdt_pst_bound. Qed.

(** Where the C writes [perm[pp]] (symbol [j] has length [i]), [pp < a]: the symbols counted in
    [pp] are distinct from [j] and among the first [a]. *)
Lemma cdt_pst_write_bound L a mn i (j : nat) :
  L !! j = Some i → (j < a)%nat → (cdt_pst L a mn i j).2 < a.
Proof.
  intros Hi Hj. rewrite cdt_pst_pp.
  pose proof (cdt_cnt_split (λ x, bool_decide (mn ≤ x < i)) L (S j) a ltac:(lia)) as H1.
  assert (cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L (S j)
          = cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L j) as H2.
  { simpl. unfold cdt_hit. rewrite Hi, bool_decide_false by lia. lia. }
  assert (Hadd : Nat.add (cdt_cnt (λ x, bool_decide (mn ≤ x < i)) L j) (cdt_cnt (λ x, bool_decide (x = i)) L j)
                 = cdt_cnt (λ x, bool_decide (mn ≤ x < i ∨ x = i)) L j)
    by (apply cdt_cnt_add; intros x; repeat case_bool_decide; lia).
  pose proof (cdt_cnt_le (λ x, bool_decide (mn ≤ x < i ∨ x = i)) L j). lia.
Qed.

Lemma cdt_pst_write_bound_imp L a mn i (j : nat) :
  L !! j = Some i → ((j < a)%nat → (cdt_pst L a mn i j).2 < a).
Proof. intros. apply cdt_pst_write_bound; assumption. Qed.

Lemma cdt_pst_succ L a mn i j :
  cdt_pst L a mn i (S j) = cdt_perm_step L i (cdt_pst L a mn i j) j.
Proof. rewrite cdt_pst_unseal. done. Qed.

(** One inner pass: symbol [j] has length [i], so the C writes [perm[pp] = j] and [pp++]
    (huffman.c:183) ... *)
Lemma cdt_pst_hit L a mn i (j : nat) :
  L !! j = Some i →
  cdt_pst L a mn i (S j) =
    (<[Z.to_nat (cdt_pst L a mn i j).2 := Z.of_nat j]> (cdt_pst L a mn i j).1,
     (cdt_pst L a mn i j).2 + 1).
Proof. intros Hj. rewrite cdt_pst_succ. unfold cdt_perm_step. rewrite Hj, bool_decide_true by done. done. Qed.

(** ... or it has another length, and nothing changes. *)
Lemma cdt_pst_miss L a mn i (j : nat) x :
  L !! j = Some x → x ≠ i → cdt_pst L a mn i (S j) = cdt_pst L a mn i j.
Proof. intros Hj Hx. rewrite cdt_pst_succ. unfold cdt_perm_step. rewrite Hj, bool_decide_false by done. done. Qed.

Lemma cdt_pst_start L a mn i : i ≤ mn → cdt_pst L a mn i 0 = (replicate cdt_max_alpha_size 0, 0).
Proof.
  intros. rewrite cdt_pst_unseal. unfold cdt_pst_def. cbn [cdt_perm_inner].
  rewrite cdt_perm_before_start by lia. reflexivity.
Qed.

(** The outer loop moves to the next length after [a] inner passes. *)
Lemma cdt_pst_next L a mn i : mn ≤ i → cdt_pst L a mn (i + 1) 0 = cdt_pst L a mn i a.
Proof.
  intros. rewrite cdt_pst_unseal. unfold cdt_pst_def. cbn [cdt_perm_inner].
  rewrite cdt_perm_before_succ by lia. reflexivity.
Qed.

(** At the outer loop's exit, the state is the one at [mx + 1], also when [mn > mx + 1]. *)
Lemma cdt_pst_exit L a mn mx i :
  mn ≤ i → mx < i → (i ≤ mx + 1 ∨ i = mn) → cdt_pst L a mn i 0 = cdt_pst L a mn (mx + 1) 0.
Proof.
  intros ? ? [? | ->]; [replace i with (mx + 1) by lia; reflexivity|].
  rewrite !cdt_pst_start by lia. reflexivity.
Qed.

Lemma cdt_pst_final_pp L a mn mx : (cdt_pst L a mn (mx + 1) 0).2 = cdt_nperm L a mn mx.
Proof.
  rewrite cdt_pst_pp. simpl. unfold cdt_nperm.
  rewrite (cdt_cnt_ext _ (λ x, bool_decide (mn ≤ x ≤ mx))); [lia|].
  intros j x _ _. apply bool_decide_ext. lia.
Qed.

(** * The counts (huffman.c:185-186) *)

Lemma cdt_get_replicate_0 n m : cdt_get (replicate n 0) m = 0.
Proof.
  unfold cdt_get. destruct (replicate n 0 !! m) as [y|] eqn:E; [|done].
  apply lookup_replicate in E. lia.
Qed.

(** Entry [m < 23] of [base] after the first [i] counting passes: the number of those symbols of
    length [m - 1]. *)
Lemma cdt_count_get L i m :
  cdt_lens_ok L i → (m < 23)%nat →
  cdt_get (cdt_count L i (replicate 23 0)) m = cdt_cnt (λ x, bool_decide (x + 1 = m)) L i.
Proof.
  intros HL Hm. induction i as [|i IH].
  - change (cdt_count L 0 (replicate 23 0)) with (replicate 23 (0:Z)).
    rewrite cdt_get_replicate_0. reflexivity.
  - change (cdt_count L (S i) (replicate 23 0))
      with (cdt_count_step L (cdt_count L i (replicate 23 0)) i).
    change (cdt_cnt (λ x, bool_decide (x + 1 = m)) L (S i))
      with (Nat.add (cdt_cnt (λ x, bool_decide (x + 1 = m)) L i) (cdt_hit (λ x, bool_decide (x + 1 = m)) L i)).
    assert (cdt_lens_ok L i) as HL'.
    { intros j x Hj Hx. apply (HL j x); [lia|done]. }
    unfold cdt_count_step, cdt_hit. destruct (L !! i) as [x|] eqn:Hx; [|rewrite IH by done; lia].
    pose proof (HL i x ltac:(lia) Hx).
    destruct (decide (Z.to_nat (x + 1) = m)) as [<-|Hne].
    + rewrite cdt_get_insert_here by (rewrite cdt_count_length, length_replicate; lia).
      rewrite IH by done. rewrite bool_decide_true by lia. lia.
    + rewrite cdt_get_insert_ne by done. rewrite IH by done.
      rewrite bool_decide_false by lia. lia.
Qed.

Lemma cdt_count_bound L i m :
  cdt_lens_ok L i → 0 ≤ cdt_get (cdt_count L i (replicate 23 0)) m ≤ i.
Proof.
  intros HL. destruct (decide (m < 23)%nat).
  - rewrite cdt_count_get by done. pose proof (cdt_cnt_le (λ x, bool_decide (x + 1 = m)) L i). lia.
  - unfold cdt_get. rewrite lookup_ge_None_2; [lia|].
    rewrite cdt_count_length, length_replicate. lia.
Qed.

Lemma cdt_lens_ok_mono L a b : (b ≤ a)%nat → cdt_lens_ok L a → cdt_lens_ok L b.
Proof. intros ? HL j x ? ?. apply (HL j x); [lia|done]. Qed.

(** [base] after the first [i] counting passes (huffman.c:186), sealed. *)
Definition cdt_C_def (L : list Z) (i : nat) : list Z := cdt_count L i (replicate 23 0).
Definition cdt_C_aux : seal (@cdt_C_def). Proof. exists cdt_C_def. reflexivity. Qed.
Definition cdt_C := cdt_C_aux.(unseal).
Lemma cdt_C_unseal : cdt_C = cdt_C_def. Proof. exact cdt_C_aux.(seal_eq). Qed.

Lemma cdt_C_length L i : length (cdt_C L i) = 23%nat.
Proof. rewrite cdt_C_unseal. unfold cdt_C_def. rewrite cdt_count_length. apply length_replicate. Qed.

Lemma cdt_C_0 L : cdt_C L 0 = replicate 23 0.
Proof. rewrite cdt_C_unseal. reflexivity. Qed.

Lemma cdt_C_succ L (i : nat) x :
  L !! i = Some x →
  cdt_C L (S i) = <[Z.to_nat (x + 1) := cdt_get (cdt_C L i) (Z.to_nat (x + 1)) + 1]> (cdt_C L i).
Proof. intros Hx. rewrite cdt_C_unseal. unfold cdt_C_def. cbn [cdt_count]. unfold cdt_count_step. rewrite Hx. done. Qed.

Lemma cdt_C_lookup_bound L a (i : nat) m y :
  cdt_lens_ok L a → (i ≤ a)%nat → cdt_C L i !! m = Some y → 0 ≤ y ≤ i.
Proof.
  intros HL Hi Hy. apply cdt_get_lookup in Hy. rewrite <- Hy.
  rewrite cdt_C_unseal. apply cdt_count_bound. apply (cdt_lens_ok_mono L a); done.
Qed.

(** * The prefix sums (huffman.c:188) *)

Lemma cdt_sums_get_above k b m : (k < m)%nat → cdt_get (cdt_sums k b) m = cdt_get b m.
Proof.
  induction k as [|k IH]; intros Hm; [done|].
  change (cdt_sums (S k) b) with (cdt_sum_step (cdt_sums k b) (S k)). unfold cdt_sum_step.
  rewrite cdt_get_insert_ne by lia. apply IH. lia.
Qed.

Lemma cdt_sums_get_fixed k k' b m :
  (m ≤ k ≤ k')%nat → cdt_get (cdt_sums k' b) m = cdt_get (cdt_sums k b) m.
Proof.
  intros [Hmk Hkk']. induction k' as [|k' IH].
  - replace k with 0%nat by lia. reflexivity.
  - destruct (decide (k = S k')) as [->|Hne]; [done|].
    change (cdt_sums (S k') b) with (cdt_sum_step (cdt_sums k' b) (S k')). unfold cdt_sum_step.
    rewrite cdt_get_insert_ne by lia. apply IH. lia.
Qed.

(** Entry [m] of the prefix sums on the first [a] lengths: the number of symbols shorter than
    [m]. *)
Lemma cdt_sums_diag L a m :
  cdt_lens_ok L a → (m < 23)%nat →
  cdt_get (cdt_sums m (cdt_count L a (replicate 23 0))) m = cdt_cnt (λ x, bool_decide (x < m)) L a.
Proof.
  intros HL. induction m as [|m IH]; intros Hm.
  - simpl. rewrite cdt_count_get by (done || lia). f_equal.
    apply cdt_cnt_ext. intros j x Hj Hx. pose proof (HL j x Hj Hx). apply bool_decide_ext. lia.
  - change (cdt_sums (S m) (cdt_count L a (replicate 23 0)))
      with (cdt_sum_step (cdt_sums m (cdt_count L a (replicate 23 0))) (S m)).
    unfold cdt_sum_step.
    rewrite cdt_get_insert_here
      by (rewrite cdt_sums_length, cdt_count_length, length_replicate; lia).
    rewrite cdt_sums_get_above by lia. replace (S m - 1)%nat with m by lia.
    rewrite IH by lia. rewrite cdt_count_get by (done || lia).
    rewrite <- Nat2Z.inj_add. f_equal.
    apply cdt_cnt_add. intros x. repeat case_bool_decide; lia.
Qed.

(** The prefix sums on the first [a] lengths, which the C leaves in [base] (huffman.c:185-188):
    the Oracle's [base] before its last loop. *)
Definition cdt_B_def (L : list Z) (a : nat) : list Z :=
  cdt_sums_before 23 (cdt_count L a (replicate 23 0)).
Definition cdt_B_aux : seal (@cdt_B_def). Proof. exists cdt_B_def. reflexivity. Qed.
Definition cdt_B := cdt_B_aux.(unseal).
Lemma cdt_B_unseal : cdt_B = cdt_B_def. Proof. exact cdt_B_aux.(seal_eq). Qed.

Lemma cdt_B_length L a : length (cdt_B L a) = 23%nat.
Proof.
  rewrite cdt_B_unseal. unfold cdt_B_def.
  rewrite cdt_sums_before_length, cdt_count_length, length_replicate. done.
Qed.

(** [base] when the prefix-sum loop (huffman.c:188) is at [i], sealed. *)
Definition cdt_S_def (L : list Z) (a : nat) (i : Z) : list Z :=
  cdt_sums_before i (cdt_count L a (replicate 23 0)).
Definition cdt_S_aux : seal (@cdt_S_def). Proof. exists cdt_S_def. reflexivity. Qed.
Definition cdt_S := cdt_S_aux.(unseal).
Lemma cdt_S_unseal : cdt_S = cdt_S_def. Proof. exact cdt_S_aux.(seal_eq). Qed.

Lemma cdt_S_length L a i : length (cdt_S L a i) = 23%nat.
Proof.
  rewrite cdt_S_unseal. unfold cdt_S_def.
  rewrite cdt_sums_before_length, cdt_count_length, length_replicate. done.
Qed.

Lemma cdt_S_1 L a : cdt_S L a 1 = cdt_C L a.
Proof.
  rewrite cdt_S_unseal, cdt_C_unseal. unfold cdt_S_def, cdt_C_def.
  apply cdt_sums_before_start. lia.
Qed.

Lemma cdt_S_succ L a i :
  1 ≤ i →
  cdt_S L a (i + 1) =
    <[Z.to_nat i := cdt_get (cdt_S L a i) (Z.to_nat i) + cdt_get (cdt_S L a i) (Z.to_nat i - 1)%nat]>
      (cdt_S L a i).
Proof. intros. rewrite cdt_S_unseal. unfold cdt_S_def. rewrite cdt_sums_before_succ by done. reflexivity. Qed.

Lemma cdt_S_23 L a : cdt_S L a 23 = cdt_B L a.
Proof. rewrite cdt_S_unseal, cdt_B_unseal. unfold cdt_S_def, cdt_B_def. reflexivity. Qed.

Lemma cdt_B_get L a m :
  cdt_lens_ok L a → (m < 23)%nat → cdt_get (cdt_B L a) m = cdt_cnt (λ x, bool_decide (x < m)) L a.
Proof.
  intros HL Hm. rewrite cdt_B_unseal. unfold cdt_B_def, cdt_sums_before.
  replace (Z.to_nat (23 - 1)) with 22%nat by lia.
  rewrite (cdt_sums_get_fixed m 22) by lia. apply cdt_sums_diag; done.
Qed.

(** Every entry, during the prefix-sum loop and after it, is in [0..a]. *)
Lemma cdt_sums_bound L a k m :
  cdt_lens_ok L a → (k ≤ 22)%nat → 0 ≤ cdt_get (cdt_sums k (cdt_count L a (replicate 23 0))) m ≤ a.
Proof.
  intros HL Hk. destruct (decide (m < 23)%nat) as [Hm|Hm].
  - destruct (decide (m ≤ k)%nat).
    + rewrite (cdt_sums_get_fixed m k) by lia. rewrite cdt_sums_diag by done.
      pose proof (cdt_cnt_le (λ x, bool_decide (x < m)) L a). lia.
    + rewrite cdt_sums_get_above by lia. apply cdt_count_bound. done.
  - unfold cdt_get. rewrite lookup_ge_None_2; [lia|].
    rewrite cdt_sums_length, cdt_count_length, length_replicate. lia.
Qed.

Lemma cdt_sums_before_bound L a i m :
  cdt_lens_ok L a → i ≤ 23 →
  0 ≤ cdt_get (cdt_sums_before i (cdt_count L a (replicate 23 0))) m ≤ a.
Proof. intros. apply cdt_sums_bound; [done|lia]. Qed.

Lemma cdt_B_bound L a m : cdt_lens_ok L a → 0 ≤ cdt_get (cdt_B L a) m ≤ a.
Proof. intros. rewrite cdt_B_unseal. apply cdt_sums_before_bound; [done|lia]. Qed.

Lemma cdt_S_lookup_bound L a i m y :
  cdt_lens_ok L a → i ≤ 23 → cdt_S L a i !! m = Some y → 0 ≤ y ≤ a.
Proof.
  intros HL Hi Hy. apply cdt_get_lookup in Hy. rewrite <- Hy.
  rewrite cdt_S_unseal. apply cdt_sums_before_bound; done.
Qed.

Lemma cdt_B_lookup_bound L a m y : cdt_lens_ok L a → cdt_B L a !! m = Some y → 0 ≤ y ≤ a.
Proof. intros HL Hy. apply cdt_get_lookup in Hy. rewrite <- Hy. apply cdt_B_bound. done. Qed.

(** The number of symbols of length [i]: [base[i+1] - base[i]] (huffman.c:194). *)
Lemma cdt_B_step L a i :
  cdt_lens_ok L a → 0 ≤ i ≤ 21 →
  cdt_get (cdt_B L a) (Z.to_nat (i + 1)) - cdt_get (cdt_B L a) (Z.to_nat i)
    = cdt_cnt (λ x, bool_decide (x = i)) L a.
Proof.
  intros HL Hi. rewrite !cdt_B_get by (done || lia).
  rewrite <- (cdt_cnt_add (λ x, bool_decide (x < Z.to_nat i)) (λ x, bool_decide (x = i))
                (λ x, bool_decide (x < Z.to_nat (i + 1)))); [lia|].
  intros x. repeat case_bool_decide; lia.
Qed.

(** * [limit] (huffman.c:190-197) *)

(** The Oracle's [(limit, vec)] when the C's loop reaches length [i]. *)
Definition cdt_lst_def (L : list Z) (a : nat) (mn i : Z) : list Z * Z :=
  cdt_limit_before (cdt_B L a) mn i (replicate 23 0, 0).
Definition cdt_lst_aux : seal (@cdt_lst_def). Proof. exists cdt_lst_def. reflexivity. Qed.
Definition cdt_lst := cdt_lst_aux.(unseal).
Lemma cdt_lst_unseal : cdt_lst = cdt_lst_def. Proof. exact cdt_lst_aux.(seal_eq). Qed.

Lemma cdt_lst_length L a mn i : length (cdt_lst L a mn i).1 = 23%nat.
Proof.
  rewrite cdt_lst_unseal. unfold cdt_lst_def. rewrite cdt_limit_before_length. apply length_replicate.
Qed.

Lemma cdt_lst_start L a mn i : i ≤ mn → cdt_lst L a mn i = (replicate 23 0, 0).
Proof. intros. rewrite cdt_lst_unseal. unfold cdt_lst_def. apply cdt_limit_before_start. done. Qed.

Lemma cdt_lst_succ L a mn i :
  mn ≤ i → cdt_lst L a mn (i + 1) = cdt_limit_step (cdt_B L a) (cdt_lst L a mn i) i.
Proof. intros. rewrite cdt_lst_unseal. unfold cdt_lst_def. apply cdt_limit_before_succ. done. Qed.

(** [vec] after [k] passes is at most the number of symbols of the lengths passed, times [2^k]. *)
Lemma cdt_limit_loop_vec (B : list Z) (mn : Z) (k : nat) (lim : list Z) :
  (∀ i, mn ≤ i < mn + k → 0 ≤ cdt_get B (Z.to_nat (i + 1)) - cdt_get B (Z.to_nat i)) →
  0 ≤ (cdt_limit_loop B mn k (lim, 0)).2 ≤
    (cdt_get B (Z.to_nat (mn + k)) - cdt_get B (Z.to_nat mn)) * 2 ^ k.
Proof.
  induction k as [|k IH]; intros Hd.
  - simpl. rewrite Z.add_0_r. lia.
  - change (cdt_limit_loop B mn (S k) (lim, 0))
      with (cdt_limit_step B (cdt_limit_loop B mn k (lim, 0)) (mn + k)).
    unfold cdt_limit_step. simpl. rewrite cdt_shiftl_1.
    specialize (IH ltac:(intros i Hi; apply Hd; lia)).
    pose proof (Hd (mn + k) ltac:(lia)) as Hk.
    replace (Z.of_nat (S k)) with (k + 1) by lia.
    replace (mn + (k + 1)) with (mn + k + 1) by lia.
    rewrite Z.pow_add_r by lia.
    assert (1 ≤ 2 ^ k) by (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)); lia).
    nia.
Qed.

(** At the loop head for length [i] ([mn ≤ i ≤ 21]), [vec] is non-negative, and adding the number
    of symbols of length [i] keeps it at most [a * 2^21]: neither [vec += ...], [vec - 1] nor
    [vec <<= 1] (huffman.c:194-196) overflows an [Int32]. *)
Lemma cdt_lst_vec_bound L a mn i :
  cdt_lens_ok L a → (a ≤ 258)%nat → 0 ≤ mn → mn ≤ i → i ≤ 21 →
  0 ≤ (cdt_lst L a mn i).2 ∧
  0 ≤ cdt_get (cdt_B L a) (Z.to_nat (i + 1)) - cdt_get (cdt_B L a) (Z.to_nat i) ∧
  (cdt_lst L a mn i).2 + (cdt_get (cdt_B L a) (Z.to_nat (i + 1)) - cdt_get (cdt_B L a) (Z.to_nat i))
    ≤ 258 * 2 ^ 21.
Proof.
  intros HL Ha Hmn Hi Hi21. rewrite cdt_lst_unseal. unfold cdt_lst_def, cdt_limit_before.
  set (k := Z.to_nat (i - mn)).
  assert (Hd : ∀ i', mn ≤ i' < mn + k →
          0 ≤ cdt_get (cdt_B L a) (Z.to_nat (i' + 1)) - cdt_get (cdt_B L a) (Z.to_nat i')).
  { intros i' Hi'. rewrite cdt_B_step by (done || lia). lia. }
  pose proof (cdt_limit_loop_vec (cdt_B L a) mn k (replicate 23 0) Hd) as Hv.
  replace (mn + k) with i in Hv by lia.
  rewrite cdt_B_step by (done || lia).
  pose proof (cdt_B_get L a (Z.to_nat i) HL ltac:(lia)) as Hi1.
  pose proof (cdt_B_get L a (Z.to_nat mn) HL ltac:(lia)) as Hmn1.
  pose proof (cdt_B_get L a (Z.to_nat (i + 1)) HL ltac:(lia)) as Hi2.
  pose proof (cdt_B_step L a i HL ltac:(lia)) as Hs.
  pose proof (cdt_cnt_le (λ x, bool_decide (x < Z.to_nat (i + 1))) L a).
  pose proof (cdt_cnt_le (λ x, bool_decide (x = i)) L a).
  assert (0 ≤ cdt_get (cdt_B L a) (Z.to_nat mn)) by (pose proof (cdt_B_bound L a (Z.to_nat mn) HL); lia).
  assert (1 ≤ 2 ^ k) by (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)); lia).
  assert (2 ^ k ≤ 2 ^ 21) by (apply Z.pow_le_mono_r; lia).
  split; [lia|]. split; [lia|]. nia.
Qed.

(** Every entry of [limit], during the loop and after it, is in [-1 .. 258 * 2^21 - 1]. *)
Lemma cdt_lst_entries L a mn i m :
  cdt_lens_ok L a → (a ≤ 258)%nat → 0 ≤ mn → i ≤ 22 →
  -1 ≤ cdt_get (cdt_lst L a mn i).1 m ≤ 258 * 2 ^ 21 - 1.
Proof.
  intros HL Ha Hmn Hi. destruct (decide (i ≤ mn)) as [Hle|Hgt].
  { rewrite cdt_lst_start by lia. cbn [fst]. rewrite cdt_get_replicate_0. lia. }
  replace i with (mn + Z.to_nat (i - mn)) by lia.
  assert (Hk : (Z.to_nat (i - mn) ≤ 22 - Z.to_nat mn)%nat) by lia.
  generalize dependent (Z.to_nat (i - mn)). intros k Hk. clear Hgt Hi.
  induction k as [|k IH].
  { rewrite cdt_lst_start by lia. cbn [fst]. rewrite cdt_get_replicate_0. lia. }
  replace (mn + S k) with ((mn + k) + 1) by lia.
  rewrite cdt_lst_succ by lia. unfold cdt_limit_step. cbn [fst snd].
  pose proof (cdt_lst_vec_bound L a mn (mn + k) HL Ha Hmn ltac:(lia) ltac:(lia)) as (Hv0 & Hd & Hv).
  destruct (decide (Z.to_nat (mn + k) = m)) as [<-|Hne].
  - destruct (decide (Z.to_nat (mn + k) < 23)%nat).
    + rewrite cdt_get_insert_here by (rewrite cdt_lst_length; lia). lia.
    + lia.
  - rewrite cdt_get_insert_ne by done. apply IH. lia.
Qed.

Lemma cdt_lst_lookup_bound L a mn i m y :
  cdt_lens_ok L a → (a ≤ 258)%nat → 0 ≤ mn → i ≤ 22 →
  (cdt_lst L a mn i).1 !! m = Some y → -1 ≤ y ≤ 258 * 2 ^ 21 - 1.
Proof.
  intros HL Ha Hmn Hi Hy. apply cdt_get_lookup in Hy. rewrite <- Hy.
  apply cdt_lst_entries; done.
Qed.

(** At the loop's exit the state is the one at [mx + 1], also when [mn > mx + 1]. *)
Lemma cdt_lst_exit L a mn mx i :
  mn ≤ i → mx < i → (i ≤ mx + 1 ∨ i = mn) → cdt_lst L a mn i = cdt_lst L a mn (mx + 1).
Proof.
  intros ? ? [? | ->]; [replace i with (mx + 1) by lia; reflexivity|].
  rewrite !cdt_lst_start by lia. done.
Qed.

(** * The fix-up of [base] (huffman.c:198-199) *)

(** The loop has not yet changed the entries from length [i] on. *)
Lemma cdt_base_loop_above (lim : list Z) (mn : Z) (k : nat) (b : list Z) (m : Z) :
  0 ≤ mn → mn + 1 + k ≤ m → cdt_get (cdt_base_loop lim mn k b) (Z.to_nat m) = cdt_get b (Z.to_nat m).
Proof.
  intros Hmn. induction k as [|k IH]; intros Hk; [done|].
  change (cdt_base_loop lim mn (S k) b) with (cdt_base_step lim (cdt_base_loop lim mn k b) (mn + 1 + k)).
  unfold cdt_base_step. rewrite cdt_get_insert_ne by lia. apply IH. lia.
Qed.

Lemma cdt_base_before_above lim mn i b :
  0 ≤ mn → mn + 1 ≤ i →
  cdt_get (cdt_base_before lim mn i b) (Z.to_nat i) = cdt_get b (Z.to_nat i).
Proof. intros. unfold cdt_base_before. apply cdt_base_loop_above; lia. Qed.

Lemma cdt_base_exit lim mn mx i b :
  mn + 1 ≤ i → mx < i → (i ≤ mx + 1 ∨ i = mn + 1) →
  cdt_base_before lim mn i b = cdt_base_before lim mn (mx + 1) b.
Proof.
  intros ? ? [? | ->]; [replace i with (mx + 1) by lia; reflexivity|].
  rewrite !cdt_base_before_start by lia. done.
Qed.

(** * The Oracle function itself *)

Lemma cdt_perm_inner_take L a n j st :
  (j ≤ a)%nat → cdt_perm_inner (take a L) n j st = cdt_perm_inner L n j st.
Proof.
  induction j as [|j IH]; intros Hj; [done|].
  change (cdt_perm_inner (take a L) n (S j) st)
    with (cdt_perm_step (take a L) n (cdt_perm_inner (take a L) n j st) j).
  change (cdt_perm_inner L n (S j) st) with (cdt_perm_step L n (cdt_perm_inner L n j st) j).
  rewrite IH by lia. unfold cdt_perm_step. rewrite lookup_take_lt by lia. reflexivity.
Qed.

Lemma cdt_perm_outer_take L a mn k st :
  cdt_perm_outer (take a L) a mn k st = cdt_perm_outer L a mn k st.
Proof.
  induction k as [|k IH]; [done|].
  change (cdt_perm_outer (take a L) a mn (S k) st)
    with (cdt_perm_inner (take a L) (mn + k) a (cdt_perm_outer (take a L) a mn k st)).
  change (cdt_perm_outer L a mn (S k) st)
    with (cdt_perm_inner L (mn + k) a (cdt_perm_outer L a mn k st)).
  rewrite IH, cdt_perm_inner_take by lia. reflexivity.
Qed.

Lemma cdt_count_take L a i b : (i ≤ a)%nat → cdt_count (take a L) i b = cdt_count L i b.
Proof.
  induction i as [|i IH]; intros Hi; [done|].
  change (cdt_count (take a L) (S i) b) with (cdt_count_step (take a L) (cdt_count (take a L) i b) i).
  change (cdt_count L (S i) b) with (cdt_count_step L (cdt_count L i b) i).
  rewrite IH by lia. unfold cdt_count_step. rewrite lookup_take_lt by lia. reflexivity.
Qed.

(** [create_decode_tables] on the first [a] lengths is the C's loops on them, from 258 zeros. *)
Lemma cdt_oracle_loops L a mn mx :
  (a ≤ length L)%nat →
  create_decode_tables (take a L) mn mx = cdt_loops L a mn mx (replicate cdt_max_alpha_size 0).
Proof.
  intros Ha. unfold create_decode_tables. rewrite length_take, Nat.min_l by lia.
  unfold cdt_loops, cdt_perm_before. rewrite cdt_count_take, cdt_perm_outer_take by lia.
  reflexivity.
Qed.

Lemma cdt_oracle_perm L a mn mx :
  (a ≤ length L)%nat → dt_perm (create_decode_tables (take a L) mn mx) = (cdt_pst L a mn (mx + 1) 0).1.
Proof.
  intros. rewrite cdt_oracle_loops by done. rewrite cdt_pst_unseal. unfold cdt_loops, cdt_pst_def.
  reflexivity.
Qed.

Lemma cdt_oracle_limit L a mn mx :
  (a ≤ length L)%nat → dt_limit (create_decode_tables (take a L) mn mx) = (cdt_lst L a mn (mx + 1)).1.
Proof.
  intros. rewrite cdt_oracle_loops by done. rewrite cdt_lst_unseal. unfold cdt_lst_def.
  rewrite cdt_B_unseal. unfold cdt_loops, cdt_B_def. reflexivity.
Qed.

Lemma cdt_oracle_base L a mn mx :
  (a ≤ length L)%nat →
  dt_base (create_decode_tables (take a L) mn mx) =
    cdt_base_before (dt_limit (create_decode_tables (take a L) mn mx)) mn (mx + 1) (cdt_B L a).
Proof.
  intros. rewrite cdt_oracle_loops by done. rewrite cdt_B_unseal. unfold cdt_loops, cdt_B_def.
  reflexivity.
Qed.

(** [base] when the fix-up loop (huffman.c:198-199) is at [i], sealed: it reads the final
    [limit]. *)
Definition cdt_bst_def (L : list Z) (a : nat) (mn mx i : Z) : list Z :=
  cdt_base_before (cdt_lst L a mn (mx + 1)).1 mn i (cdt_B L a).
Definition cdt_bst_aux : seal (@cdt_bst_def). Proof. exists cdt_bst_def. reflexivity. Qed.
Definition cdt_bst := cdt_bst_aux.(unseal).
Lemma cdt_bst_unseal : cdt_bst = cdt_bst_def. Proof. exact cdt_bst_aux.(seal_eq). Qed.

Lemma cdt_bst_length L a mn mx i : length (cdt_bst L a mn mx i) = 23%nat.
Proof. rewrite cdt_bst_unseal. unfold cdt_bst_def. rewrite cdt_base_before_length. apply cdt_B_length. Qed.

Lemma cdt_bst_start L a mn mx i : i ≤ mn + 1 → cdt_bst L a mn mx i = cdt_B L a.
Proof. intros. rewrite cdt_bst_unseal. unfold cdt_bst_def. apply cdt_base_before_start. done. Qed.

Lemma cdt_bst_succ L a mn mx i :
  mn + 1 ≤ i →
  cdt_bst L a mn mx (i + 1) = cdt_base_step (cdt_lst L a mn (mx + 1)).1 (cdt_bst L a mn mx i) i.
Proof. intros. rewrite cdt_bst_unseal. unfold cdt_bst_def. apply cdt_base_before_succ. done. Qed.

(** The entry the C reads at [base[i]] is still the prefix sum. *)
Lemma cdt_bst_lookup_at L a mn mx i y :
  cdt_lens_ok L a → 0 ≤ mn → mn + 1 ≤ i → cdt_bst L a mn mx i !! Z.to_nat i = Some y → 0 ≤ y ≤ a.
Proof.
  intros HL Hmn Hi Hy. apply cdt_get_lookup in Hy. rewrite <- Hy.
  rewrite cdt_bst_unseal. unfold cdt_bst_def. rewrite cdt_base_before_above by done.
  apply cdt_B_bound. done.
Qed.

Lemma cdt_bst_exit L a mn mx i :
  (a ≤ length L)%nat → mn + 1 ≤ i → mx < i → (i ≤ mx + 1 ∨ i = mn + 1) →
  cdt_bst L a mn mx i = dt_base (create_decode_tables (take a L) mn mx).
Proof.
  intros. rewrite cdt_bst_unseal. unfold cdt_bst_def.
  rewrite (cdt_base_exit _ mn mx i) by done.
  rewrite cdt_oracle_base by done. rewrite cdt_oracle_limit by done. reflexivity.
Qed.

Lemma cdt_oracle_limit_length L mn mx :
  length (dt_limit (create_decode_tables L mn mx)) = 23%nat.
Proof.
  unfold create_decode_tables, cdt_loops. cbn [dt_limit].
  rewrite cdt_limit_before_length. cbn [fst]. apply length_replicate.
Qed.

Lemma cdt_oracle_base_length L mn mx :
  length (dt_base (create_decode_tables L mn mx)) = 23%nat.
Proof.
  unfold create_decode_tables, cdt_loops. cbn [dt_base].
  rewrite cdt_base_before_length, cdt_sums_before_length, cdt_count_length. apply length_replicate.
Qed.

Lemma cdt_oracle_perm_length L mn mx :
  length (dt_perm (create_decode_tables L mn mx)) = 258%nat.
Proof.
  unfold create_decode_tables, cdt_loops. cbn [dt_perm].
  rewrite cdt_perm_before_length. cbn [fst]. apply length_replicate.
Qed.

(** * The bounds as implications, for [lia]

    The context hook of cdt_rc.v adds these to the context of the arithmetic goals RefinedC's
    automation meets, one for each value the C has read ([H : l !! k = Some y]). The index [k] is
    whatever term the automation computed for it (for instance [Z.to_nat (Z.of_nat j)]), so each
    states the index it needs as an equation, for [lia] to check. *)

(** [perm[pp] = j] (huffman.c:183) writes in bounds: [pp < a]. *)
Lemma cdt_pst_write_bound_gen L a mn i (j k : nat) x :
  L !! k = Some x → (k = j → x = i → (j < a)%nat → (cdt_pst L a mn i j).2 < a).
Proof. intros Hk -> ->. apply cdt_pst_write_bound. done. Qed.

(** [base[length[i]+1]++] (huffman.c:186): the count read is at most [i]. *)
Lemma cdt_C_lookup_bound_imp L a (i : nat) m y :
  cdt_lens_ok L a → cdt_C L i !! m = Some y → ((i ≤ a)%nat → 0 ≤ y ≤ i).
Proof. intros HL Hy Hi. exact (cdt_C_lookup_bound L a i m y HL Hi Hy). Qed.

(** [base[i] += base[i-1]] (huffman.c:188): the sums read are in [0..a]. *)
Lemma cdt_S_lookup_bound_imp L a i m y :
  cdt_lens_ok L a → cdt_S L a i !! m = Some y → (i ≤ 23 → 0 ≤ y ≤ a).
Proof. intros HL Hy Hi. exact (cdt_S_lookup_bound L a i m y HL Hi Hy). Qed.

(** [vec += (base[i+1] - base[i]); limit[i] = vec-1; vec <<= 1;] (huffman.c:194-196): [vec]
    and the difference are non-negative, and their sum at most [258 * 2^21] = 541065216, so
    that doubling it stays below [2^31]. *)
Lemma cdt_lst_vec_lookup L a mn i k1 k2 y1 y2 :
  cdt_lens_ok L a → cdt_B L a !! k1 = Some y1 → cdt_B L a !! k2 = Some y2 →
  ((a ≤ 258)%nat → 0 ≤ mn → mn ≤ i → i ≤ 21 → k1 = Z.to_nat (i + 1) → k2 = Z.to_nat i →
   0 ≤ (cdt_lst L a mn i).2 ∧ 0 ≤ y1 - y2 ∧ (cdt_lst L a mn i).2 + (y1 - y2) ≤ 541065216).
Proof.
  intros HL H1 H2 Ha Hmn Hi Hi21 -> ->.
  apply cdt_get_lookup in H1, H2. subst y1 y2.
  pose proof (cdt_lst_vec_bound L a mn i HL Ha Hmn Hi Hi21) as (? & ? & ?).
  split; [done|]. split; [done|]. lia.
Qed.

(** [limit[i-1]] (huffman.c:199) is in [-1 .. 258 * 2^21 - 1]. *)
Lemma cdt_lst_lookup_bound_imp L a mn i m y :
  cdt_lens_ok L a → (cdt_lst L a mn i).1 !! m = Some y →
  ((a ≤ 258)%nat → 0 ≤ mn → i ≤ 22 → -1 ≤ y ≤ 541065215).
Proof. intros HL Hy Ha Hmn Hi. pose proof (cdt_lst_lookup_bound L a mn i m y HL Ha Hmn Hi Hy). lia. Qed.

(** [base[i]] read by the fix-up (huffman.c:199) is still a prefix sum, in [0..a]. *)
Lemma cdt_bst_lookup_imp L a mn mx i k y :
  cdt_lens_ok L a → cdt_bst L a mn mx i !! k = Some y →
  (0 ≤ mn → mn + 1 ≤ i → k = Z.to_nat i → 0 ≤ y ≤ a).
Proof. intros HL Hy Hmn Hi ->. exact (cdt_bst_lookup_at L a mn mx i y HL Hmn Hi Hy). Qed.

(** After [perm[pp] = j; pp++] (huffman.c:183), [pp] is one more. *)
Lemma cdt_pst_hit_pp L a mn i (j j' k : nat) x :
  L !! k = Some x → (k = j → x = i → j' = S j →
  (cdt_pst L a mn i j').2 = (cdt_pst L a mn i j).2 + 1).
Proof. intros Hk -> -> ->. rewrite cdt_pst_hit by done. done. Qed.

(** [cdt_pst_hit] and [cdt_pst_miss] at [j + 1], the form the loop invariant takes at the end of
    an inner pass. *)
Lemma cdt_pst_hit1 L a mn i (j : nat) :
  L !! j = Some i →
  cdt_pst L a mn i (j + 1) =
    (<[Z.to_nat (cdt_pst L a mn i j).2 := Z.of_nat j]> (cdt_pst L a mn i j).1,
     (cdt_pst L a mn i j).2 + 1).
Proof. intros. rewrite Nat.add_1_r. apply cdt_pst_hit. done. Qed.

Lemma cdt_pst_miss1 L a mn i (j : nat) x :
  L !! j = Some x → x ≠ i → cdt_pst L a mn i (j + 1) = cdt_pst L a mn i j.
Proof. intros. rewrite Nat.add_1_r. eapply cdt_pst_miss; eauto. Qed.

(** [cdt_C_succ] at [i + 1], the form of the count loop's invariant after a pass. *)
Lemma cdt_C_succ1 L (i : nat) x :
  L !! i = Some x →
  cdt_C L (i + 1) = <[Z.to_nat (x + 1) := cdt_get (cdt_C L i) (Z.to_nat (x + 1)) + 1]> (cdt_C L i).
Proof. intros. rewrite Nat.add_1_r. apply cdt_C_succ. done. Qed.

(** * Reading the arrays

    The automation states what the C read as [l !! k' = Some y]; the loop states use [cdt_get]
    and [!!!]. These convert, given [k = k'] (which [lia] checks: the indices are not always the
    same term). *)
Lemma cdt_get_at (l : list Z) (k k' : nat) y : l !! k' = Some y → k = k' → cdt_get l k = y.
Proof. intros H ->. apply cdt_get_lookup. done. Qed.

Lemma cdt_total_at (l : list Z) (k k' : nat) y : l !! k' = Some y → k = k' → l !!! k = y.
Proof. intros H ->. apply list_lookup_total_correct. done. Qed.

Lemma cdt_total_insert_same (l : list Z) (k k' : nat) w :
  k = k' → (k < length l)%nat → <[k := w]> l !!! k' = w.
Proof. intros -> ?. apply list_lookup_total_insert_eq. done. Qed.

Lemma cdt_total_insert_other (l : list Z) (k k' : nat) w :
  k ≠ k' → <[k := w]> l !!! k' = l !!! k'.
Proof. intros. apply list_lookup_total_insert_ne. done. Qed.
