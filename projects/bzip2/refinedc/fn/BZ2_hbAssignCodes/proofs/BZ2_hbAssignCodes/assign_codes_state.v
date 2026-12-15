(** The state of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166) at its loop heads, in terms of
    the Oracle function [assign_codes] ([Bzip2Spec.AssignCodes], rocqspec/theories/AssignCodes.v),
    and the lemmas that take it one step. Pure Rocq on std++, like [Bzip2Spec.AssignCodes]: nothing
    about C or RefinedC (assign_codes.v has that).

    The C writes [code[i]] only when [length[i]] is the current [n], and never reads [code]. So at
    a loop head (outer loop at [n], inner loop at [j]) its [vec] is the Oracle's, and its [code]
    holds the Oracle's code at the cells written so far ([ac_written]) and whatever the caller left
    at the others ([ac_code] says [None] there). *)
From stdpp Require Import prelude.
From Bzip2Spec Require Import AssignCodes.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** The Oracle's state [(code, vec)] when the C's outer loop is at length [n] and its inner loop
    at symbol [j]: [n - mn] outer passes over [a] symbols, then [j] inner ones, from the Oracle's
    own start (all codes [0], [vec = 0]). The C's [vec] is its [.2]. *)
Definition ac_state (L : list Z) (a : nat) (mn n : Z) (j : nat) : list Z * Z :=
  ac_inner L n j (ac_before L a mn n (replicate a 0, 0)).

(** Whether the C has written [code[i]] by then: [length[i]] is in [[mn, n)], or it is [n] and
    the inner loop is past [i]. *)
Definition ac_written (L : list Z) (mn n : Z) (j i : nat) : bool :=
  match L !! i with
  | Some x => bool_decide (mn ≤ x < n ∨ (x = n ∧ (i < j)%nat))
  | None => false
  end.

(** The C's [code] then: the Oracle's code at the cells written, [None] at the others. *)
Definition ac_code (L : list Z) (a : nat) (mn n : Z) (j : nat) : list (option Z) :=
  imap (λ i x, if ac_written L mn n j i then Some x else None) (ac_state L a mn n j).1.

(** * One step of each loop *)

Lemma ac_state_length L a mn n j : length (ac_state L a mn n j).1 = a.
Proof. unfold ac_state. rewrite ac_inner_length, ac_before_length. apply length_replicate. Qed.

Lemma ac_code_length L a mn n j : length (ac_code L a mn n j) = a.
Proof. unfold ac_code. rewrite length_imap. apply ac_state_length. Qed.

Lemma ac_code_lookup L a mn n j i :
  ac_code L a mn n j !! i =
    (λ x, if ac_written L mn n j i then Some x else None) <$> (ac_state L a mn n j).1 !! i.
Proof. unfold ac_code. apply list_lookup_imap. Qed.

Lemma ac_state_mn L a mn : ac_state L a mn mn 0 = (replicate a 0, 0).
Proof. unfold ac_state. simpl. apply ac_before_mn. Qed.

Lemma ac_state_succ L a mn n j :
  ac_state L a mn n (j + 1) = ac_step L n (ac_state L a mn n j) j.
Proof. unfold ac_state. apply ac_inner_succ. Qed.

(** An inner pass at a symbol of length [n]: [code[j] = vec; vec++]. *)
Lemma ac_state_hit L a mn n j :
  L !! j = Some n →
  ac_state L a mn n (j + 1) =
    (<[j := (ac_state L a mn n j).2]> (ac_state L a mn n j).1, (ac_state L a mn n j).2 + 1).
Proof.
  intros Hj. rewrite ac_state_succ. unfold ac_step. rewrite Hj, bool_decide_true by done.
  reflexivity.
Qed.

(** An inner pass at any other symbol changes nothing. *)
Lemma ac_state_miss L a mn n j :
  L !! j ≠ Some n → ac_state L a mn n (j + 1) = ac_state L a mn n j.
Proof.
  intros Hj. rewrite ac_state_succ. unfold ac_step.
  destruct (L !! j) as [x|]; [|done]. rewrite bool_decide_false; [done|].
  intros ->. done.
Qed.

(** The end of an outer pass: [vec <<= 1], and [n] moves on. *)
Lemma ac_state_next L a mn n :
  mn ≤ n →
  ac_state L a mn (n + 1) 0 = ((ac_state L a mn n a).1, (ac_state L a mn n a).2 ≪ 1).
Proof. intros. unfold ac_state. simpl. apply ac_before_succ. done. Qed.

Lemma ac_written_mn L mn i : ac_written L mn mn 0 i = false.
Proof. unfold ac_written. destruct (L !! i); [|done]. apply bool_decide_false. lia. Qed.

Lemma ac_written_other L mn n j i :
  i ≠ j → ac_written L mn n (j + 1) i = ac_written L mn n j i.
Proof.
  intros. unfold ac_written. destruct (L !! i); [|done].
  apply bool_decide_ext. split; intros; lia.
Qed.

Lemma ac_written_hit L mn n j : L !! j = Some n → ac_written L mn n (j + 1) j = true.
Proof. intros Hj. unfold ac_written. rewrite Hj. apply bool_decide_true. lia. Qed.

Lemma ac_written_miss L mn n j :
  L !! j ≠ Some n → ac_written L mn n (j + 1) j = ac_written L mn n j j.
Proof.
  intros Hj. unfold ac_written. destruct (L !! j) as [x|]; [|done].
  assert (x ≠ n) by (intros ->; done). apply bool_decide_ext. split; intros; lia.
Qed.

Lemma ac_written_next L mn n a i :
  mn ≤ n → (i < a)%nat → ac_written L mn (n + 1) 0 i = ac_written L mn n a i.
Proof.
  intros. unfold ac_written. destruct (L !! i); [|done].
  apply bool_decide_ext. split; intros; lia.
Qed.

(** Before the loops nothing is written. *)
Lemma ac_code_mn L a mn : ac_code L a mn mn 0 = replicate a None.
Proof.
  unfold ac_code. rewrite ac_state_mn. simpl.
  rewrite (imap_ext _ (λ _ _, None)).
  - change (λ _ : nat, λ _ : Z, @None Z) with (@const (Z → option Z) nat (λ _, None)).
    rewrite imap_const, fmap_replicate. done.
  - intros i x _. rewrite ac_written_mn. done.
Qed.

(** [code[j] = vec] at a symbol of length [n]. *)
Lemma ac_code_hit L a mn n j :
  L !! j = Some n → (j < a)%nat →
  ac_code L a mn n (j + 1) = <[j := Some (ac_state L a mn n j).2]> (ac_code L a mn n j).
Proof.
  intros Hj Ha. apply list_eq. intros i.
  destruct (decide (i = j)) as [->|Hne].
  - rewrite list_lookup_insert_eq by (rewrite ac_code_length; done).
    rewrite ac_code_lookup, ac_state_hit, ac_written_hit by done. simpl.
    rewrite list_lookup_insert_eq by (rewrite ac_state_length; done). done.
  - rewrite list_lookup_insert_ne by done. rewrite !ac_code_lookup, ac_state_hit by done.
    simpl. rewrite list_lookup_insert_ne by done. rewrite ac_written_other by done. done.
Qed.

Lemma ac_code_hit_lookup L a mn n j :
  L !! j = Some n → (j < a)%nat →
  ac_code L a mn n (j + 1) !!! j = Some (ac_state L a mn n j).2.
Proof.
  intros. rewrite ac_code_hit by done. rewrite list_lookup_total_alt.
  rewrite list_lookup_insert_eq by (rewrite ac_code_length; done). done.
Qed.

(** Nothing written at any other symbol. *)
Lemma ac_code_miss L a mn n j :
  L !! j ≠ Some n → ac_code L a mn n (j + 1) = ac_code L a mn n j.
Proof.
  intros Hj. unfold ac_code. rewrite ac_state_miss by done.
  apply imap_ext. intros i x _. destruct (decide (i = j)) as [->|Hne].
  - rewrite ac_written_miss by done. done.
  - rewrite ac_written_other by done. done.
Qed.

(** The outer loop's next pass starts with the [code] the inner loop ended with. *)
Lemma ac_code_next L a mn n :
  mn ≤ n → ac_code L a mn (n + 1) 0 = ac_code L a mn n a.
Proof.
  intros. unfold ac_code. rewrite ac_state_next by done. simpl.
  apply imap_ext. intros i x Hx.
  apply lookup_lt_Some in Hx. rewrite ac_state_length in Hx.
  rewrite (ac_written_next _ _ _ a) by done. done.
Qed.

(** [vec] stays in [Int32] (round 0's bound, from the Oracle's start). *)
Lemma ac_state_vec L a mn n j :
  0 ≤ mn → mn ≤ n → n ≤ 20 → (j ≤ a)%nat → (a ≤ 258)%nat →
  0 ≤ (ac_state L a mn n j).2 ≤ 258 * (2 ^ 21 - 1).
Proof. intros. unfold ac_state. apply ac_vec_bound; done. Qed.

(** * The end: the Oracle's result *)

(** The C's loops over the first [a] symbols of [L] are the Oracle's over [take a L]. *)
Lemma ac_step_take L a n st i : (i < a)%nat → ac_step (take a L) n st i = ac_step L n st i.
Proof. intros. unfold ac_step. rewrite lookup_take_lt by done. done. Qed.

Lemma ac_inner_take L a n j st : (j ≤ a)%nat → ac_inner (take a L) n j st = ac_inner L n j st.
Proof.
  induction j as [|j IH]; intros; simpl; [done|].
  rewrite IH by lia. apply ac_step_take. lia.
Qed.

Lemma ac_outer_take L a mn k st : ac_outer (take a L) a mn k st = ac_outer L a mn k st.
Proof. induction k as [|k IH]; simpl; [done|]. rewrite IH, ac_inner_take by lia. done. Qed.

Lemma assign_codes_length Ls mn mx : length (assign_codes Ls mn mx) = length Ls.
Proof. unfold assign_codes. rewrite ac_before_length. apply length_replicate. Qed.

(** [assign_codes] of the first [a] lengths is the code of the Oracle's state at [n = mx + 1]. *)
Lemma assign_codes_take L a mn mx :
  (a ≤ length L)%nat →
  assign_codes (take a L) mn mx = (ac_state L a mn (mx + 1) 0).1.
Proof.
  intros. unfold assign_codes, ac_state, ac_before. rewrite length_take, Nat.min_l by done.
  simpl. rewrite ac_outer_take. done.
Qed.

Lemma ac_written_end L mn mx i x :
  L !! i = Some x → ac_written L mn (mx + 1) 0 i = bool_decide (mn ≤ x ≤ mx).
Proof. intros Hx. unfold ac_written. rewrite Hx. apply bool_decide_ext. split; intros; lia. Qed.

(** When the outer loop ends ([n = mx + 1]), [code] holds [assign_codes] of the first [a] lengths
    at every symbol whose length is in [[mn, mx]], and nothing new elsewhere. *)
Lemma ac_code_end L a mn mx :
  (a ≤ length L)%nat →
  ac_code L a mn (mx + 1) 0 =
    zip_with (λ l x, if bool_decide (mn ≤ l ≤ mx) then Some x else None)
      (take a L) (assign_codes (take a L) mn mx).
Proof.
  intros Ha. rewrite assign_codes_take by done. apply list_eq. intros i.
  rewrite ac_code_lookup, lookup_zip_with, lookup_take.
  case_decide as Hi.
  - destruct (lookup_lt_is_Some_2 L i) as [x Hx]; [lia|].
    destruct (lookup_lt_is_Some_2 (ac_state L a mn (mx + 1) 0).1 i) as [c Hc].
    { rewrite ac_state_length. done. }
    rewrite Hx, Hc. simpl. rewrite (ac_written_end L mn mx i x Hx). done.
  - rewrite lookup_ge_None_2; [done|]. rewrite ac_state_length. lia.
Qed.
