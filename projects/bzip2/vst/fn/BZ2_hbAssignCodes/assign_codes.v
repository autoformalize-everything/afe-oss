(** The functional spec of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166), in Rocq: the same
    loops as [Bzip2.Oracle.Compress.Huffman.assignCodes] (oracle/Bzip2/Oracle/Compress/Huffman.lean),
    written once per loop so that loop invariants can name the state after [k] outer and [j]
    inner iterations. The state is [(code, vec)].

    Copied from the RefinedC experiment (PR #83, refinedc/src/proofs/hb_assign_codes/assign_codes.v)
    so that both Rocq experiments prove the same statement. The definitions and lemma statements
    are unchanged; only the imports differ (std++ and ssreflect instead of RefinedC's [typing],
    which re-exports them, with the coercion [Z.of_nat] that Caesium declares), [rw] is
    spelled [rewrite] (Rocq 9.1 has no ssreflect [rw]), and RefinedC's [ac_solve] tactic is left
    out. Three proof scripts needed small changes for that: [rewrite] puts a lemma's side
    condition first where [rw] puts it last ([ac_outer_vec]), does not unfold [Z.succ] when
    matching ([ac_outer_vec]), and std++ 1.12's [list_lookup_total_insert] has no [decide]
    ([ac_inner_hit]). *)
From Stdlib Require Import ssreflect.
From stdpp Require Import prelude.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** One pass of the inner loop at index [i]: a symbol of length [n] gets the next code. *)
Definition ac_step (L : list Z) (n : Z) (st : list Z * Z) (i : nat) : list Z * Z :=
  match L !! i with
  | Some x => if bool_decide (x = n) then (<[i := st.2]> st.1, st.2 + 1) else st
  | None => st
  end.

(** The first [j] passes of the inner loop, for length [n]. *)
Fixpoint ac_inner (L : list Z) (n : Z) (j : nat) (st : list Z * Z) : list Z * Z :=
  match j with
  | O => st
  | S j => ac_step L n (ac_inner L n j st) j
  end.

(** The first [k] passes of the outer loop over [a] symbols, from length [mn]: each runs the
    inner loop for length [mn + k], then shifts [vec] left by one. *)
Fixpoint ac_outer (L : list Z) (a : nat) (mn : Z) (k : nat) (st : list Z * Z) : list Z * Z :=
  match k with
  | O => st
  | S k => let st' := ac_inner L (mn + k) a (ac_outer L a mn k st) in (st'.1, st'.2 ≪ 1)
  end.

(** The state when the outer loop reaches length [n]: [n - mn] passes done. The loop invariants
    use this form, so that RefinedC finds the state from the value of the C variable [n]. *)
Definition ac_before (L : list Z) (a : nat) (mn n : Z) (st : list Z * Z) : list Z * Z :=
  ac_outer L a mn (Z.to_nat (n - mn)) st.

(** [assignCodes length minLen maxLen] of the Lean Oracle: start from zeros. *)
Definition assign_codes (L : list Z) (mn mx : Z) : list Z :=
  (ac_before L (length L) mn (mx + 1) (replicate (length L) 0, 0)).1.

(** * Facts for the loop invariants *)

Lemma ac_step_length L n st i : length (ac_step L n st i).1 = length st.1.
Proof. rewrite /ac_step. repeat case_match => //=. by rewrite length_insert. Qed.

Lemma ac_inner_length L n j st : length (ac_inner L n j st).1 = length st.1.
Proof. induction j => //=. by rewrite ac_step_length. Qed.

Lemma ac_outer_length L a mn k st : length (ac_outer L a mn k st).1 = length st.1.
Proof. induction k => //=. by rewrite ac_inner_length. Qed.

Lemma ac_before_length L a mn n st : length (ac_before L a mn n st).1 = length st.1.
Proof. apply ac_outer_length. Qed.

Lemma ac_inner_succ L n j st : ac_inner L n (j + 1) st = ac_step L n (ac_inner L n j st) j.
Proof. by rewrite Nat.add_1_r. Qed.

(** A symbol of the current length gets the current [vec] as its code. *)
Lemma ac_inner_hit L n j st :
  L !! j = Some n → (j < length st.1)%nat →
  (ac_inner L n (j + 1) st).1 !!! j = (ac_inner L n j st).2.
Proof.
  move => Hj ?. rewrite ac_inner_succ /ac_step Hj bool_decide_true //=.
  rewrite list_lookup_total_insert // ac_inner_length; lia.
Qed.

Lemma ac_before_mn L a mn st : ac_before L a mn mn st = st.
Proof. by rewrite /ac_before Z.sub_diag. Qed.

Lemma ac_before_succ L a mn n st :
  mn ≤ n →
  ac_before L a mn (n + 1) st =
    ((ac_inner L n a (ac_before L a mn n st)).1, (ac_inner L n a (ac_before L a mn n st)).2 ≪ 1).
Proof.
  move => ?. rewrite /ac_before.
  replace (Z.to_nat (n + 1 - mn)) with (S (Z.to_nat (n - mn))) by lia. simpl.
  by replace (mn + Z.of_nat (Z.to_nat (n - mn))) with n by lia.
Qed.

Lemma ac_step_vec L n st i : st.2 ≤ (ac_step L n st i).2 ≤ st.2 + 1.
Proof. rewrite /ac_step. repeat case_match => //=; lia. Qed.

Lemma ac_inner_vec L n j st : st.2 ≤ (ac_inner L n j st).2 ≤ st.2 + j.
Proof. induction j => /=; [lia|]. pose proof (ac_step_vec L n (ac_inner L n j st) j). lia. Qed.

(** [vec] after [k] outer passes is at most [a * (2^(k+1) - 2)]: each pass adds at most [a],
    then doubles. *)
Lemma ac_outer_vec L a mn k c :
  0 ≤ (ac_outer L a mn k (c, 0)).2 ≤ a * (2 ^ (k + 1) - 2).
Proof.
  induction k as [|k IH] => /=; [lia|].
  pose proof (ac_inner_vec L (mn + k) a (ac_outer L a mn k (c, 0))) as H.
  rewrite Z.shiftl_mul_pow2; [lia|].
  replace (Z.of_nat (S k) + 1) with (Z.succ (Z.of_nat k + 1)) by lia.
  rewrite Z.pow_succ_r; [lia|]. nia.
Qed.

(** In the inner loop ([mn ≤ n ≤ mx ≤ 20], [a ≤ 258]) [vec] stays below [258 * (2^21 - 1)],
    so neither [vec++] nor [vec <<= 1] overflows an [Int32]. *)
Lemma ac_vec_bound L a mn n j c :
  0 ≤ mn → mn ≤ n → n ≤ 20 → (j ≤ a)%nat → (a ≤ 258)%nat →
  0 ≤ (ac_inner L n j (ac_before L a mn n (c, 0))).2 ≤ 258 * (2 ^ 21 - 1).
Proof.
  move => ?????. rewrite /ac_before.
  pose proof (ac_outer_vec L a mn (Z.to_nat (n - mn)) c) as Ho.
  pose proof (ac_inner_vec L n j (ac_outer L a mn (Z.to_nat (n - mn)) (c, 0))) as Hi.
  assert (2 ^ (Z.to_nat (n - mn) + 1) ≤ 2 ^ 21).
  { apply Z.pow_le_mono_r; lia. }
  nia.
Qed.
