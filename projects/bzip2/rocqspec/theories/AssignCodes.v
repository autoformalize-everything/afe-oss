(** The Rocq copy of [Bzip2.Oracle.Compress.Huffman.assignCodes]
    (oracle/Bzip2/Oracle/Compress/Huffman.lean), the Oracle function of [BZ2_hbAssignCodes]
    (upstream/huffman.c:152-166): the same loops, written once per loop so that loop invariants
    can name the state after [k] outer and [j] inner iterations. The state is [(code, vec)].

    Copied from round 0 (PR #83's refinedc/src/proofs/hb_assign_codes/assign_codes.v, which
    PR #103 copied as vst/proof/assign_codes.v). The definitions and lemma statements are
    unchanged. What differs:
    - the import is std++'s prelude, not RefinedC's [typing] (which re-exports it, with the
      coercion [Z.of_nat] that Caesium declares: declared here locally);
    - RefinedC's [ac_solve] tactic stays with the RefinedC track;
    - [ac_inner_hit] goes through the local lemma [lookup_total_insert_here], because std++ 1.12
      and std++ dev state [list_lookup_total_insert] differently;
    - the proofs are in plain Ltac, not ssreflect: Rocq 9.3 deprecates ssreflect's [rewrite] in
      favour of [rw], which Rocq 9.1 does not have.
    The file builds on Rocq 9.1.1 with std++ 1.12.0 (the VST track) and on Rocq 9.3.0 with
    std++ dev.2026-11-27 (the RefinedC track), without warnings.

    trial/difffuzz/BZ2_hbAssignCodes.c checks [assign_codes] and [ac_before] against the Lean
    Oracle, through their extraction to OCaml (extraction/AssignCodes.v). *)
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
    use this form, so that a prover finds the state from the value of the C variable [n]. *)
Definition ac_before (L : list Z) (a : nat) (mn n : Z) (st : list Z * Z) : list Z * Z :=
  ac_outer L a mn (Z.to_nat (n - mn)) st.

(** [assignCodes length minLen maxLen] of the Lean Oracle: start from zeros. *)
Definition assign_codes (L : list Z) (mn mx : Z) : list Z :=
  (ac_before L (length L) mn (mx + 1) (replicate (length L) 0, 0)).1.

(** * Facts for the loop invariants *)

Lemma ac_step_length L n st i : length (ac_step L n st i).1 = length st.1.
Proof. unfold ac_step. repeat case_match; simpl; rewrite ?length_insert; done. Qed.

Lemma ac_inner_length L n j st : length (ac_inner L n j st).1 = length st.1.
Proof. induction j; simpl; [done|]. rewrite ac_step_length. done. Qed.

Lemma ac_outer_length L a mn k st : length (ac_outer L a mn k st).1 = length st.1.
Proof. induction k; simpl; [done|]. rewrite ac_inner_length. done. Qed.

Lemma ac_before_length L a mn n st : length (ac_before L a mn n st).1 = length st.1.
Proof. apply ac_outer_length. Qed.

Lemma ac_inner_succ L n j st : ac_inner L n (j + 1) st = ac_step L n (ac_inner L n j st) j.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

(** [list_lookup_total_insert] of std++ 1.12, proved here so that the file does not depend on
    how a std++ version states it. *)
Lemma lookup_total_insert_here (l : list Z) (i : nat) (x : Z) :
  (i < length l)%nat → <[i := x]> l !!! i = x.
Proof.
  revert i. induction l as [|y l IH]; intros [|i] ?; simpl in *; try lia; try done.
  apply IH. lia.
Qed.

(** A symbol of the current length gets the current [vec] as its code. *)
Lemma ac_inner_hit L n j st :
  L !! j = Some n → (j < length st.1)%nat →
  (ac_inner L n (j + 1) st).1 !!! j = (ac_inner L n j st).2.
Proof.
  intros Hj ?. rewrite ac_inner_succ. unfold ac_step. rewrite Hj, bool_decide_true by done.
  simpl. apply lookup_total_insert_here. rewrite ac_inner_length. lia.
Qed.

Lemma ac_before_mn L a mn st : ac_before L a mn mn st = st.
Proof. unfold ac_before. rewrite Z.sub_diag. reflexivity. Qed.

Lemma ac_before_succ L a mn n st :
  mn ≤ n →
  ac_before L a mn (n + 1) st =
    ((ac_inner L n a (ac_before L a mn n st)).1, (ac_inner L n a (ac_before L a mn n st)).2 ≪ 1).
Proof.
  intros. unfold ac_before.
  replace (Z.to_nat (n + 1 - mn)) with (S (Z.to_nat (n - mn))) by lia. simpl.
  replace (mn + Z.of_nat (Z.to_nat (n - mn))) with n by lia. reflexivity.
Qed.

Lemma ac_step_vec L n st i : st.2 ≤ (ac_step L n st i).2 ≤ st.2 + 1.
Proof. unfold ac_step. repeat case_match; simpl; lia. Qed.

Lemma ac_inner_vec L n j st : st.2 ≤ (ac_inner L n j st).2 ≤ st.2 + j.
Proof. induction j; simpl; [lia|]. pose proof (ac_step_vec L n (ac_inner L n j st) j). lia. Qed.

(** [vec] after [k] outer passes is at most [a * (2^(k+1) - 2)]: each pass adds at most [a],
    then doubles. *)
Lemma ac_outer_vec L a mn k c :
  0 ≤ (ac_outer L a mn k (c, 0)).2 ≤ a * (2 ^ (k + 1) - 2).
Proof.
  induction k as [|k IH]; simpl; [lia|].
  pose proof (ac_inner_vec L (mn + k) a (ac_outer L a mn k (c, 0))) as H.
  rewrite Z.shiftl_mul_pow2 by lia.
  replace (Z.of_nat (S k) + 1) with (Z.succ (Z.of_nat k + 1)) by lia.
  rewrite Z.pow_succ_r by lia. nia.
Qed.

(** In the inner loop ([mn ≤ n ≤ mx ≤ 20], [a ≤ 258]) [vec] stays below [258 * (2^21 - 1)],
    so neither [vec++] nor [vec <<= 1] overflows an [Int32]. *)
Lemma ac_vec_bound L a mn n j c :
  0 ≤ mn → mn ≤ n → n ≤ 20 → (j ≤ a)%nat → (a ≤ 258)%nat →
  0 ≤ (ac_inner L n j (ac_before L a mn n (c, 0))).2 ≤ 258 * (2 ^ 21 - 1).
Proof.
  intros. unfold ac_before.
  pose proof (ac_outer_vec L a mn (Z.to_nat (n - mn)) c) as Ho.
  pose proof (ac_inner_vec L n j (ac_outer L a mn (Z.to_nat (n - mn)) (c, 0))) as Hi.
  assert (2 ^ (Z.to_nat (n - mn) + 1) ≤ 2 ^ 21).
  { apply Z.pow_le_mono_r; lia. }
  nia.
Qed.
