(** The Rocq copy of [Bzip2.Oracle.Decompress.Huffman.createDecodeTables]
    (oracle/Bzip2/Oracle/Decompress/Huffman.lean), the Oracle function of
    [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200).

    [create_decode_tables] is the Oracle function itself: [create_decode_tables L mn mx] is
    [createDecodeTables length minLen maxLen], with [L] the code lengths and the result the
    Oracle's [Tables] ([decode_tables]: [limit], [base], [perm], [minLen]).

    The definitions are the Oracle's loops, which are the C's, one Rocq function per loop, so that
    a loop invariant can name the state when the C's loop variable has a given value (as
    [ac_before] of AssignCodes.v does):
    - [perm] (huffman.c:180-183): [cdt_perm_before L a mn i (perm, pp)] when the outer loop
      reaches length [i], [cdt_perm_inner] for the first [j] passes of the inner loop;
    - the counts in [base] (huffman.c:186): [cdt_count L i base] after the first [i] symbols;
    - the prefix sums (huffman.c:188): [cdt_sums_before i base] when the loop reaches [i];
    - [limit] (huffman.c:191-197): [cdt_limit_before B mn i (limit, vec)] when it reaches [i];
    - the fix-up of [base] (huffman.c:198-199): [cdt_base_before lim mn i base] likewise.
    [cdt_loops L a mn mx p] is the tables these leave, on the first [a] lengths of [L], with
    [perm] holding [p] on entry and [limit] and [base] 23 zeros, which is what the C's clearing
    loops (huffman.c:185, 190) leave in arrays of [BZ_MAX_CODE_LEN] = 23 entries.
    [create_decode_tables] is [cdt_loops] from the Oracle's initial state: [a] the number of
    lengths (the Oracle's [alphaSize] is [length.size]) and [perm] 258 zeros. The C leaves the
    entries of [perm] past the symbols of lengths [mn..mx] as they were, the Oracle 0.

    Where the copy is written differently from the Lean, computing the same:
    - Numbers are [Z]: the Oracle's [Int] ([limit], [base], [vec]) and [Nat] ([perm], [pp],
      [minLen], [maxLen], indices); neither wraps, and nothing here does. The lengths are a
      [list Z] holding the bytes of the Oracle's [Array UInt8].
    - The doubling is the C's [x << 1] (huffman.c:196, 199), [x ≪ 1], where the Oracle writes
      [x * 2]: the same on every [Z] ([cdt_shiftl_1]).
    - [base] and [limit] are read with [cdt_get], the Oracle's [a[i]!]: 0 past the end, where
      std++'s [!!!] on [Z] gives 1. Within the C's preconditions (every length at most 21,
      [0 ≤ minLen], [maxLen ≤ 21], at most 258 lengths, [perm] at least as long as that) no read
      or write is past the end.
    - [length] is read with [!!] and a match, as [ac_step] does: within [a ≤ length L] the
      [None] case does not occur.
    [createDecodeTables] calls no other Oracle function, so no other copy is imported.

    The file builds without warnings on Rocq 9.1.1 with std++ 1.12.0 (the VST track's versions and
    the extraction's). For Rocq 9.3.0 with std++ dev (the RefinedC track's) it keeps to what
    AssignCodes.v builds with there (rocqspec/README.md, "Rocq versions"): plain Ltac, the
    coercion [Z.of_nat] declared here, and of std++ the tactics [done] and [case_match], the
    list operations by their definitions, and one lemma, [length_insert].

    trial/difffuzz/BZ2_hbCreateDecodeTables.c checks [create_decode_tables] and [cdt_loops]
    against the Lean Oracle, through their extraction to OCaml (extraction/CreateDecodeTables.v). *)
From stdpp Require Import prelude.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** [BZ_MAX_CODE_LEN] (bzlib_private.h:116), the Oracle's [maxCodeLen]: the entries of [limit]
    and [base]. *)
Definition cdt_max_code_len : nat := 23.

(** [BZ_MAX_ALPHA_SIZE] (bzlib_private.h:115), the Oracle's [maxAlphaSize]: the entries of the
    Oracle's [perm]. *)
Definition cdt_max_alpha_size : nat := 258.

(** The Oracle's [a[i]!] on an [Array Int]: entry [i], or [default] = 0 past the end. *)
Definition cdt_get (l : list Z) (i : nat) : Z :=
  match l !! i with
  | Some x => x
  | None => 0
  end.

(** * [perm] (huffman.c:180-183) *)

(** One pass of the inner loop at index [j]: a symbol of length [n] is the next entry of
    [perm]. The state is [(perm, pp)]. *)
Definition cdt_perm_step (L : list Z) (n : Z) (st : list Z * Z) (j : nat) : list Z * Z :=
  match L !! j with
  | Some x =>
      if bool_decide (x = n) then (<[Z.to_nat st.2 := Z.of_nat j]> st.1, st.2 + 1) else st
  | None => st
  end.

(** The first [j] passes of the inner loop, for length [n]. *)
Fixpoint cdt_perm_inner (L : list Z) (n : Z) (j : nat) (st : list Z * Z) : list Z * Z :=
  match j with
  | O => st
  | S j => cdt_perm_step L n (cdt_perm_inner L n j st) j
  end.

(** The first [k] passes of the outer loop over [a] symbols, from length [mn]: each runs the
    inner loop for length [mn + k]. *)
Fixpoint cdt_perm_outer (L : list Z) (a : nat) (mn : Z) (k : nat) (st : list Z * Z)
    : list Z * Z :=
  match k with
  | O => st
  | S k => cdt_perm_inner L (mn + k) a (cdt_perm_outer L a mn k st)
  end.

(** The state when the outer loop reaches length [i]: [i - mn] passes done. *)
Definition cdt_perm_before (L : list Z) (a : nat) (mn i : Z) (st : list Z * Z) : list Z * Z :=
  cdt_perm_outer L a mn (Z.to_nat (i - mn)) st.

(** * The counts (huffman.c:186): [base[length[i] + 1]++] *)

(** The pass for symbol [i]: the Oracle's [base.modify (length[i]!.toNat + 1) (· + 1)], which
    changes nothing past the end, as [<[_ := _]>] does not. *)
Definition cdt_count_step (L : list Z) (b : list Z) (i : nat) : list Z :=
  match L !! i with
  | Some x => <[Z.to_nat (x + 1) := cdt_get b (Z.to_nat (x + 1)) + 1]> b
  | None => b
  end.

(** The first [i] passes. *)
Fixpoint cdt_count (L : list Z) (i : nat) (b : list Z) : list Z :=
  match i with
  | O => b
  | S i => cdt_count_step L (cdt_count L i b) i
  end.

(** * The prefix sums (huffman.c:188): [base[i] += base[i-1]] for [i] in [1..22] *)

Definition cdt_sum_step (b : list Z) (i : nat) : list Z :=
  <[i := cdt_get b i + cdt_get b (i - 1)]> b.

(** The first [k] passes: [i] = 1 to [k]. *)
Fixpoint cdt_sums (k : nat) (b : list Z) : list Z :=
  match k with
  | O => b
  | S k => cdt_sum_step (cdt_sums k b) (S k)
  end.

(** The array when the loop reaches [i]: [i - 1] passes done. *)
Definition cdt_sums_before (i : Z) (b : list Z) : list Z := cdt_sums (Z.to_nat (i - 1)) b.

(** * [limit] (huffman.c:191-197) *)

(** The pass for length [i], on the prefix sums [B]. The state is [(limit, vec)]. *)
Definition cdt_limit_step (B : list Z) (st : list Z * Z) (i : Z) : list Z * Z :=
  let vec := st.2 + (cdt_get B (Z.to_nat (i + 1)) - cdt_get B (Z.to_nat i)) in
  (<[Z.to_nat i := vec - 1]> st.1, vec ≪ 1).

(** The first [k] passes, from length [mn]. *)
Fixpoint cdt_limit_loop (B : list Z) (mn : Z) (k : nat) (st : list Z * Z) : list Z * Z :=
  match k with
  | O => st
  | S k => cdt_limit_step B (cdt_limit_loop B mn k st) (mn + k)
  end.

(** The state when the loop reaches length [i]: [i - mn] passes done. *)
Definition cdt_limit_before (B : list Z) (mn i : Z) (st : list Z * Z) : list Z * Z :=
  cdt_limit_loop B mn (Z.to_nat (i - mn)) st.

(** * The fix-up of [base] (huffman.c:198-199) *)

(** The pass for length [i], with [lim] the finished [limit]. *)
Definition cdt_base_step (lim : list Z) (b : list Z) (i : Z) : list Z :=
  <[Z.to_nat i := ((cdt_get lim (Z.to_nat (i - 1)) + 1) ≪ 1) - cdt_get b (Z.to_nat i)]> b.

(** The first [k] passes, from length [mn + 1]. *)
Fixpoint cdt_base_loop (lim : list Z) (mn : Z) (k : nat) (b : list Z) : list Z :=
  match k with
  | O => b
  | S k => cdt_base_step lim (cdt_base_loop lim mn k b) (mn + 1 + k)
  end.

(** The array when the loop reaches length [i]: [i - (mn + 1)] passes done. *)
Definition cdt_base_before (lim : list Z) (mn i : Z) (b : list Z) : list Z :=
  cdt_base_loop lim mn (Z.to_nat (i - (mn + 1))) b.

(** * The tables *)

(** The Oracle's [Tables]. *)
Record decode_tables := mk_decode_tables {
  dt_limit : list Z;
  dt_base : list Z;
  dt_perm : list Z;
  dt_min_len : Z;
}.

(** The tables the loops leave with [minLen] = [mn] and [maxLen] = [mx], on the first [a]
    lengths of [L], when [perm] holds [p] on entry and [limit] and [base] are 23 zeros
    (huffman.c:185, 190). *)
Definition cdt_loops (L : list Z) (a : nat) (mn mx : Z) (p : list Z) : decode_tables :=
  let B := cdt_sums_before cdt_max_code_len (cdt_count L a (replicate cdt_max_code_len 0)) in
  let lim := (cdt_limit_before B mn (mx + 1) (replicate cdt_max_code_len 0, 0)).1 in
  {| dt_limit := lim;
     dt_base := cdt_base_before lim mn (mx + 1) B;
     dt_perm := (cdt_perm_before L a mn (mx + 1) (p, 0)).1;
     dt_min_len := mn |}.

(** [createDecodeTables length minLen maxLen] of the Lean Oracle: [alphaSize] is the number of
    lengths, [perm] starts as 258 zeros. *)
Definition create_decode_tables (L : list Z) (mn mx : Z) : decode_tables :=
  cdt_loops L (length L) mn mx (replicate cdt_max_alpha_size 0).

(** * Facts for the loop invariants *)

(** The Oracle's [x * 2] is the C's [x << 1]. *)
Lemma cdt_shiftl_1 (x : Z) : x ≪ 1 = x * 2.
Proof. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

(** In bounds, [cdt_get] is std++'s [!!!], as it is VST's [Znth]. *)
Lemma cdt_get_lookup_total (l : list Z) (i : nat) : (i < length l)%nat → cdt_get l i = l !!! i.
Proof.
  revert i. induction l as [|y l IH]; intros [|i] ?; simpl in *; try lia; try done.
  apply IH. lia.
Qed.

Lemma cdt_get_lookup (l : list Z) (i : nat) (x : Z) : l !! i = Some x → cdt_get l i = x.
Proof. intros H. unfold cdt_get. rewrite H. done. Qed.

Lemma cdt_get_insert_here (l : list Z) (i : nat) (x : Z) :
  (i < length l)%nat → cdt_get (<[i := x]> l) i = x.
Proof.
  revert i. induction l as [|y l IH]; intros [|i] ?; simpl in *; try lia; try done.
  apply IH. lia.
Qed.

Lemma cdt_get_insert_ne (l : list Z) (i j : nat) (x : Z) :
  i ≠ j → cdt_get (<[i := x]> l) j = cdt_get l j.
Proof.
  revert i j. induction l as [|y l IH]; intros [|i] [|j] ?; simpl in *; try lia; try done.
  apply IH. lia.
Qed.

(** ** The arrays keep their length *)

Lemma cdt_perm_step_length L n st j : length (cdt_perm_step L n st j).1 = length st.1.
Proof. unfold cdt_perm_step. repeat case_match; simpl; rewrite ?length_insert; done. Qed.

Lemma cdt_perm_inner_length L n j st : length (cdt_perm_inner L n j st).1 = length st.1.
Proof. induction j; simpl; [done|]. rewrite cdt_perm_step_length. done. Qed.

Lemma cdt_perm_outer_length L a mn k st : length (cdt_perm_outer L a mn k st).1 = length st.1.
Proof. induction k; simpl; [done|]. rewrite cdt_perm_inner_length. done. Qed.

Lemma cdt_perm_before_length L a mn i st : length (cdt_perm_before L a mn i st).1 = length st.1.
Proof. apply cdt_perm_outer_length. Qed.

Lemma cdt_count_step_length L b i : length (cdt_count_step L b i) = length b.
Proof. unfold cdt_count_step. case_match; rewrite ?length_insert; done. Qed.

Lemma cdt_count_length L i b : length (cdt_count L i b) = length b.
Proof. induction i; simpl; [done|]. rewrite cdt_count_step_length. done. Qed.

Lemma cdt_sum_step_length b i : length (cdt_sum_step b i) = length b.
Proof. unfold cdt_sum_step. rewrite length_insert. done. Qed.

Lemma cdt_sums_length k b : length (cdt_sums k b) = length b.
Proof. induction k; simpl; [done|]. rewrite cdt_sum_step_length. done. Qed.

Lemma cdt_sums_before_length i b : length (cdt_sums_before i b) = length b.
Proof. apply cdt_sums_length. Qed.

Lemma cdt_limit_step_length B st i : length (cdt_limit_step B st i).1 = length st.1.
Proof. unfold cdt_limit_step. simpl. rewrite length_insert. done. Qed.

Lemma cdt_limit_loop_length B mn k st : length (cdt_limit_loop B mn k st).1 = length st.1.
Proof.
  induction k as [|k IH]; [done|].
  transitivity (length (cdt_limit_loop B mn k st).1); [apply cdt_limit_step_length|done].
Qed.

Lemma cdt_limit_before_length B mn i st : length (cdt_limit_before B mn i st).1 = length st.1.
Proof. apply cdt_limit_loop_length. Qed.

Lemma cdt_base_step_length lim b i : length (cdt_base_step lim b i) = length b.
Proof. unfold cdt_base_step. rewrite length_insert. done. Qed.

Lemma cdt_base_loop_length lim mn k b : length (cdt_base_loop lim mn k b) = length b.
Proof. induction k; simpl; [done|]. rewrite cdt_base_step_length. done. Qed.

Lemma cdt_base_before_length lim mn i b : length (cdt_base_before lim mn i b) = length b.
Proof. apply cdt_base_loop_length. Qed.

(** ** One pass more, or none

    For each loop: the state where it starts (or at any value up to there, so that an empty
    range [mn > mx] is covered) and the state one pass on. *)

Lemma cdt_perm_inner_succ L n j st :
  cdt_perm_inner L n (j + 1) st = cdt_perm_step L n (cdt_perm_inner L n j st) j.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma cdt_perm_before_start L a mn i st : i ≤ mn → cdt_perm_before L a mn i st = st.
Proof. intros. unfold cdt_perm_before. replace (Z.to_nat (i - mn)) with O by lia. done. Qed.

Lemma cdt_perm_before_succ L a mn i st :
  mn ≤ i →
  cdt_perm_before L a mn (i + 1) st = cdt_perm_inner L i a (cdt_perm_before L a mn i st).
Proof.
  intros. unfold cdt_perm_before.
  replace (Z.to_nat (i + 1 - mn)) with (S (Z.to_nat (i - mn))) by lia. simpl.
  replace (mn + Z.of_nat (Z.to_nat (i - mn))) with i by lia. reflexivity.
Qed.

Lemma cdt_count_succ L i b : cdt_count L (i + 1) b = cdt_count_step L (cdt_count L i b) i.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma cdt_sums_before_start i b : i ≤ 1 → cdt_sums_before i b = b.
Proof. intros. unfold cdt_sums_before. replace (Z.to_nat (i - 1)) with O by lia. done. Qed.

Lemma cdt_sums_before_succ i b :
  1 ≤ i → cdt_sums_before (i + 1) b = cdt_sum_step (cdt_sums_before i b) (Z.to_nat i).
Proof.
  intros. unfold cdt_sums_before.
  replace (Z.to_nat (i + 1 - 1)) with (S (Z.to_nat (i - 1))) by lia. simpl.
  replace (S (Z.to_nat (i - 1))) with (Z.to_nat i) by lia. reflexivity.
Qed.

Lemma cdt_limit_before_start B mn i st : i ≤ mn → cdt_limit_before B mn i st = st.
Proof. intros. unfold cdt_limit_before. replace (Z.to_nat (i - mn)) with O by lia. done. Qed.

Lemma cdt_limit_before_succ B mn i st :
  mn ≤ i → cdt_limit_before B mn (i + 1) st = cdt_limit_step B (cdt_limit_before B mn i st) i.
Proof.
  intros. unfold cdt_limit_before.
  replace (Z.to_nat (i + 1 - mn)) with (S (Z.to_nat (i - mn))) by lia. simpl.
  replace (mn + Z.of_nat (Z.to_nat (i - mn))) with i by lia. reflexivity.
Qed.

Lemma cdt_base_before_start lim mn i b : i ≤ mn + 1 → cdt_base_before lim mn i b = b.
Proof.
  intros. unfold cdt_base_before. replace (Z.to_nat (i - (mn + 1))) with O by lia. done.
Qed.

Lemma cdt_base_before_succ lim mn i b :
  mn + 1 ≤ i →
  cdt_base_before lim mn (i + 1) b = cdt_base_step lim (cdt_base_before lim mn i b) i.
Proof.
  intros. unfold cdt_base_before.
  replace (Z.to_nat (i + 1 - (mn + 1))) with (S (Z.to_nat (i - (mn + 1)))) by lia. simpl.
  replace (mn + 1 + Z.of_nat (Z.to_nat (i - (mn + 1)))) with i by lia. reflexivity.
Qed.
