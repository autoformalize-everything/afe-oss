(** The Rocq copy of [Bzip2.Oracle.Compress.MainSort.gt]
    (oracle/Bzip2/Oracle/Compress/MainSort.lean:25-54), the Oracle function of [mainGtU]
    (upstream/blocksort.c:345-469). [gt] is private to its Lean module: the Lean proofs reach it
    with [open private gt from Bzip2.Oracle.Compress.MainSort] (trial/oracle-map.tsv), the
    fuzzer by its compiled symbol (trial/difffuzz/ffi/Bzip2/DiffFuzz/mainGtU.lean).

    [main_gt block quadrant n a b budget] is the Oracle function itself:
    [gt block quadrant n a b budget]. [block] and [quadrant] hold the [n] entries of the block
    and the 34 overshoot entries after them. [main_gt] compares what they hold from the place
    [a] on with what they hold from [b] on (under [mainSort]'s invariants, the rotations of the
    block that start there), and returns whether the first is the greater, and the work budget
    left: [budget], less one per round that ran to its end. These are the C's result and the
    value it leaves in [*budget]. [gt] calls no other Oracle function, so no other copy is
    imported.

    The definitions are [gt]'s loops, one Rocq function per loop. Each gives the rest of the
    computation from the C's variables, so that a proof can state its invariant as
    "[main_gt] of the arguments = the rest from the current variables" (as [ac_before] of
    AssignCodes.v names the state by the value of the C's [n]):
    - [mgt_cmp12 block m i j]: the first twelve comparisons (MainSort.lean:31-36;
      blocksort.c:360-406), [m] of them still to do, from the places [i] and [j];
    - [mgt_cmp8 block quadrant m i j]: the eight comparisons of a round (MainSort.lean:40-48;
      blocksort.c:412-458), [m] of them still to do;
    - [mgt_loop block quadrant n i j k budget]: the C's do-while loop (MainSort.lean:39-53;
      blocksort.c:410-466) entered with [i1 = i], [i2 = j], [k] and [*budget = budget], up to
      its result. A round that finds no difference brings the places that went past the end
      back into the block ([mgt_wrap]) and lowers [k] by 8 and [budget] by 1. The loop ends
      once [k] is negative, with "not greater" (MainSort.lean:54; blocksort.c:468).
      [mgt_rounds] is the same loop with a fuel. [mgt_loop] gives it [Z.to_nat (k / 8) + 1]
      rounds, as many as the loop can run from [k] (one if [k < 8]), so the fuel never runs
      out.
    [main_gt] is [mgt_cmp12 block 12 a b], then [mgt_loop] from [a + 12], [b + 12], [n + 8] and
    [budget]. [mgt_cmp12_S], [mgt_cmp8_S] and [mgt_loop_unfold] take one step of each.

    Where the copy is written differently from the Lean, computing the same:
    - Numbers are [Z]: the Oracle's bytes ([UInt8] of a [ByteArray], read with [toNat]), its
      quadrant values, [n], [a], [b] and the places ([Nat]s), and [k] and [budget] ([Int]s).
      No operation of [gt] wraps around: the places grow by 1, and lose [n] only where they are
      at least [n] ([Nat] subtraction does not truncate there); [k] and [budget] are [Int]s.
      So on the Oracle's arguments ([n], [a], [b] and the entries not negative) the [Z]s are
      the Oracle's numbers.
    - [block.get! i] and [quadrant[i]!] are [mgt_get]: entry [i], or [default] = 0 past the
      end. Under the C's preconditions (below) no read is past the end.
    - [x != y] and [x > y] are [bool_decide (x ≠ y)] and [bool_decide (x > y)].
    - The places advance by one per comparison. [mgt_cmp12] and [mgt_cmp8] advance them in the
      recursive call, so a round that finds no difference ends at [i + 8] and [j + 8].
    - Lean's [repeat] has no bound. [mgt_rounds] has a fuel, which [mgt_loop] makes large
      enough (above).

    For [mainGtU] to have no undefined behaviour and to return
    [(main_gt block quadrant nblock i1 i2 budget).1] (True is [true]), leaving
    [*budget = (main_gt block quadrant nblock i1 i2 budget).2], a proof assumes, in the C's
    variables (trial/difffuzz/mainGtU.c keeps every one):
    - [8 ≤ nblock] and [nblock + 8 ≤ 2^31 - 1]: [k = nblock + 8] is an [Int32]
      (blocksort.c:408). [nblock ≥ 8] keeps the reads in the arrays (next point). Every caller
      has [nblock ≥ 10000]: [BZ2_blockSort] sorts a shorter block with [fallbackSort]
      (blocksort.c:1044-1045), and calls [mainSort] only otherwise (blocksort.c:1068);
    - [0 ≤ i1 ≤ nblock + 14], [0 ≤ i2 ≤ nblock + 14], and [i1 ≠ i2] (blocksort.c:358).
      [mainSimpleSort] calls it on [ptr[j-h] + d] and [v + d] (blocksort.c:514-515, 528-529,
      542-543): a place of the block plus a depth [d ≤ 15], since [mainQSort3] goes one deeper
      ([d + 1], blocksort.c:692, 704) only while [d ≤ 14] (blocksort.c:649-650).
      The twelve comparisons then end at most at [nblock + 26]. A round from a place of at most
      [nblock + 26] reads up to [nblock + 33], and with [nblock ≥ 8] it ends at most at
      [nblock + 26] again ([mgt_wrap_range]). Both bounds are tight: with [nblock = 7], or a
      start of [nblock + 15], a run of equal rotations reads [block[nblock + 34]];
    - [block] holds [nblock + 34] bytes, so [length block = nblock + 34] and every entry is in
      [0, 255]; [quadrant] holds [nblock + 34] [UInt16]s, so its entries are in [0, 65535];
    - [-2^31 + nblock / 8 + 2 ≤ budget ≤ 2^31 - 1]: [*budget] is an [Int32] and falls by one
      per round, at most [nblock / 8 + 2] times ([main_gt_budget]), so [( *budget)--] does not
      overflow.
    Under these every read is in [0, nblock + 34), and no C variable wraps or overflows: [i1]
    and [i2] stay in [0, nblock + 34] (they reach [nblock + 34] only at the end of a round,
    before they are brought back into the block), so below [2^32]; [k] stays in
    [-8, nblock + 8].

    The file builds without warnings on Rocq 9.1.1 with std++ 1.12.0 (the VST track's
    versions, and the extraction's). It has not been compiled on Rocq 9.3.0 with std++ dev (the
    RefinedC track's; rocqspec/README.md, "Rocq versions"), for want of that image here. For
    it, the proofs are in plain Ltac and use of std++ only [bool_decide] and the list lookup
    [!!], by their definitions (as AssignCodes.v and AddPairToBlock.v do), and the tactic
    [case_bool_decide], which the RefinedC track's own proofs use
    (refinedc/fn/BZ2_hbCreateDecodeTables/proofs/BZ2_hbCreateDecodeTables/cdt_facts.v). The
    lemmas they use are the Rocq stdlib's ([Z.div_add], [Z.div_pos]), with [lia].

    trial/difffuzz/mainGtU.c checks [main_gt] against the Lean Oracle and against [mainGtU]
    itself, through its extraction to OCaml (extraction/Gt.v). *)
From stdpp Require Import prelude.
Local Open Scope Z_scope.

(** * The Oracle's reads *)

(** [block.get! i] and [quadrant[i]!] (MainSort.lean:32-33, 41-45): entry [i] of [l], or the
    default 0 past its end. *)
Definition mgt_get (l : list Z) (i : Z) : Z :=
  match l !! Z.to_nat i with
  | Some x => x
  | None => 0
  end.

(** * [gt]'s loops (MainSort.lean:27-54; blocksort.c:345-469) *)

(** The first twelve comparisons (MainSort.lean:31-36; blocksort.c:360-406), [m] of them still
    to do, from the places [i] and [j]: [Some (x > y)] at the first place where the bytes [x]
    and [y] differ, [None] if the [m] places all hold equal bytes. *)
Fixpoint mgt_cmp12 (block : list Z) (m : nat) (i j : Z) : option bool :=
  match m with
  | O => None
  | S m =>
      let x := mgt_get block i in
      let y := mgt_get block j in
      if bool_decide (x ≠ y) then Some (bool_decide (x > y))
      else mgt_cmp12 block m (i + 1) (j + 1)
  end.

(** The eight comparisons of a round (MainSort.lean:40-48; blocksort.c:412-458), [m] of them
    still to do, from the places [i] and [j]. At each place, the bytes and then the quadrant
    values: [Some] the answer at the first that differ, [None] if all [m] places agree. *)
Fixpoint mgt_cmp8 (block quadrant : list Z) (m : nat) (i j : Z) : option bool :=
  match m with
  | O => None
  | S m =>
      let x := mgt_get block i in
      let y := mgt_get block j in
      if bool_decide (x ≠ y) then Some (bool_decide (x > y))
      else
        let qx := mgt_get quadrant i in
        let qy := mgt_get quadrant j in
        if bool_decide (qx ≠ qy) then Some (bool_decide (qx > qy))
        else mgt_cmp8 block quadrant m (i + 1) (j + 1)
  end.

(** A place that went past the end of the block brought back into it (MainSort.lean:49-50;
    blocksort.c:460-461). *)
Definition mgt_wrap (n i : Z) : Z := if bool_decide (i >= n) then i - n else i.

(** The rounds (MainSort.lean:39-53; blocksort.c:410-466), from the places [i] and [j], with
    [k] and [budget], for at most [fuel] rounds. A round answers if its comparisons do;
    otherwise the places move on by 8 and are brought back into the block, [k] falls by 8 and
    [budget] by 1, and the rounds end, with "not greater", once [k] is negative. *)
Fixpoint mgt_rounds (block quadrant : list Z) (n : Z) (fuel : nat) (i j k budget : Z) :
    bool * Z :=
  match fuel with
  | O => (false, budget)
  | S fuel =>
      match mgt_cmp8 block quadrant 8 i j with
      | Some r => (r, budget)
      | None =>
          let i := mgt_wrap n (i + 8) in
          let j := mgt_wrap n (j + 8) in
          let k := k - 8 in
          let budget := budget - 1 in
          if bool_decide (k < 0) then (false, budget)
          else mgt_rounds block quadrant n fuel i j k budget
      end
  end.

(** The C's do-while loop (blocksort.c:410-466) entered with [i1 = i], [i2 = j], [k] and
    [*budget = budget], up to [mainGtU]'s result and the budget it leaves. From [k] the loop
    runs at most [k / 8 + 1] rounds (one if [k < 8]), the fuel given here. *)
Definition mgt_loop (block quadrant : list Z) (n i j k budget : Z) : bool * Z :=
  mgt_rounds block quadrant n (S (Z.to_nat (k / 8))) i j k budget.

(** [gt block quadrant n a b budget] (MainSort.lean:27-54), the Oracle function of [mainGtU]:
    the twelve comparisons from [a] and [b], then the rounds from [a + 12] and [b + 12], with
    [k = n + 8]. *)
Definition main_gt (block quadrant : list Z) (n a b budget : Z) : bool * Z :=
  match mgt_cmp12 block 12 a b with
  | Some r => (r, budget)
  | None => mgt_loop block quadrant n (a + 12) (b + 12) (n + 8) budget
  end.

(** * Facts for the proofs *)

(** [mgt_get] is the stdlib's [nth] with default 0, which VST's [Znth] unfolds to on a place
    that is not negative. *)
Lemma mgt_get_nth (l : list Z) (i : Z) : mgt_get l i = nth (Z.to_nat i) l 0.
Proof.
  unfold mgt_get. generalize (Z.to_nat i). clear i.
  induction l as [|y l IH]; intros [|i]; simpl;
    [reflexivity|reflexivity|reflexivity|apply IH].
Qed.

(** One of the twelve comparisons: the C's [c1 = block[i1]; c2 = block[i2];
    if (c1 != c2) return (c1 > c2); i1++; i2++;]. *)
Lemma mgt_cmp12_S block m i j :
  mgt_cmp12 block (S m) i j =
    if bool_decide (mgt_get block i ≠ mgt_get block j)
    then Some (bool_decide (mgt_get block i > mgt_get block j))
    else mgt_cmp12 block m (i + 1) (j + 1).
Proof. reflexivity. Qed.

(** One of the eight comparisons of a round, with the quadrant values after the bytes. *)
Lemma mgt_cmp8_S block quadrant m i j :
  mgt_cmp8 block quadrant (S m) i j =
    if bool_decide (mgt_get block i ≠ mgt_get block j)
    then Some (bool_decide (mgt_get block i > mgt_get block j))
    else if bool_decide (mgt_get quadrant i ≠ mgt_get quadrant j)
    then Some (bool_decide (mgt_get quadrant i > mgt_get quadrant j))
    else mgt_cmp8 block quadrant m (i + 1) (j + 1).
Proof. reflexivity. Qed.

Lemma mgt_rounds_S block quadrant n fuel i j k budget :
  mgt_rounds block quadrant n (S fuel) i j k budget =
    match mgt_cmp8 block quadrant 8 i j with
    | Some r => (r, budget)
    | None =>
        if bool_decide (k - 8 < 0) then (false, budget - 1)
        else mgt_rounds block quadrant n fuel (mgt_wrap n (i + 8)) (mgt_wrap n (j + 8)) (k - 8)
               (budget - 1)
    end.
Proof. reflexivity. Qed.

(** From [k ≥ 8] the loop runs one round more than from [k - 8]. *)
Lemma mgt_fuel_succ (k : Z) : 0 ≤ k - 8 → Z.to_nat (k / 8) = S (Z.to_nat ((k - 8) / 8)).
Proof.
  intros Hk.
  assert (Hd : k / 8 = (k - 8) / 8 + 1).
  { rewrite <- Z.div_add by lia. f_equal. lia. }
  assert (0 ≤ (k - 8) / 8) by (apply Z.div_pos; lia).
  rewrite Hd. lia.
Qed.

(** One pass of the do-while loop, from any [k]: the eight comparisons, and if none answers,
    [i1] and [i2] brought back into the block, [k -= 8], [( *budget)--], and the loop again
    while [k >= 0] (blocksort.c:410-466). *)
Lemma mgt_loop_unfold block quadrant n i j k budget :
  mgt_loop block quadrant n i j k budget =
    match mgt_cmp8 block quadrant 8 i j with
    | Some r => (r, budget)
    | None =>
        if bool_decide (k - 8 < 0) then (false, budget - 1)
        else mgt_loop block quadrant n (mgt_wrap n (i + 8)) (mgt_wrap n (j + 8)) (k - 8)
               (budget - 1)
    end.
Proof.
  unfold mgt_loop at 1. rewrite mgt_rounds_S.
  destruct (mgt_cmp8 block quadrant 8 i j); [reflexivity|].
  case_bool_decide; [reflexivity|].
  unfold mgt_loop. rewrite (mgt_fuel_succ k) by lia. reflexivity.
Qed.

(** [main_gt] is the twelve comparisons, then the loop with [k = n + 8]. *)
Lemma main_gt_unfold block quadrant n a b budget :
  main_gt block quadrant n a b budget =
    match mgt_cmp12 block 12 a b with
    | Some r => (r, budget)
    | None => mgt_loop block quadrant n (a + 12) (b + 12) (n + 8) budget
    end.
Proof. reflexivity. Qed.

(** The places stay in the arrays: from a place of at most [n + 26], a round reads up to
    [n + 33] and, if [n ≥ 8], ends at a place of at most [n + 26] again. *)
Lemma mgt_wrap_range n i : 8 ≤ n → 0 ≤ i ≤ n + 26 → 0 ≤ mgt_wrap n (i + 8) ≤ n + 26.
Proof. intros. unfold mgt_wrap. case_bool_decide; lia. Qed.

(** Each round lowers the budget by one: by at most [fuel] in all. *)
Lemma mgt_rounds_budget block quadrant n fuel i j k budget :
  budget - Z.of_nat fuel ≤ (mgt_rounds block quadrant n fuel i j k budget).2 ≤ budget.
Proof.
  revert i j k budget. induction fuel as [|fuel IH]; intros i j k budget; [simpl; lia|].
  rewrite mgt_rounds_S. destruct (mgt_cmp8 block quadrant 8 i j); [simpl; lia|].
  case_bool_decide; [simpl; lia|].
  specialize (IH (mgt_wrap n (i + 8)) (mgt_wrap n (j + 8)) (k - 8) (budget - 1)). lia.
Qed.

(** [mainGtU] lowers [*budget] by at most [n / 8 + 2]: one per round of the loop, which runs
    at most [(n + 8) / 8 + 1] rounds. *)
Lemma main_gt_budget block quadrant n a b budget :
  0 ≤ n → budget - (n / 8 + 2) ≤ (main_gt block quadrant n a b budget).2 ≤ budget.
Proof.
  intros Hn.
  assert (Hd : (n + 8) / 8 = n / 8 + 1).
  { rewrite <- Z.div_add by lia. f_equal. }
  assert (Hp : 0 ≤ n / 8) by (apply Z.div_pos; lia).
  unfold main_gt. destruct (mgt_cmp12 block 12 a b); [simpl; lia|].
  unfold mgt_loop.
  pose proof (mgt_rounds_budget block quadrant n (S (Z.to_nat ((n + 8) / 8))) (a + 12) (b + 12)
                (n + 8) budget) as Hr.
  rewrite Hd in Hr |- *. lia.
Qed.
