(** Tactics for the side conditions of the RefinedC proof of [mainGtU]
    (upstream/blocksort.c:345-469), which mgt_rc.v hands to RefinedC. This file does not load
    ssreflect (RefinedC's [typing] does), so [rewrite] here is Rocq's own, with [in H] and
    [by tac]. *)
From stdpp Require Import prelude.
From bzip2rc.fn.mainGtU.mainGtU Require Export mgt_facts.
Local Open Scope Z_scope.

(** * Hooks that mgt_rc.v fills in

    They need RefinedC's definitions, which this file does not load. [mgt_thin_rc] clears
    RefinedC's bookkeeping and the range facts it keeps for every [i1 + 1] it computed, which
    follow from the parameters' bounds. [mgt_int_facts] puts the values of [min_int] and
    [max_int] of the C's integer types in the context, and unfolds [x ∈ it] in the goal, so
    that [lia] can read them. *)
Ltac mgt_thin_rc := idtac.
Ltac mgt_int_facts := idtac.

(** * The context as RefinedC leaves it

    A comparison that is false, such as [i1 >= nblock], is left as [(i ?= n) = Lt], which [lia]
    does not read; [mgt_cmp_hyps] gives it back its [Z] form, which is the same term by the
    definitions of [Z.lt], [Z.gt], [Z.ge] and [Z.le]. *)
Ltac mgt_cmp_hyps :=
  repeat match goal with
  | H : (?a ?= ?b) = Lt |- _ => change (a < b) in H
  | H : (?a ?= ?b) = Gt |- _ => change (a > b) in H
  | H : (?a ?= ?b) ≠ Lt |- _ => change (a >= b) in H
  | H : (?a ?= ?b) ≠ Gt |- _ => change (a <= b) in H
  end.

(** * A small context for [lia]

    A path through the C reads up to 32 entries of [block] and [quadrant] (the loop's body,
    block "#14" of mgt_proof.v), and RefinedC keeps, for each, the lookup
    [l !! Z.to_nat i = Some y], the range of [y] (once per type it had) and
    [Z.to_nat i < length l]; and for each [i1++], the range of the new [i1]. A side
    condition about the places or about [k] needs none of them, and [lia] (with [zify]) is slow
    in a context of hundreds of facts, and leaves a proof term as large. [mgt_thin] clears every
    value read that the goal does not mention, with all the facts about it ([clear dependent]),
    and the facts about places that follow from the bounds of [a], [b], [nblock] and the
    arrays' lengths. What is left is the parameters' bounds, the block invariant's, the branch
    conditions on places and on [k], and the facts about the values the goal mentions. *)
Ltac mgt_thin_values :=
  repeat match goal with
  | H : _ !! _ = Some ?y |- _ =>
      is_var y;
      lazymatch goal with |- context [y] => fail | _ => clear dependent y end
  end.

Ltac mgt_thin :=
  mgt_thin_values;
  repeat match goal with
  | H : (Z.to_nat _ < length _)%nat |- _ => clear H
  end;
  mgt_thin_rc.

Ltac mgt_lia := solve [mgt_cmp_hyps; mgt_thin; mgt_int_facts; rewrite ?length_fmap; lia].

(** * Inserts in the arrays' types

    A read of [block[i]] leaves the array, behind its pointer, as
    [array u8 (<[Z.to_nat i := y @ int u8]> (B `at_type` int u8))], with one more insert after
    each read, where [B !! Z.to_nat i = Some y]. mgt_rc.v removes them when the array goes back
    into the context. [mgt_array_norm] proves the equation that needs, [tys = f <$> B]: it moves
    the inserts inside the [fmap] ([list_fmap_insert]) and removes them, the innermost first,
    with [list_insert_id] and the reads' lookups. It fails on a list without inserts. *)
Ltac mgt_ins_lookup :=
  lazymatch goal with
  | |- ?l !! ?k = Some ?x =>
      first [ assumption
            | match goal with
              | H : l !! ?k' = Some x |- _ =>
                  replace k with k' by (f_equal; lia); exact H
              end ]
  end.

Ltac mgt_ins_base t := lazymatch t with <[_ := _]> ?t' => mgt_ins_base t' | _ => t end.

Ltac mgt_clean_goal :=
  repeat match goal with
  | |- context [<[?k := ?x]> ?l] =>
      lazymatch l with context [<[_ := _]> _] => fail | _ => idtac end;
      rewrite (list_insert_id l k x) by mgt_ins_lookup
  end.

Ltac mgt_array_norm :=
  lazymatch goal with
  | |- ?tys = _ =>
      lazymatch tys with <[_ := _]> _ => idtac end;
      let b := mgt_ins_base tys in
      transitivity b;
      [rewrite <- ?list_fmap_insert; mgt_clean_goal; reflexivity | reflexivity]
  end.

(** * Evaluating [main_gt] along a path of the C

    A side condition about [main_gt B Q n a b bv] holds at the end of a path through the C: the
    path has read the entries of [block] and [quadrant] ([B !! Z.to_nat i = Some x]) and has
    taken branches on them ([x = y], [x ≠ y], [n ≤ i], ...). [mgt_eval E] takes the equation
    [E : main_gt ... = R] (a block invariant's, mgt_proof.v, or [main_gt_start] on the path from
    the function's start) and rewrites [R] one C step
    at a time with the step lemmas of mgt_facts.v, until it is the state the path ends in. The
    places in [R] are the same terms as the indices of the C's reads ([main_gt_start] and the
    step lemmas write [i + 1] as the C's [i1++] does), so the reads are found syntactically;
    [lia] is only a fallback. *)

(** The right side of the equation [E]. *)
Ltac rhs_of E := lazymatch type of E with _ = ?R => R end.

(** The value the C read at place [i] of [l]. *)
Ltac mgt_val l i :=
  match goal with
  | H : l !! Z.to_nat i = Some ?x |- _ => x
  | H : l !! Z.to_nat ?k = Some ?x |- _ => let _ := constr:(ltac:(mgt_lia) : i = k) in x
  end.

Ltac mgt_lookup :=
  lazymatch goal with
  | |- ?l !! Z.to_nat ?i = Some ?x =>
      first [ assumption
            | match goal with
              | H : l !! Z.to_nat ?k = Some x |- _ =>
                  replace (Z.to_nat i) with (Z.to_nat k) by (f_equal; mgt_lia); exact H
              end ]
  end.

(** The branch the path took on [x] and [y]: first from its branch conditions as they are in the
    context ([x = y] after [subst] is [x] twice), then with [lia]. *)
Ltac mgt_eq_fast := first [ reflexivity | assumption | symmetry; assumption ].
Ltac mgt_neq_fast := first [ assumption | apply not_eq_sym; assumption ].

Ltac mgt_cmp12_step E :=
  let R := rhs_of E in
  lazymatch R with
  | context [mgt_cmp12 ?B (S ?m) ?i ?j] =>
      let x := mgt_val B i in
      let y := mgt_val B j in
      first [ rewrite (mgt_cmp12_eq B m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_eq_fast]
            | rewrite (mgt_cmp12_ne B m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_neq_fast]
            | rewrite (mgt_cmp12_eq B m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_lia]
            | rewrite (mgt_cmp12_ne B m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_lia] ]
  | context [mgt_cmp12 ?B O ?i ?j] => change (mgt_cmp12 B O i j) with (@None bool) in E
  end.

(** At a place where the bytes are equal the C reads the quadrant values too. *)
Ltac mgt_cmp8_eq_step E B Q m i j x y :=
  let s := mgt_val Q i in
  let t := mgt_val Q j in
  first [ rewrite (mgt_cmp8_eq B Q m i j x y s t) in E;
            [|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lookup|mgt_eq_fast|mgt_eq_fast]
        | rewrite (mgt_cmp8_qne B Q m i j x y s t) in E;
            [|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lookup|mgt_eq_fast|mgt_neq_fast]
        | rewrite (mgt_cmp8_eq B Q m i j x y s t) in E;
            [|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lia|mgt_lia]
        | rewrite (mgt_cmp8_qne B Q m i j x y s t) in E;
            [|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lookup|mgt_lia|mgt_lia] ].

Ltac mgt_cmp8_step E :=
  let R := rhs_of E in
  lazymatch R with
  | context [mgt_cmp8 ?B ?Q (S ?m) ?i ?j] =>
      let x := mgt_val B i in
      let y := mgt_val B j in
      first [ rewrite (mgt_cmp8_ne B Q m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_neq_fast]
            | mgt_cmp8_eq_step E B Q m i j x y
            | rewrite (mgt_cmp8_ne B Q m i j x y) in E; [|mgt_lookup|mgt_lookup|mgt_lia] ]
  | context [mgt_cmp8 ?B ?Q O ?i ?j] => change (mgt_cmp8 B Q O i j) with (@None bool) in E
  end.

(** [while (k >= 0)] once the sign of [k] is known. *)
Ltac mgt_sign := first [ assumption | mgt_lia ].
Ltac mgt_cond_step E :=
  let R := rhs_of E in
  lazymatch R with
  | context [mgt_cond ?B ?Q ?n ?i ?j ?k ?bu] =>
      first [ rewrite (mgt_cond_nonneg B Q n i j k bu) in E by mgt_sign
            | rewrite (mgt_cond_neg B Q n i j k bu) in E by mgt_sign ]
  end.

(** A round, once the path has read its first place. *)
Ltac mgt_loop_step E :=
  let R := rhs_of E in
  lazymatch R with
  | context [mgt_loop ?B ?Q ?n ?i ?j ?k ?bu] =>
      lazymatch i with context [mgt_wrap] => fail | _ => idtac end;
      let _ := mgt_val B i in
      rewrite (mgt_loop_round B Q n i j k bu) in E
  end.

Ltac mgt_eval E :=
  repeat first [ mgt_cmp12_step E
               | mgt_cmp8_step E
               | progress (cbn iota beta in E)
               | mgt_cond_step E
               | mgt_loop_step E ].

(** The equation to evaluate: the block invariant's, or on the path from the function's start
    [main_gt]'s first step. *)
Ltac mgt_start E B Q n a b bv :=
  first [ match goal with H : main_gt B Q n a b bv = _ |- _ => pose proof H as E end
        | pose proof (main_gt_start B Q n a b bv) as E ].

(** [if (i1 >= nblock) i1 -= nblock;] for the places at the end of a round. *)
Ltac mgt_wrap_solve :=
  lazymatch goal with
  | |- mgt_wrap ?n ?i = _ =>
      first [ rewrite (mgt_wrap_ge n i) by mgt_lia | rewrite (mgt_wrap_lt n i) by mgt_lia ];
      first [ reflexivity | mgt_lia ]
  | |- _ = mgt_wrap ?n ?i =>
      first [ rewrite (mgt_wrap_ge n i) by mgt_lia | rewrite (mgt_wrap_lt n i) by mgt_lia ];
      first [ reflexivity | mgt_lia ]
  end.

Ltac mgt_finish :=
  cbn [fst snd];
  first [ reflexivity
        | f_equal; first [ reflexivity | mgt_wrap_solve | mgt_lia ] ].

(** A side condition about [main_gt]: the precondition on the final budget, which the block
    invariants carry, or a fact about the result, which holds by evaluating [main_gt] along
    its path. *)
Ltac mgt_solve_gt :=
  mgt_cmp_hyps;
  lazymatch goal with
  | |- context [main_gt ?B ?Q ?n ?a ?b ?bv] =>
      first [ assumption
            | let E := fresh "E" in
              mgt_start E B Q n a b bv;
              mgt_eval E; rewrite E; clear E;
              mgt_finish ]
  end.

(** [( *budget)--] (blocksort.c:464) at the end of a round that ran to its end: the budget [c] it
    lowers is above the Oracle's final budget, which the precondition bounds below by [min_int
    i32]. Evaluating [main_gt] along the path gives a final budget of [mgt_cond ... (c - 1)] or
    [mgt_loop ... (c - 1)], at most [c - 1] ([mgt_cond_budget_le], [mgt_loop_budget_le]). *)
Ltac mgt_budget :=
  mgt_cmp_hyps;
  match goal with
  | Hb : _ ≤ (main_gt ?B ?Q ?n ?a ?b ?bv).2 |- _ =>
      let E := fresh "E" in
      mgt_start E B Q n a b bv;
      mgt_eval E;
      let Hf := fresh "Hf" in
      pose proof Hb as Hf; rewrite E in Hf; clear E; cbn [fst snd] in Hf;
      try lazymatch type of Hf with
          | context [mgt_cond ?B' ?Q' ?n' ?i ?j ?k ?c] =>
              pose proof (mgt_cond_budget_le B' Q' n' i j k c)
          | context [mgt_loop ?B' ?Q' ?n' ?i ?j ?k ?c] =>
              pose proof (mgt_loop_budget_le B' Q' n' i j k c)
          end;
      mgt_lia
  end.

(** Every side condition RefinedC leaves: about [main_gt], else arithmetic, else the bound of
    [( *budget)--]. *)
Ltac mgt_solve :=
  lazymatch goal with
  | |- context [main_gt] => mgt_solve_gt
  | _ => first [ mgt_lia | mgt_budget ]
  end.
