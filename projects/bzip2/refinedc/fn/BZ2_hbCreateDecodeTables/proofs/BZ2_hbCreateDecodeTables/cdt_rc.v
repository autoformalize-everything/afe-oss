(** RefinedC glue for [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200): the types of the
    arrays' entries that the spec and the loop invariants in BZ2_hbCreateDecodeTables.c name, the
    length facts RefinedC's automation rewrites with, a context hook that gives its solver the
    bounds of the values the C reads, and [cdt_solve], the tactic for the side conditions it
    leaves ([rc::tactics]). The facts about the Oracle's copy are in [cdt_facts]. *)
From lithium Require Import hooks.
From refinedc.typing Require Import typing.
From bzip2rc.fn.BZ2_hbCreateDecodeTables.BZ2_hbCreateDecodeTables Require Export cdt_facts.

(** The types of [perm]'s entries while the perm loop (huffman.c:181-183) is in the Oracle's
    state [st] = (perm, pp): the first [pp] hold the symbols placed so far, the next [a - pp] are
    not written yet; [pt] are the entries from [a] on, which the C does not touch. *)
Abbreviation cdt_ptys a pt st :=
  ((with_refinement (int i32) <$> take (Z.to_nat (snd st)) (fst st)) ++
     replicate (Nat.sub a (Z.to_nat (snd st))) (uninit i32 : type) ++ pt).

(** [perm] once the perm loop is done: its first [cdt_nperm L a mn mx] entries are those of the
    Oracle's [perm], the next ones are still not written, and the entries from [a] on are as
    they were. This is the spec's postcondition for [perm]. *)
Abbreviation cdt_perm_post L a mn mx pt :=
  ((with_refinement (int i32) <$>
      take (cdt_nperm L a mn mx) (dt_perm (create_decode_tables (take a L) mn mx))) ++
     replicate (Nat.sub a (cdt_nperm L a mn mx)) (uninit i32 : type) ++ pt).

(** The automation must treat the Oracle function as a value: its [simpl] unfolds a constant
    under a projection such as [dt_perm] even with [Arguments ... : simpl never], and unfolding
    [create_decode_tables] computes the Oracle's 258 zeros. The loop states of cdt_facts.v are
    sealed for the same reason. *)
Global Opaque create_decode_tables cdt_loops cdt_nperm.

#[export] Hint Rewrite cdt_pst_length cdt_lst_length cdt_B_length cdt_C_length cdt_S_length
  cdt_bst_length : lithium_rewrite.
#[export] Hint Rewrite cdt_oracle_limit_length cdt_oracle_base_length cdt_oracle_perm_length
  : lithium_rewrite.

(** * The context hook

    RefinedC's solver ([solve_goal], which also decides the conditions of the automation's case
    splits, [CanSolve]) calls [enrich_context_hook] before [lia]. This one adds, for each value the
    C has read from an array ([H : l !! k = Some y]), the bound on it from cdt_facts.v, and for
    each state of the perm loop in the goal the bound on [pp]. Each is added only when [lia]
    proves the lemma's premises from the context (so [lia] gets plain facts, not implications to
    split on). They let the automation see that [base[length[i]+1]] and [perm[pp]] are entries
    the C owns (huffman.c:183, 186), and that no [Int32] operation overflows. *)
Ltac cdt_lens_hyp L :=
  match goal with
  | HL : cdt_lens_ok L ?a |- _ => constr:(HL)
  | HL : ∀ (j : nat) (x : Z), (j < ?a)%nat → L !! j = Some x → 0 ≤ x ≤ 21 |- _ =>
      constr:(HL : cdt_lens_ok L a)
  end.

(** [cdt_learn H] adds the conclusion of [H] once its premises are proved by [lia]; it fails if
    the conclusion is already known (checked first, as this runs at every call of the solver), or
    if [lia] does not prove the premises. *)
Ltac cdt_concl T := lazymatch T with ?P → ?Q => cdt_concl Q | _ => T end.
Ltac cdt_learn_go H :=
  lazymatch type of H with
  | ?P → _ => let p := constr:(ltac:(lia) : P) in cdt_learn_go (H p)
  | _ => pose proof H
  end.
Ltac cdt_learn H :=
  let C := cdt_concl ltac:(type of H) in
  lazymatch goal with
  | _ : C |- _ => fail
  | _ => cdt_learn_go H
  end.

Ltac cdt_enrich :=
  repeat match goal with
  | H : ?L !! ?k = Some ?x |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_lens_ok_lookup L _ k x HL H)
  | |- context [cdt_pst ?L ?a ?mn ?i ?j] => cdt_learn (cdt_pst_bound_imp L a mn i j)
  | H : ?L !! ?j = Some ?i |- context [cdt_pst ?L ?a ?mn ?i ?j] =>
      cdt_learn (cdt_pst_write_bound_gen L a mn i j j i H)
  | H : ?L !! ?j = Some ?i |- context [cdt_pst ?L ?a ?mn ?i (?j + 1)%nat] =>
      cdt_learn (cdt_pst_hit_pp L a mn i j (j + 1) j i H)
  | H : cdt_C ?L ?i !! ?m = Some ?y |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_C_lookup_bound_imp L _ i m y HL H)
  | H : cdt_S ?L ?a ?i !! ?m = Some ?y |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_S_lookup_bound_imp L a i m y HL H)
  | H : cdt_B ?L ?a !! ?m = Some ?y |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_B_lookup_bound L a m y HL H)
  | H1 : cdt_B ?L ?a !! ?k1 = Some ?y1, H2 : cdt_B ?L ?a !! ?k2 = Some ?y2
    |- context [cdt_lst ?L ?a ?mn ?i] =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_lst_vec_lookup L a mn i k1 k2 y1 y2 HL H1 H2)
  | H : (cdt_lst ?L ?a ?mn ?i).1 !! ?m = Some ?y |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_lst_lookup_bound_imp L a mn i m y HL H)
  | H : cdt_bst ?L ?a ?mn ?mx ?i !! ?k = Some ?y |- _ =>
      let HL := cdt_lens_hyp L in cdt_learn (cdt_bst_lookup_imp L a mn mx i k y HL H)
  end.

Ltac enrich_context_hook ::= cdt_enrich.

(** * The side conditions

    What the automation leaves are equations between the lists of types of an array before and
    after one pass of a loop, at the loop's back edge or exit. [cdt_states] rewrites the loop
    states one pass on into what that pass does to them (cdt_facts.v); the lemmas below then put
    the list of types after a write in the form [<[k := t]> tys], which RefinedC's
    [list_subequiv] lemmas take. *)
Section types.
  Context `{!typeG Σ}.

  (** [perm[pp] = j; pp++] (huffman.c:183) on the types of cdt_ptys: entry [pp] is no longer
      [uninit]. *)
  Lemma cdt_ptys_hit (a : nat) (pt : list type) (P : list Z) (pp v : Z) :
    0 ≤ pp → (Z.to_nat pp < a)%nat → (Z.to_nat pp < length P)%nat →
    (with_refinement (int i32) <$> take (Z.to_nat (pp + 1)) (<[Z.to_nat pp := v]> P)) ++
       replicate (a - Z.to_nat (pp + 1)) (uninit i32 : type) ++ pt
    = <[Z.to_nat pp := (v @ int i32)%I]>
        ((with_refinement (int i32) <$> take (Z.to_nat pp) P) ++
           replicate (a - Z.to_nat pp) (uninit i32 : type) ++ pt).
  Proof.
    intros Hpp Ha HP.
    replace (Z.to_nat (pp + 1)) with (S (Z.to_nat pp)) by lia.
    replace (a - Z.to_nat pp)%nat with (S (a - S (Z.to_nat pp))) by lia.
    rw (take_S_r _ _ v); last (apply list_lookup_insert_eq; lia).
    rw take_insert_ge; last lia. rw fmap_app /=.
    rw insert_app_r_alt; last (rw length_fmap length_take; lia).
    rw length_fmap length_take.
    replace (Z.to_nat pp - Z.to_nat pp `min` length P)%nat with 0%nat by lia.
    rw /= -app_assoc. done.
  Qed.

  (** The value the type of entry [pp] then has: the [j] written. *)
  Lemma cdt_take_insert_total (P : list Z) (pp v : Z) :
    0 ≤ pp → (Z.to_nat pp < length P)%nat →
    v = take (Z.to_nat (pp + 1)) (<[Z.to_nat pp := v]> P) !!! Z.to_nat pp.
  Proof. intros. rw lookup_total_take_lt; last lia. rw list_lookup_total_insert_eq; [done|lia]. Qed.

  (** [base[i] = 0] and [limit[i] = 0] (huffman.c:185, 190): entry [n] is no longer
      [uninit]. *)
  Lemma cdt_clear_step (n m : nat) (l : list type) :
    (n < m)%nat →
    (with_refinement (int i32) <$> replicate (n + 1) 0%Z) ++
       replicate (m - (n + 1)) (uninit i32 : type) ++ l
    = <[n := (0%Z @ int i32)%I]>
        ((with_refinement (int i32) <$> replicate n 0%Z) ++
           replicate (m - n) (uninit i32 : type) ++ l).
  Proof.
    intros Hn.
    replace (m - n)%nat with (S (m - (n + 1))) by lia.
    rw replicate_add fmap_app /=.
    rw insert_app_r_alt; last (rw length_fmap length_replicate; lia).
    rw length_fmap length_replicate Nat.sub_diag /= -app_assoc. done.
  Qed.
End types.

(** The loop counters at a loop's exit: [j = a] (huffman.c:182, 186) or [i = 23]
    (huffman.c:185, 188, 190). [cdt_fix v c] fails unless [lia] proves [v = c]. *)
Ltac cdt_fix v c := tryif constr_eq v c then fail else (assert (v = c) as -> by lia).
Ltac cdt_exit_counter :=
  repeat match goal with
  | |- context [cdt_pst _ ?a _ _ ?j] => is_var j; cdt_fix j a
  | |- context [cdt_C _ ?i] => is_var i; lazymatch goal with |- context [cdt_S _ ?a _] => cdt_fix i a end
  | |- context [replicate ?i 0%Z] => is_var i; cdt_fix i 23%nat
  | |- context [cdt_S _ _ ?i] => is_var i; cdt_fix i 23%Z
  end.

(** The loop states one pass on, or at a loop's start, rewritten into what the pass does
    (cdt_facts.v). A [limit] state at [i + 1] is rewritten only where the goal also has the
    state at [i], so that [mx + 1] in the final [limit] stays; a [base] state at [i + 1] also
    where a hypothesis has the state at [i] (the value the C read from [base[i]]). *)
Ltac cdt_states :=
  repeat match goal with
  | H : ?L !! ?j = Some ?i |- context [cdt_pst ?L ?a ?mn ?i (?j + 1)%nat] =>
      rw (cdt_pst_hit1 L a mn i j H)
  | H : ?L !! ?j = Some ?x, Hne : ?x ≠ ?i |- context [cdt_pst ?L ?a ?mn ?i (?j + 1)%nat] =>
      rw (cdt_pst_miss1 L a mn i j x H Hne)
  | |- context [cdt_pst ?L ?a ?mn (?i + 1) 0%nat] => rw (cdt_pst_next L a mn i); [|lia]
  | |- context [cdt_pst ?L ?a ?mn ?mn 0%nat] => rw (cdt_pst_start L a mn mn); [|lia]
  | H : ?L !! ?i = Some ?x |- context [cdt_C ?L (?i + 1)%nat] => rw (cdt_C_succ1 L i x H)
  | |- context [cdt_C ?L 0%nat] => rw (cdt_C_0 L)
  | |- context [cdt_S ?L ?a 1] => rw (cdt_S_1 L a)
  | |- context [cdt_S ?L ?a 23] => rw (cdt_S_23 L a)
  | |- context [cdt_S ?L ?a (?i + 1)] => rw (cdt_S_succ L a i); [|lia]
  | |- context [cdt_lst ?L ?a ?mn ?mn] => rw (cdt_lst_start L a mn mn); [|lia]
  | |- context [cdt_lst ?L ?a ?mn (?i + 1)] =>
      lazymatch goal with |- context [cdt_lst L a mn i] => rw (cdt_lst_succ L a mn i); [|lia] end
  | |- context [cdt_bst ?L ?a ?mn ?mx (?mn + 1)] => rw (cdt_bst_start L a mn mx (mn + 1)); [|lia]
  | |- context [cdt_bst ?L ?a ?mn ?mx (?i + 1)] =>
      lazymatch goal with
      | |- context [cdt_bst L a mn mx i] => idtac
      | _ : context [cdt_bst L a mn mx i] |- _ => idtac
      end;
      rw (cdt_bst_succ L a mn mx i); [|lia]
  end;
  rw /cdt_limit_step /cdt_base_step; cbv zeta; cbn [fst snd].

Ltac cdt_length := rw ?cdt_C_length ?cdt_S_length ?cdt_B_length ?cdt_lst_length ?cdt_bst_length ?cdt_pst_length; lia.

(** Reads of the arrays: [!!!] of a write, and [cdt_get] and [!!!] of what the C read. *)
Ltac cdt_lookups :=
  repeat match goal with
  | |- context [<[?k := ?w]> ?l !!! ?k'] =>
      first [ rw (cdt_total_insert_same l k k' w); [|lia|cdt_length]
            | rw (cdt_total_insert_other l k k' w); [|lia] ]
  | H : ?l !! ?k' = Some ?y |- context [cdt_get ?l ?k] => rw (cdt_get_at l k k' y H); [|lia]
  | H : ?l !! ?k' = Some ?y |- context [?l !!! ?k] => rw (cdt_total_at l k k' y H); [|lia]
  end.

(** The tables at the exits: the Oracle function's ([cdt_oracle_*], cdt_facts.v). *)
Ltac cdt_oracle :=
  lazymatch goal with
  | |- (cdt_lst ?L ?a ?mn (?mx + 1)).1 = dt_limit (create_decode_tables (take ?a ?L) ?mn ?mx) =>
      rw cdt_oracle_limit; [done|lia]
  | |- cdt_bst ?L ?a ?mn ?mx ?i = dt_base (create_decode_tables (take ?a ?L) ?mn ?mx) =>
      apply cdt_bst_exit; lia
  | |- (cdt_lst ?L ?a ?mn ?i).1 = (cdt_lst ?L ?a ?mn (?mx + 1)).1 =>
      rw (cdt_lst_exit L a mn mx i); [done|lia..]
  | |- _ = (with_refinement (int i32) <$> take (cdt_nperm ?L ?a ?mn ?mx) _) ++ _ =>
      lazymatch goal with
      | |- context [cdt_pst L a mn ?i 0%nat] =>
          rw (cdt_pst_exit L a mn mx i); [|lia..];
          rw cdt_oracle_perm; [|lia];
          rw cdt_pst_final_pp Nat2Z.id; done
      end
  end.

(** The [rc::tactics] of the spec, run on each side condition the automation leaves: the hook's
    bounds; [Z.to_nat 0] and [Z.to_nat 1] as numerals ([Z.to_nat] is [simpl never], so no
    reduction tactic computes them); the counter at a loop's exit; the loop states and the reads
    rewritten; then [reflexivity], RefinedC's [list_subequiv_insert_in_r] once the types after a
    write are an insert, the Oracle's tables at the exits, or RefinedC's [solve_goal]. *)
Ltac cdt_solve :=
  cdt_enrich;
  try change (Z.to_nat 0) with 0%nat in *;
  try change (Z.to_nat 1) with 1%nat in *;
  cdt_exit_counter;
  cdt_states;
  rw ?cdt_shiftl_1;
  cdt_lookups;
  first
  [ reflexivity
  | rw list_subequiv_insert_in_r; [reflexivity | set_solver]
  | rw cdt_ptys_hit; [rw list_subequiv_insert_in_r; [reflexivity|set_solver] | lia | lia | cdt_length]
  | rw cdt_clear_step; [rw list_subequiv_insert_in_r; [reflexivity|set_solver] | lia]
  | apply cdt_take_insert_total; [lia | cdt_length]
  | cdt_oracle
  | solve_goal ].
