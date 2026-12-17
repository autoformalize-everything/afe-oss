(** RefinedC glue for [mainGtU] (upstream/blocksort.c:345-469). *)
From refinedc.typing Require Import typing.
From lithium Require Import hooks.
From bzip2rc.fn.mainGtU.mainGtU Require Export mgt_tac.

(** The automation must treat the Oracle function and the loop states as values: Lithium's
    [simpl] would otherwise unfold [main_gt] into its twelve comparisons and [mgt_loop] into
    its rounds. *)
Global Opaque main_gt mgt_loop mgt_cond.

(** A read of [block[i]] or [quadrant[i]] leaves the array's refinement as [<[i := y]> l],
    where [y] is what was read, [l !! i = Some y]: the same list. *)
#[export] Hint Rewrite @list_insert_id using assumption : lithium_rewrite.

(** RefinedC puts the array back after such a read as [<[i := y @ int u8]> (B `at_type` int u8)]
    behind its pointer, [arg_block ◁ₗ blk @ &own<array<u8, ...>>], and never removes the
    insert: the types grow by one insert a read, and every later read and every side condition
    carries them. [MgtArrayNorm tys tys'] is [tys = tys'] for [tys'] the list without those
    inserts, proved by [mgt_array_norm] (mgt_tac.v); [simplify_hyp_own_array_norm] gives the
    array that type when it goes back into the context. *)
Class MgtArrayNorm {A : Type} (tys tys' : list A) : Prop := mgt_array_norm_eq : tys = tys'.
Global Hint Extern 0 (MgtArrayNorm _ _) =>
  unfold MgtArrayNorm; mgt_array_norm : typeclass_instances.

Section mgt_array.
  Context `{!typeG Σ}.

  Lemma simplify_hyp_own_array_norm l β p β' ly tys tys' `{!MgtArrayNorm tys tys'} M T :
    (l ◁ₗ{β} p @ frac_ptr β' (array ly tys') -∗ ‖M‖ T)
    ⊢ simplify_hyp (l ◁ₗ{β} p @ frac_ptr β' (array ly tys)) M T.
  Proof. unfold MgtArrayNorm in *. subst. iIntros "HT Hl". by iApply "HT". Qed.
  Definition simplify_hyp_own_array_norm_inst :=
    [instance simplify_hyp_own_array_norm with 0%N].
  Global Existing Instance simplify_hyp_own_array_norm_inst.
End mgt_array.

(** * Side conditions

    RefinedC proves each side condition with [solve_goal], in the context of the point of the
    C where it arose: on a long path (up to 16 comparisons and 32 reads before a [return], in
    the loop's body) that is hundreds of facts, which [solve_goal] first passes through
    [simpl in *] and [clear_unused_vars] and then gives to [lia]. [sidecond_hook], which
    RefinedC's proof script calls on every side condition before [solve_goal] (declared in
    typing/automation.v; mgt_proof.v's script is RefinedC's), tries [mgt_solve] first; it works
    in a context cut down to what the side condition can use ([mgt_thin], mgt_tac.v). A side
    condition it does not prove goes on to [solve_goal] as before. On the side conditions of
    the twelve comparisons, this took 4 s where [solve_goal] first took 55 s. *)
Ltac mgt_thin_rc ::=
  repeat match goal with
  | H := _ |- _ => clear H
  end;
  repeat match goal with
  | H : CASE_DISTINCTION_INFO _ _ |- _ => clear H
  | H : CURRENT_LOCATION _ _ |- _ => clear H
  | H : (min_int _ ≤ _ + 1)%Z |- _ => clear H
  | H : (_ + 1 ≤ max_int _)%Z |- _ => clear H
  end.

Ltac mgt_int_facts ::=
  try (unfold elem_of, int_elem_of_it; cbv beta);
  pose proof (eq_refl : min_int u8 = 0%Z);
  pose proof (eq_refl : max_int u8 = 255%Z);
  pose proof (eq_refl : min_int u16 = 0%Z);
  pose proof (eq_refl : max_int u16 = 65535%Z);
  pose proof (eq_refl : min_int u32 = 0%Z);
  pose proof (eq_refl : max_int u32 = 4294967295%Z);
  pose proof (eq_refl : min_int i32 = (-2147483648)%Z);
  pose proof (eq_refl : max_int i32 = 2147483647%Z).

Ltac sidecond_hook ::= try solve [mgt_solve].

(** Lithium tries to close each branch of an [if] by deriving [False] with [solve_goal]
    (lithium/interpreter.v, [liCase]), in the whole context of the path. Every branch of
    mainGtU can be taken (the bytes, quadrant values and places compared are arbitrary), so
    that never succeeds, and each attempt is a [solve_goal] in the whole context of the path
    (the effect of this hook and of [liTrace_hook] below is measured there). The hook below
    declines [False] and keeps [solve_goal] for the other goals given to [can_solve]. *)
Ltac can_solve_hook ::= lazymatch goal with |- False => fail | _ => solve_goal end.

(** * The context along a path

    Every step of Lithium looks through the whole context (to close side conditions with
    [done], to introduce facts, to look for contradictions), and the context grows with each
    read and comparison of the C. Many of the facts follow from others, and no later step
    needs them: [Z.to_nat i < length l] for each read, the [UInt32] range of each new [i1] and
    [i2] (from the parameters' bounds), and the [Int32] range of a byte or quadrant value,
    which has its [UInt8] or [UInt16] range too. [mgt_step_thin] clears them, at the start of
    each branch of an [if] ([liTrace_hook], which RefinedC calls there with the branch taken;
    typing/automation.v uses it to record that branch, as before). A side condition that
    needed one would be left for [mgt_solve], which works from the parameters' bounds. With
    this hook and [can_solve_hook] above, Lithium took 84 to 100 s on the twelve comparisons
    (block "#0" of mgt_proof.v; runs on a shared machine), and 124 s without them. *)
Ltac mgt_small_range y :=
  lazymatch goal with
  | _ : (min_int u8 ≤ y)%Z |- _ => idtac
  | _ : (min_int u16 ≤ y)%Z |- _ => idtac
  end.

Ltac mgt_step_thin :=
  repeat match goal with
  | H : (Z.to_nat _ < length _)%nat |- _ => clear H
  | H : (min_int _ ≤ _ + 1)%Z |- _ => clear H
  | H : (_ + 1 ≤ max_int _)%Z |- _ => clear H
  | H : (min_int i32 ≤ ?y)%Z |- _ => is_var y; mgt_small_range y; clear H
  | H : (?y ≤ max_int i32)%Z |- _ => is_var y; mgt_small_range y; clear H
  end.

Ltac liTrace_hook info ::= add_case_distinction_info info; mgt_step_thin.
