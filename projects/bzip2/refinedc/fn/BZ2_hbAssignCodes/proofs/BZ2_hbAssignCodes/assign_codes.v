(** The RefinedC side of the proof of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166): the types
    its spec and loop invariants (fn/BZ2_hbAssignCodes/BZ2_hbAssignCodes.c) give to [code]'s
    cells, two typing rules for them, and the tactic for the side goals RefinedC leaves.

    - [AssignCodes.v] is the Oracle function [assign_codes]: a byte-for-byte copy of
      projects/bzip2/rocqspec/theories/AssignCodes.v ([Bzip2Spec.AssignCodes], the Rocq copy of
      [Bzip2.Oracle.Compress.Huffman.assignCodes] that trial/difffuzz checks against the Lean
      Oracle). It is copied because this dune project cannot load [Bzip2Spec] yet
      (trial/setup/refinedc.md, "Switch-over to Bzip2Spec"); once it can, the import below becomes
      [From Bzip2Spec Require Export AssignCodes.] and the copy goes.
    - [assign_codes_state.v] is the C's state at a loop head in terms of the Oracle's, and the
      lemmas that take it one step.

    The C never reads [code], and its caller passes uninitialised memory there (the first block's
    [s->code], compress.c:490, in an [EState] that bzlib.c:168 allocates and nothing writes
    before). So the spec takes [code] uninitialised, and a cell is an [Int32] once written. *)
From refinedc.typing Require Import typing.
From bzip2rc.fn.BZ2_hbAssignCodes.BZ2_hbAssignCodes Require Export AssignCodes assign_codes_state.

Section cells.
  Context `{!typeG Σ}.

  (** A cell the C has written holds an [Int32]; the others are uninitialised. *)
  Definition code_cell (o : option Z) : type :=
    match o with Some x => (x @ int i32)%I | None => uninit i32 end.

  (** The postcondition's [code]: [cs !! i] where [mn ≤ Ls !! i ≤ mx], uninitialised elsewhere. *)
  Definition code_cells (Ls : list Z) (mn mx : Z) (cs : list Z) : list type :=
    zip_with (λ l x, if bool_decide (mn ≤ l ≤ mx) then (x @ int i32)%I else uninit i32) Ls cs.

  Lemma code_cells_mn L a mn : code_cell <$> ac_code L a mn mn 0 = replicate a (uninit i32).
  Proof. by rw ac_code_mn fmap_replicate. Qed.

  Lemma code_cells_end L a mn mx :
    (a ≤ length L)%nat →
    code_cell <$> ac_code L a mn (mx + 1) 0 =
      code_cells (take a L) mn mx (assign_codes (take a L) mn mx).
  Proof.
    move => ?. rw ac_code_end //. apply list_eq => i.
    rw /code_cells list_lookup_fmap !lookup_zip_with.
    destruct (take a L !! i), (assign_codes (take a L) mn mx !! i) => //=.
    by case_bool_decide.
  Qed.

  (** Not used by the proof, but what a caller gets from the postcondition: when every length is
      in [[mn, mx]] (as in [sendMTFValues], which takes [minLen] and [maxLen] as their minimum and
      maximum, compress.c:482-487), every cell holds the Oracle's code, as an [Int32]. *)
  Lemma code_cells_in_range Ls mn mx :
    Forall (λ l, mn ≤ l ≤ mx) Ls →
    code_cells Ls mn mx (assign_codes Ls mn mx) = (assign_codes Ls mn mx `at_type` int i32)%I.
  Proof.
    move => HLs. apply list_eq => i.
    rw /code_cells lookup_zip_with list_lookup_fmap.
    destruct (Ls !! i) as [l|] eqn:Hl.
    - destruct (assign_codes Ls mn mx !! i) => //=.
      have ? : mn ≤ l ≤ mx by exact: (Forall_lookup_1 _ _ _ _ HLs Hl).
      by case_bool_decide.
    - rw (lookup_ge_None_2 (assign_codes Ls mn mx)) //.
      rw assign_codes_length. by apply lookup_ge_None_1.
  Qed.

  (** A cell has the layout of [i32], written or not: [code[i] = vec] may overwrite it. *)
  Lemma code_cell_has_op_type o : (code_cell o).(ty_has_op_type) (UntypedOp i32) MCNone.
  Proof. by destruct o. Qed.

  (** A cell holding [x] is a written cell holding [x]. *)
  Lemma subsume_int_code_cell A M l β (x : Z) (o : A → option Z) T :
    (∃ y, ⌜o y = Some x⌝ ∗ T y)
    ⊢ subsume (l ◁ₗ{β} x @ int i32) M (λ y : A, l ◁ₗ{β} code_cell (o y)) T.
  Proof. iIntros "[%y [%Ho HT]] Hl !>". iExists y. rw Ho. iFrame. Qed.
  Definition subsume_int_code_cell_inst := [instance subsume_int_code_cell].
  Global Existing Instance subsume_int_code_cell_inst.
End cells.

Global Hint Extern 0 (TCDone (ty_has_op_type (code_cell _) _ _)) =>
  (apply code_cell_has_op_type) : typeclass_instances.

(** The side goals RefinedC leaves in [BZ2_hbAssignCodes]. Put [vec]'s bound in the context
    (against overflow of [vec++] and [vec <<= 1]); turn "[length[j]] is [y], and [y ≠ n]" into
    [L !! j ≠ Some n]; at a loop's exit fix its counter ([j = a], [n = mx + 1]); take one step of
    the loop that the goal is about (the result at the outer loop's exit; [code[j] = vec] or
    nothing at an inner pass; the end of an outer pass); then RefinedC's own [solve_goal]. *)
Ltac ac_solve :=
  try match goal with
  | |- context [ac_state ?L ?a ?mn ?n ?j] =>
      opose proof* (ac_state_vec L a mn n j); [lia..|]
  end;
  try match goal with
  | H : ?L !! ?j = Some ?y, Hne : ?y ≠ ?n |- _ =>
      assert (L !! j ≠ Some n) by (rw H; by intros [= ?])
  end;
  try match goal with j : nat, a : nat |- _ => assert (j = a) by lia; subst j end;
  try match goal with nv : Z, mx : Z |- _ => assert (nv = mx + 1) by lia; subst nv end;
  try match goal with
  | |- _ = code_cells _ _ _ _ => rw code_cells_end; [|lia]
  end;
  try match goal with
  | H : ?L !! ?j = Some ?n |- ac_code ?L ?a ?mn ?n (?j + 1) !!! ?j = _ =>
      rw (ac_code_hit_lookup L a mn n j H); [|lia]
  end;
  try match goal with
  | H : ?L !! ?j = Some ?n |- context [ac_state ?L ?a ?mn ?n (?j + 1)] =>
      rw (ac_state_hit L a mn n j H)
  end;
  try match goal with
  | H : ?L !! ?j = Some ?n |- context [ac_code ?L ?a ?mn ?n (?j + 1)] =>
      rw (ac_code_hit L a mn n j H); [|lia]
  end;
  try match goal with
  | H : ?L !! ?j ≠ Some ?n |- context [ac_state ?L ?a ?mn ?n (?j + 1)] =>
      rw (ac_state_miss L a mn n j H)
  end;
  try match goal with
  | H : ?L !! ?j ≠ Some ?n |- context [ac_code ?L ?a ?mn ?n (?j + 1)] =>
      rw (ac_code_miss L a mn n j H)
  end;
  try match goal with
  | |- context [ac_state ?L ?a ?mn (?n + 1) 0] => rw (ac_state_next L a mn n); [|lia]
  end;
  try match goal with
  | |- context [ac_code ?L ?a ?mn (?n + 1) 0] => rw (ac_code_next L a mn n); [|lia]
  end;
  rw ?ac_state_mn ?code_cells_mn ?length_insert ?ac_code_length ?list_fmap_insert;
  try match goal with |- _ ≪ 1 ≤ _ => rw Z.shiftl_mul_pow2; [|lia] end;
  try (rw list_subequiv_insert_in_r; [|set_solver]);
  solve_goal.
