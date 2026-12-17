(** RefinedC proofs of the early [BZ_PARAM_ERROR] returns at bzlib.c:471-474.
    Each theorem uses the same generated implementation and returns any owned
    stream and state with their original types. *)
From refinedc.typing Require Import typing.
From caesium Require Import builtins_specs.
From bzip2rc.fn.BZ2_bzCompressEnd.BZ2_bzCompressEnd Require Import generated_code compress_end.

Set Default Proof Using "Type".

Section errors.
  Context `{!typeG Σ}.

  Lemma compress_end_null_stream :
    ⊢ typed_function impl_BZ2_bzCompressEnd
      (fn(∀ () : (); null; True) → ∃ () : (), (-2) @ int i32; True).
  Proof.
    start_function "BZ2_bzCompressEnd" ([]) => arg_strm local_s.
    split_blocks (∅%I : gmap label (iProp Σ)) (@nil Prop).
    repeat liRStep; liShow.
    all: print_typesystem_goal "BZ2_bzCompressEnd" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; solve_goal.
  Qed.

  Lemma compress_end_null_state :
    ⊢ typed_function impl_BZ2_bzCompressEnd
      (fn(∀ (p, frame, free, opaque) : (loc * stream_frame * type * type);
        p @ &own (close_stream frame null free opaque); True)
        → ∃ () : (), (-2) @ int i32; p ◁ₗ close_stream frame null free opaque).
  Proof.
    start_function "BZ2_bzCompressEnd" ([[[p frame] free] opaque]) => arg_strm local_s.
    prepare_parameters (p frame free opaque).
    split_blocks (∅%I : gmap label (iProp Σ)) (@nil Prop).
    repeat liRStep; liShow.
    all: print_typesystem_goal "BZ2_bzCompressEnd" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; solve_goal.
  Qed.

  Local Open Scope bi_scope.

  Abbreviation mismatched_estate back tail :=
    (struct struct___cerbty_unnamed_tag_981 (back :: tail)).

  (** Caesium compares live object pointers by address. The byte ownership at
      the mismatched back-pointer witnesses that it is live for the comparison. *)
  Lemma close_compare_with_owner (q p : loc) ly ty n P
      `{!LocInBounds ty Own n, !AllocAlive ty Own P} T :
    (⌜ly_size ly ≠ 0%nat⌝ ∗ P ∗
     (q ◁ₗ uninit ly -∗ p ◁ₗ ty -∗
      T (i2v (bool_to_Z (bool_decide (q.2 ≠ p.2))) i32)
        (bool_decide (q.2 ≠ p.2) @ boolean i32)))
    ⊢ typed_bin_op q (q ◁ₗ uninit ly) p (p ◁ₗ ty) (NeOp i32) PtrOp PtrOp T.
  Proof.
    set (b := bool_decide (q.2 ≠ p.2)).
    iIntros "(%Hsize & HP & HT) Hq Hp" (Φ) "HΦ".
    iDestruct (loc_in_bounds_in_bounds with "Hq") as "#Hqb".
    iDestruct (loc_in_bounds_in_bounds with "Hp") as "#Hpb".
    iDestruct (loc_in_bounds_shorten _ _ 0 with "Hqb") as "#Hq0"; first lia.
    iDestruct (loc_in_bounds_shorten _ _ 0 with "Hpb") as "#Hp0"; first lia.
    iApply (wp_ptr_relop _ _ _ _ _ q p b).
    - by apply val_to_of_loc.
    - by apply val_to_of_loc.
    - exact (val_of_Z_bool b i32).
    - done.
    - done.
    - done.
    - iSplit.
      { iApply (movable_alloc_alive _ q (UntypedOp ly) MCNone with "Hq"); done. }
      iSplit.
      { by iApply (alloc_alive_alive with "HP Hp"). }
      iNext. iApply ("HΦ" with "[] [HT Hq Hp]"); last by iApply ("HT" with "Hq Hp").
      iExists (bool_to_Z b). simpl. iPureIntro. split; [apply i2v_bool_Some|done].
  Qed.

  Definition close_compare_with_owner_inst := [instance close_compare_with_owner].
  Local Existing Instance close_compare_with_owner_inst.

  Lemma compress_end_null_backpointer :
    ⊢ typed_function impl_BZ2_bzCompressEnd
      (fn(∀ (p, s, frame, free, opaque, tail) :
        (loc * loc * stream_frame * type * type * list type);
        p @ &own (close_stream frame (s @ &own (mismatched_estate null tail)) free opaque); True)
        → ∃ () : (), (-2) @ int i32;
          p ◁ₗ close_stream frame (s @ &own (mismatched_estate null tail)) free opaque).
  Proof.
    start_function "BZ2_bzCompressEnd" ([[[[[p s] frame] free] opaque] tail]) => arg_strm local_s.
    prepare_parameters (p s frame free opaque tail).
    split_blocks (∅%I : gmap label (iProp Σ)) (@nil Prop).
    repeat liRStep; liShow.
    all: print_typesystem_goal "BZ2_bzCompressEnd" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; solve_goal.
  Qed.

  Lemma compress_end_other_stream :
    ⊢ typed_function impl_BZ2_bzCompressEnd
      (fn(∀ (p, s, q, ly, frame, free, opaque, tail) :
        (loc * loc * loc * layout * stream_frame * type * type * list type);
        p @ &own (close_stream frame
          (s @ &own (mismatched_estate (value PtrOp (val_of_loc q)) tail)) free opaque);
          ⌜q.2 ≠ p.2⌝ ∗ ⌜ly_size ly ≠ 0%nat⌝ ∗ q ◁ₗ uninit ly)
        → ∃ () : (), (-2) @ int i32;
          p ◁ₗ close_stream frame
            (s @ &own (mismatched_estate (value PtrOp (val_of_loc q)) tail)) free opaque ∗
          q ◁ₗ uninit ly).
  Proof.
    start_function "BZ2_bzCompressEnd" ([[[[[[[p s] q] ly] frame] free] opaque] tail]) => arg_strm local_s.
    prepare_parameters (p s q ly frame free opaque tail).
    split_blocks (∅%I : gmap label (iProp Σ)) (@nil Prop).
    repeat liRStep; liShow.
    all: print_typesystem_goal "BZ2_bzCompressEnd" "#0".
    Unshelve. all: unshelve_sidecond; sidecond_hook; prepare_sideconditions;
      normalize_and_simpl_goal; solve_goal.
  Qed.
End errors.
