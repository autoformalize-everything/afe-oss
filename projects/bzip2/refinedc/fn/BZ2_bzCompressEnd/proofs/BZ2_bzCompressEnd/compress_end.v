(** Ownership for the successful close in bzlib.c:474-483.

    The stream retains the fields in [stream_frame] (bzlib.h:59-73). The
    EState owns the bytes to be reclaimed, including each present buffer
    (bzlib_private.h:196-266). The back-pointer and opaque argument carry
    pointer values without claiming ownership through those aliases.

    Each call through [bzfree] (bzlib_private.h:103) takes the allocation
    bytes and the allocator's permission to release that block. The allocator
    invariant is indexed by the Rocq copy's state, and returning from the
    callback updates it by one [alloc_give]. *)
From refinedc.typing Require Import typing.
From Bzip2Spec Require Import CompressClose.
From bzip2rc.fn.BZ2_bzCompressEnd.BZ2_bzCompressEnd Require Import generated_code.

Set Default Proof Using "Type".
Local Open Scope bi_scope.

Section stream.
  Context `{!typeG Σ}.

  Record stream_frame := {
    next_in_ty : type; avail_in_ty : type; total_in_lo32_ty : type; total_in_hi32_ty : type;
    next_out_ty : type; avail_out_ty : type; total_out_lo32_ty : type; total_out_hi32_ty : type;
    bzalloc_ty : type
  }.
End stream.

Abbreviation close_stream F state free opaque :=
  (struct struct___cerbty_unnamed_tag_863
    [next_in_ty F; avail_in_ty F; total_in_lo32_ty F; total_in_hi32_ty F;
     next_out_ty F; avail_out_ty F; total_out_lo32_ty F; total_out_hi32_ty F;
     state; bzalloc_ty F; free; opaque]).

Abbreviation close_ptr p := (with_refinement (frac_ptr Own (place p)) (p : loc)).
Abbreviation estate_layout := (layout_of struct___cerbty_unnamed_tag_981).
Abbreviation close_buffer b :=
  (b @ optionalO (λ x, x.1 @ &own (uninit x.2)) null)%I.
Abbreviation ignored_fields sl :=
  (uninit <$> omap (λ '(n, ly), const ly <$> n) (sl_members sl)).
Abbreviation close_estate p b1 b2 ft :=
  (struct struct___cerbty_unnamed_tag_981
    ([close_ptr p; uninit (it_layout i32); uninit (it_layout i32); uninit (it_layout u32);
      close_buffer b1; close_buffer b2; close_buffer ft] ++
     drop 7 (ignored_fields struct___cerbty_unnamed_tag_981))).

Section callback.
  Context `{!typeG Σ}.

  (** These heads let Lithium find the resources while inferring the current
      allocator index and the allocation's layout at an indirect call. *)
  Definition close_pool (pool : alloc → iProp Σ) (a : alloc) := pool a.
  Definition close_ticket (ticket : loc → layout → iProp Σ) p ly := ticket p ly.

  Global Instance close_pool_related A pool (a : A → alloc) :
    RelatedTo (λ x, close_pool pool (a x)) :=
    {| rt_fic := FindDirect (close_pool pool) |}.

  Global Instance close_ticket_related A ticket p (ly : A → layout) :
    RelatedTo (λ x, close_ticket ticket p (ly x)) :=
    {| rt_fic := FindDirect (close_ticket ticket p) |}.

  Lemma close_pool_subsume A M pool a (a' : A → alloc) T :
    subsume (close_pool pool a) M (λ x, close_pool pool (a' x)) T :-
      ∃ x, exhale ⌜a = a' x⌝; return T x.
  Proof. iIntros "[% [-> ?]] ? !>". iExists _. by iFrame. Qed.
  Definition close_pool_subsume_inst := [instance close_pool_subsume].
  Global Existing Instance close_pool_subsume_inst.

  Lemma close_ticket_subsume A M ticket p ly (ly' : A → layout) T :
    subsume (close_ticket ticket p ly) M (λ x, close_ticket ticket p (ly' x)) T :-
      ∃ x, exhale ⌜ly = ly' x⌝; return T x.
  Proof. iIntros "[% [-> ?]] ? !>". iExists _. by iFrame. Qed.
  Definition close_ticket_subsume_inst := [instance close_ticket_subsume].
  Global Existing Instance close_ticket_subsume_inst.

  Definition buffer_ticket (ticket : loc → layout → iProp Σ) (b : option (loc * layout)) :
    iProp Σ := (if b is Some (p, ly) then close_ticket ticket p ly else True)%I.

  Definition give_buffer (b : option (loc * layout)) (a : alloc) : alloc :=
    if b is Some _ then alloc_give a else a.

  Definition close_free (pool : alloc → iProp Σ) (ticket : loc → layout → iProp Σ)
      (opaque : loc) : (loc * layout * alloc) → fn_params :=
    λ '(p, ly, a), FP [close_ptr opaque; close_ptr p]
      (close_ticket ticket p ly ∗ close_pool pool a ∗ p ◁ₗ uninit ly)
      unit (λ _, FR void (close_pool pool (alloc_give a))).
End callback.

Section pointer_comparison.
  Context `{!typeG Σ}.

  (** The stream's initialized state field witnesses the stream allocation's
      liveness while both operands are compared at bzlib.c:474. *)
  Global Instance close_pointer_field_alive v :
    AllocAlive (value PtrOp v) Own True%I.
  Proof.
    constructor. iIntros (l) "_ Hl".
    iApply (movable_alloc_alive _ l (UntypedOp void*) MCNone with "Hl"); done.
  Qed.

  Lemma close_compare_same p ty n P
      `{!LocInBounds ty Own n, !AllocAlive ty Own P} T :
    (P ∗ (p ◁ₗ ty -∗ T (i2v 0 i32) (false @ boolean i32)))
    ⊢ typed_bin_op p (p ◁ₗ place' p) p (p ◁ₗ ty)
        (NeOp i32) PtrOp PtrOp T.
  Proof.
    iIntros "[HP HT] _ Hp" (Φ) "HΦ".
    iDestruct (loc_in_bounds_in_bounds with "Hp") as "#Hb".
    iDestruct (loc_in_bounds_shorten _ _ 0 with "Hb") as "#Hb0"; first lia.
    iApply (wp_ptr_relop _ _ _ _ _ p p false).
    - by apply val_to_of_loc.
    - by apply val_to_of_loc.
    - exact (val_of_Z_bool false i32).
    - by rw bool_decide_false; congruence.
    - done.
    - done.
    - iSplit.
      { by iApply (alloc_alive_alive with "HP Hp"). }
      iSplit.
      { by iApply (alloc_alive_alive with "HP Hp"). }
      iNext. iApply ("HΦ" with "[] [HT Hp]"); last by iApply "HT".
      iExists 0%Z. simpl. iPureIntro. split; [by apply i2v_bool_Some with (b := false)|done].
  Qed.

  Definition close_compare_same_inst := [instance close_compare_same].
  Global Existing Instance close_compare_same_inst.
End pointer_comparison.
