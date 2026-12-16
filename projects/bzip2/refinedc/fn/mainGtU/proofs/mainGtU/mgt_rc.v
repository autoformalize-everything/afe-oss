(** RefinedC glue for [mainGtU] (upstream/blocksort.c:345-469). *)
From refinedc.typing Require Import typing.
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
