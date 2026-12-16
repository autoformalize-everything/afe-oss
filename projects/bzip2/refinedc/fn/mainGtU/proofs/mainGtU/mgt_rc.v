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
