(** RefinedC glue for [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200): the types of the
    arrays' entries that the spec and the loop invariants in BZ2_hbCreateDecodeTables.c name, the
    length facts RefinedC's automation rewrites with, and [cdt_solve], the tactic for the side
    conditions it leaves ([rc::tactics]). The facts about the Oracle's copy are in [cdt_facts]. *)
From refinedc.typing Require Import typing.
From bzip2rc.fn.BZ2_hbCreateDecodeTables.BZ2_hbCreateDecodeTables Require Export cdt_facts.

(** The types of [perm]'s first [a] entries while the perm loop (huffman.c:181-183) is in the
    Oracle's state [st] = (perm, pp): the first [pp] hold the symbols placed so far, the others are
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

(** The automation must treat the Oracle's loops as opaque values: [simpl] would otherwise unfold
    [cdt_sums_before 23 _] into 22 nested inserts, or expose the 258 zeros of [perm]. *)
Arguments cdt_pst : simpl never.
Arguments cdt_lst : simpl never.
Arguments cdt_B : simpl never.
Arguments cdt_nperm : simpl never.
Arguments cdt_cnt : simpl never.
Arguments cdt_count : simpl never.
Arguments cdt_sums : simpl never.
Arguments cdt_sums_before : simpl never.
Arguments cdt_perm_before : simpl never.
Arguments cdt_perm_inner : simpl never.
Arguments cdt_limit_before : simpl never.
Arguments cdt_base_before : simpl never.
Arguments cdt_loops : simpl never.
Arguments create_decode_tables : simpl never.

#[export] Hint Rewrite cdt_pst_length cdt_lst_length cdt_B_length : lithium_rewrite.
#[export] Hint Rewrite cdt_oracle_limit_length cdt_oracle_base_length cdt_oracle_perm_length : lithium_rewrite.
#[export] Hint Rewrite cdt_count_length cdt_sums_before_length cdt_base_before_length : lithium_rewrite.

Ltac cdt_solve := solve_goal.
