(** Bounds for the table walk and run decoding in [unRLE_obuf_to_output_FAST]
    (bzlib.c:535-682). *)
From stdpp Require Import prelude.
From Bzip2Spec Require Import OutputRun.
Open Scope Z_scope.

(** The link invariant for the initialized prefix of [tt]. The fast table
    construction puts an index below [nblock] in the high bits of each
    entry (decompress.c:566-570). *)
Definition fast_table_links (tt : list Z) : Prop :=
  Forall (λ entry, 0 ≤ entry ≫ 8 < Z.of_nat (length tt)) tt.

(** Both BZ_GET_FAST and BZ_GET_FAST_C check against the allocation size
    (bzlib_private.h:444-456). The link invariant keeps their reads inside
    the initialized prefix. *)
Lemma fast_table_read tt blockSize100k pos :
  fast_table_links tt →
  Z.of_nat (length tt) ≤ 100000 * blockSize100k →
  0 ≤ pos < Z.of_nat (length tt) →
  pos < 100000 * blockSize100k ∧
  ∃ entry, tt !! Z.to_nat pos = Some entry ∧ 0 ≤ entry ≫ 8 < Z.of_nat (length tt).
Proof.
  intros Hlinks Hsize Hpos.
  split; first lia.
  destruct (tt !! Z.to_nat pos) as [entry|] eqn:Hentry.
  - exists entry. split; first reflexivity.
    unfold fast_table_links in Hlinks.
    exact (Forall_lookup_1 _ _ _ _ Hlinks Hentry).
  - apply lookup_ge_None in Hentry. lia.
Qed.

(** Both branches use the same link even when the fetched byte is randomised.
    The bound on the result makes the C macro's next table access safe under
    the same allocation and initialized-prefix bounds. *)
Lemma fast_walk_next_bound tt rand w :
  fast_table_links tt →
  0 ≤ walk_t_pos w < Z.of_nat (length tt) →
  0 ≤ walk_t_pos (walk_next tt rand w).2 < Z.of_nat (length tt).
Proof.
  intros Hlinks Hpos.
  destruct (fast_table_read tt (Z.of_nat (length tt)) (walk_t_pos w)
    Hlinks ltac:(lia) Hpos) as [_ [entry [Hentry Hbound]]].
  rewrite walk_next_t_pos, (out_get_lookup _ _ _ Hentry).
  exact Hbound.
Qed.

(** The last two reads in a long run (bzlib.c:582-586, 658-660) follow three
    reads that each check the stop count (bzlib.c:565-579, 641-655). A truncated
    run can leave [nblock_used] one past the usual stopping point. The maximum
    block size comes from decompress.c:206-209, 358. *)
Lemma fast_run_counter_bound nblock used :
  0 ≤ nblock ≤ 900000 →
  0 ≤ used < nblock + 1 →
  used + 1 ≠ nblock + 1 →
  used + 2 ≠ nblock + 1 →
  used + 3 ≠ nblock + 1 →
  0 ≤ used + 5 ≤ nblock + 2 ∧ nblock + 2 < 2 ^ 31.
Proof. lia. Qed.
