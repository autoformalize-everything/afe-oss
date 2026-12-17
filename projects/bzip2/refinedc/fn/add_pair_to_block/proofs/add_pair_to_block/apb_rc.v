(** RefinedC glue for add_pair_to_block (upstream/bzlib.c:215-247): the type of the [EState] it
    works on, the global table it reads, and the tactic for the side conditions the automation
    leaves (rc::tactics of the spec in fn/add_pair_to_block/add_pair_to_block.c).

    [apb_estate F bp cap S] is the C's [EState] (upstream/bzlib_private.h:196-266, the struct
    [struct___cerbty_unnamed_tag_981] of generated_code.v) whose six fields that the function
    reads and writes stand for the Oracle's state [S : rl_state] (rocqspec/theories/
    AddPairToBlock.v):
    - [block] (bzlib_private.h:217) is the pointer [bp], owning an array of [cap] bytes whose first
      [length (rl_block S)] are [rl_block S] and whose others hold anything (uninitialised or not);
    - [state_in_ch] (:225) is the byte of [rl_ch S], or 256 for [None] ([apb_ch]);
    - [state_in_len] (:226) is [rl_len S];
    - [nblock] (:230) is [length (rl_block S)];
    - [inUse] (:237) is [rl_in_use S], 1 for [true] and 0 for [false] ([apb_iu]);
    - [blockCRC] (:245) is [rl_crc S].
    The 33 other fields have the types of a frame [F : apb_frame], any types the caller has for
    them, and come back with the same types: the function does not touch them. *)
From refinedc.typing Require Import typing.
From bzip2rc.fn.add_pair_to_block.add_pair_to_block Require Import generated_code.
From bzip2rc.fn.add_pair_to_block.add_pair_to_block Require Export apb_shl.
From Bzip2Spec Require Export AddPairToBlock.
From bzip2rc.fn.add_pair_to_block.add_pair_to_block Require Export apb_facts.
Set Default Proof Using "Type".


(** * The fields of [EState] that add_pair_to_block does not touch, in the struct's order *)
Section frame.
  Context `{!typeG Σ}.
  Record apb_frame := {
    af_strm : type; af_mode : type; af_state : type; af_avail_in_expect : type;
    af_arr1 : type; af_arr2 : type; af_ftab : type; af_origPtr : type; af_ptr : type;
    af_mtfv : type; af_zbits : type; af_workFactor : type; af_rNToGo : type; af_rTPos : type;
    af_nblockMAX : type; af_numZ : type; af_state_out_pos : type; af_nInUse : type;
    af_unseqToSeq : type; af_bsBuff : type; af_bsLive : type; af_combinedCRC : type;
    af_verbosity : type; af_blockNo : type; af_blockSize100k : type; af_nMTF : type;
    af_mtfFreq : type; af_selector : type; af_selectorMtf : type; af_len : type;
    af_code : type; af_rfreq : type; af_len_pack : type
  }.
End frame.

(** [state_in_ch]: the byte of the pending run, or 256 for none (Blocks.lean:68). *)
Abbreviation apb_ch S := (match rl_ch S with Some c => c | None => 256%Z end).

(** [inUse]: [True] is 1, [False] is 0 (bzlib_private.h:49-50). *)
Abbreviation apb_iu iu := (fmap Z.b2z iu).

Abbreviation apb_estate F bp cap S :=
  (struct struct___cerbty_unnamed_tag_981 [
     af_strm F; af_mode F; af_state F; af_avail_in_expect F;
     af_arr1 F; af_arr2 F; af_ftab F; af_origPtr F;
     af_ptr F;
     with_refinement
       (frac_ptr Own (array (it_layout u8)
          ((with_refinement (int u8) <$> rl_block S) ++
             replicate (Nat.sub cap (length (rl_block S))) (uninit (it_layout u8))))) bp;
     af_mtfv F; af_zbits F; af_workFactor F;
     with_refinement (int u32) (apb_ch S);
     with_refinement (int i32) (rl_len S);
     af_rNToGo F; af_rTPos F;
     with_refinement (int i32) (Z.of_nat (length (rl_block S)));
     af_nblockMAX F; af_numZ F; af_state_out_pos F; af_nInUse F;
     array (it_layout u8) (with_refinement (int u8) <$> apb_iu (rl_in_use S));
     af_unseqToSeq F; af_bsBuff F; af_bsLive F;
     with_refinement (int u32) (rl_crc S);
     af_combinedCRC F; af_verbosity F; af_blockNo F; af_blockSize100k F; af_nMTF F;
     af_mtfFreq F; af_selector F; af_selectorMtf F; af_len F; af_code F; af_rfreq F;
     af_len_pack F]).

(** [BZ2_crc32Table] (bzlib_private.h:155, crctable.c:31-99) holds the Oracle's table, shared:
    the library only reads it. *)
Abbreviation apb_crc_table :=
  (global_with_type "BZ2_crc32Table"%string Shr
     (array (it_layout u32) (with_refinement (int u32) <$> crc_table))).

(** The automation is not to compute these: [crc_table] has 256 entries, and the Oracle's result
    and the loop's CRC are rewritten with the lemmas of apb_facts.v. *)
Global Opaque crc_table add_pair_to_block apb_crc_before.

#[export] Hint Rewrite crc_table_length apb_oracle_block_length : lithium_rewrite.
#[export] Hint Rewrite add_pair_to_block_ch add_pair_to_block_len add_pair_to_block_in_use_length
  : lithium_rewrite.

(** * The side conditions *)

(** The block array once the run is written: the entries before [nblock] are as they were, the
    [length W] written ones are in [ig] (the indices the C wrote), the rest still [t]. *)
Lemma apb_subequiv_block {A} (f : Z → A) (t : A) (B W : list Z) (cap r : nat) (ig : list nat) :
  (length B + length W ≤ cap)%nat → r = (cap - (length B + length W))%nat →
  (∀ k, (length B ≤ k < length B + length W)%nat → k ∈ ig) →
  list_subequiv ig ((f <$> B) ++ replicate (cap - length B) t)
    ((f <$> (B ++ W)) ++ replicate r t).
Proof.
  move=> ???. with_strategy 0 [list_subequiv] (unfold list_subequiv). by apply apb_block_agree.
Qed.

Lemma apb_subequiv_refl {A} (ig : list nat) (l : list A) : list_subequiv ig l l.
Proof. with_strategy 0 [list_subequiv] (unfold list_subequiv). done. Qed.

(** The Oracle's result: which case is determined by the context (a case of the C's switch,
    bzlib.c:225, 228, 232, or its default, 237). *)
Ltac apb_oracle :=
  repeat match goal with
  | |- context [add_pair_to_block (mk_rl_state ?B ?crc ?IU (Some ?c) ?n)] =>
      first
        [ let H := fresh "Hle" in assert (H : n ≤ 3) by lia;
          rw (apb_oracle_small B crc IU c n H)
        | let H := fresh "Hgt" in assert (H : ¬ n ≤ 3) by lia;
          rw (apb_oracle_big B crc IU c n H) ];
      cbn [rl_block rl_crc rl_in_use rl_ch rl_len]
  end.

(** An index [e] of a short list, given as an expression [lia] can evaluate. *)
Ltac apb_idx :=
  repeat match goal with
  | |- context [?l !!! ?e] =>
      lazymatch e with
      | O => fail | S _ => fail
      | _ => first [ replace e with 0%nat by lia | replace e with 1%nat by lia
                   | replace e with 2%nat by lia | replace e with 3%nat by lia
                   | replace e with 4%nat by lia ]
      end
  end.

(** An entry of the block: [nblock + k] of [B ++ W] is entry [k] of [W]. *)
Ltac apb_lookup :=
  repeat match goal with
  | |- context [(?l1 ++ ?l2) !!! ?k] =>
      rw (lookup_total_app_r l1 l2 k ltac:(rw ?length_app /=; lia))
  end;
  apb_idx; simpl; try done; try (symmetry; apply Z.mod_small; lia); try lia.

(** [BZ_UPDATE_CRC] (bzlib_private.h:167-172): the table index is a byte, and one pass is
    [crc_update_byte]; at the loop's exit [i = state_in_len]. *)
Ltac apb_crc :=
  lazymatch goal with
  | |- Z.lxor ?a ?y = apb_crc_before ?c (?iv + 1) ?crc =>
      rw (apb_crc_before_succ c iv crc ltac:(lia));
      match goal with
      | Hy : crc_table !! _ = Some y |- _ =>
          rw -(apb_crc_step (apb_crc_before c iv crc) c y ltac:(lia) ltac:(lia) Hy); reflexivity
      end
  | |- apb_crc_before ?c _ ?crc = apb_crc_before ?c _ ?crc => f_equal; lia
  | |- context [Z.lxor (?x ≫ 24) ?c] =>
      pose proof (apb_crc_idx_range x c ltac:(lia) ltac:(lia)); lia
  end.

(** [inUse] after the run: the entries written are in [ig], the others are as they were. *)
Ltac apb_in_use :=
  lazymatch goal with
  | |- list_subequiv _ _ _ =>
      rw ?list_fmap_insert;
      repeat match goal with
      | |- list_subequiv ?ig ?l1 (<[?j := ?x]> ?l2) =>
          refine (proj2 (list_subequiv_insert_in_r l1 l2 j x ig ltac:(set_unfold; lia)) _)
      end;
      apply apb_subequiv_refl
  | |- (_ <$> <[?j2 := _]> (<[?j1 := _]> ?l)) !! ?k = Some _ =>
      rw list_lookup_fmap (list_lookup_insert_ne _ j2 k _ ltac:(lia))
        (list_lookup_insert_eq l j1 _ ltac:(lia)); done
  | |- <[?j := ?x]> ?l !!! ?k = _ =>
      replace k with j by lia;
      rw (list_lookup_total_insert_eq l j x ltac:(rw ?length_insert; lia)); done
  end.

(** The side conditions left by the automation (rc::tactics): the Oracle's result is rewritten to
    its case, then each kind of goal has its tactic. *)
Ltac apb_solve :=
  unfold_common_defs; simpl in *;
  apb_oracle;
  lazymatch goal with
  | |- list_subequiv _ ((_ <$> _) ++ replicate _ _) ((_ <$> (_ ++ _)) ++ replicate _ _) =>
      apply apb_subequiv_block;
      [ repeat case_bool_decide; simpl in *; lia
      | repeat case_bool_decide; simpl in *; lia
      | move=> ??; set_unfold; lia ]
  | |- (if @bool_decide ?P ?dec then _ else _) =>
      (* The goal's own test, not one of a hypothesis as [case_bool_decide] might pick. *)
      let Hb := fresh "Hb" in
      destruct (@bool_decide_reflect P dec) as [Hb|Hb]; cbn iota; set_unfold in Hb;
      try split; try apb_in_use
  | |- list_subequiv _ _ _ => apb_in_use
  | |- _ !! _ = Some _ => apb_in_use
  | |- <[_ := _]> _ !!! _ = _ => apb_in_use
  | |- _ => first [ solve [apb_crc] | solve [apb_lookup] | idtac ]
  end.
