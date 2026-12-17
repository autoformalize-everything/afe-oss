(** RefinedC glue for bsW (upstream/compress.c:71-78): the types of the [EState] it works on and
    of the bytes its field [zbits] points to, two typing rules for those bytes, and the tactic
    for the side conditions the automation leaves (rc::tactics of the spec in fn/bsW/bsW.c). *)
From refinedc.typing Require Import typing.
From bzip2rc.fn.bsW.bsW Require Import generated_code.
From bzip2rc.fn.bsW.bsW Require Export bsw_shl.
From Bzip2Spec Require Export WriteBits.
From bzip2rc.fn.bsW.bsW Require Export bsw_facts.
Set Default Proof Using "Type".


(** * The fields of [EState] that bsW does not touch, in the struct's order *)
Section frame.
  Context `{!typeG Σ}.
  Record bsw_frame := {
    bf_strm : type; bf_mode : type; bf_state : type; bf_avail_in_expect : type;
    bf_arr1 : type; bf_arr2 : type; bf_ftab : type; bf_origPtr : type; bf_ptr : type;
    bf_block : type; bf_mtfv : type;
    bf_workFactor : type; bf_state_in_ch : type; bf_state_in_len : type; bf_rNToGo : type;
    bf_rTPos : type; bf_nblock : type; bf_nblockMAX : type;
    bf_state_out_pos : type; bf_nInUse : type; bf_inUse : type; bf_unseqToSeq : type;
    bf_blockCRC : type; bf_combinedCRC : type; bf_verbosity : type; bf_blockNo : type;
    bf_blockSize100k : type; bf_nMTF : type; bf_mtfFreq : type; bf_selector : type;
    bf_selectorMtf : type; bf_len : type; bf_code : type; bf_rfreq : type; bf_len_pack : type
  }.
End frame.

(** [bsw_estate F zp nz b bl]: the C's [EState] (upstream/bzlib_private.h:196-266, the struct
    [struct___cerbty_unnamed_tag_981] of generated_code.v) whose field [zbits] (:219) holds the
    pointer [zp], without owning what it points to ([&own<place<zp>>]), [numZ] (:232) is [nz],
    [bsBuff] (:241) is [b] and [bsLive] (:242) is [bl]; the other 35 fields have the types of
    the frame [F]. *)
Abbreviation bsw_estate F zp nz b bl :=
  (struct struct___cerbty_unnamed_tag_981 [
     bf_strm F; bf_mode F; bf_state F; bf_avail_in_expect F;
     bf_arr1 F; bf_arr2 F; bf_ftab F; bf_origPtr F;
     bf_ptr F; bf_block F; bf_mtfv F;
     with_refinement (frac_ptr Own (place zp)) zp;
     bf_workFactor F; bf_state_in_ch F; bf_state_in_len F; bf_rNToGo F; bf_rTPos F;
     bf_nblock F; bf_nblockMAX F;
     with_refinement (int i32) nz;
     bf_state_out_pos F; bf_nInUse F; bf_inUse F; bf_unseqToSeq F;
     with_refinement (int u32) b;
     with_refinement (int i32) bl;
     bf_blockCRC F; bf_combinedCRC F; bf_verbosity F; bf_blockNo F; bf_blockSize100k F;
     bf_nMTF F; bf_mtfFreq F; bf_selector F; bf_selectorMtf F; bf_len F; bf_code F;
     bf_rfreq F; bf_len_pack F]).

(** * The bytes [zbits] points to *)
Section cells.
  Context `{!typeG Σ}.

  (** A byte bsW has written, or that was written before, holds a [UChar]; the others hold
      anything, initialised or not. *)
  Definition zcell (o : option Z) : type :=
    match o with Some x => (x @ int u8)%I | None => uninit u8 end.

  (** A cell has the layout of [u8], written or not: [zbits[numZ] = ...] may overwrite it. *)
  Lemma zcell_has_op_type o : (zcell o).(ty_has_op_type) (UntypedOp u8) MCNone.
  Proof. by destruct o. Qed.

  (** A [UChar] holding [x] is a written cell holding [x]. *)
  Lemma subsume_int_zcell A M l β (x : Z) (o : A → option Z) T :
    (∃ y, ⌜o y = Some x⌝ ∗ T y)
    ⊢ subsume (l ◁ₗ{β} x @ int u8) M (λ y : A, l ◁ₗ{β} zcell (o y)) T.
  Proof. iIntros "[%y [%Ho HT]] Hl !>". iExists y. rw Ho. iFrame. Qed.
  Definition subsume_int_zcell_inst := [instance subsume_int_zcell].
  Global Existing Instance subsume_int_zcell_inst.

  (** Writing the next byte leaves the other cells as they were. *)
  Lemma zcells_subequiv_snoc zb x cap i :
    (length zb < cap)%nat → i = length zb →
    list_subequiv [i] (zcell <$> zcells zb cap) (zcell <$> zcells (zb ++ [x]) cap).
  Proof.
    move => ? ->. rw zcells_snoc // list_fmap_insert.
    have Hin : length zb ∈ [length zb] by set_solver.
    apply (proj2 (list_subequiv_insert_in_r _ _ (length zb) (zcell (Some x)) _ Hin)). done.
  Qed.
End cells.

Global Hint Extern 0 (TCDone (ty_has_op_type (zcell _) _ _)) =>
  (apply zcell_has_op_type) : typeclass_instances.

(** [bsw_zbits zb cap]: [cap] bytes, of which the first [length zb] are the bytes [zb] and the
    others hold anything, initialised or not ([zcells], bsw_facts.v). *)
Abbreviation bsw_zbits zb cap := (array (it_layout u8) (zcell <$> zcells zb cap)).

(** The C's [UInt32] shift, [bsw_shl_result u32]: modulo 2^32. *)
Lemma bsw_shl_result_u32 x : bsw_shl_result u32 x = x mod 2 ^ 32.
Proof. done. Qed.

(** The automation is not to compute these. *)
Global Opaque write_bits bs_writer bs_bytes buff_after zcells.

#[export] Hint Rewrite bs_bytes_0 bs_bytes_length zcells_length : lithium_rewrite.

(** * The side conditions *)

(** The loop's exit test, [bsLive >= 8] false, as Lithium leaves it. ([apply ->]: [a < b]
    unfolds to [(a ?= b) = Lt], so a plain [apply] can take the iff backwards.) *)
Ltac bsw_compare :=
  repeat match goal with
  | H : (?a ?= ?b) = Lt |- _ => apply -> Z.compare_lt_iff in H
  | H : (?a ?= ?b) = Gt |- _ => apply -> Z.compare_gt_iff in H
  end.

(** [lia] does not know [/] and [mod]: put the equations of [a / 8] and [a mod 8] in the
    context. *)
Ltac bsw_div8_of a :=
  lazymatch goal with
  | _ : a = 8 * (a / 8) + a mod 8 |- _ => fail
  | _ => pose proof (Z.div_mod a 8 ltac:(lia)); pose proof (Z.mod_pos_bound a 8 ltac:(lia))
  end.
Ltac bsw_div8 :=
  repeat match goal with
  | _ : context [?a / 8] |- _ => bsw_div8_of a
  | |- context [?a / 8] => bsw_div8_of a
  | _ : context [?a mod 8] |- _ => bsw_div8_of a
  | |- context [?a mod 8] => bsw_div8_of a
  end.

(** The bounds of [bsBuff] after [j] passes, and of its top byte. *)
Ltac bsw_bounds :=
  repeat match goal with
  | |- context [buff_after ?b ?j] =>
      lazymatch goal with
      | _ : 0 ≤ buff_after b j < 2 ^ 32 |- _ => fail
      | _ => pose proof (buff_after_range b j); pose proof (shr24_range (buff_after b j)
                                                             (buff_after_range b j))
      end
  end.

Ltac bsw_lia := solve [assumption | lia].

(** The goals about the bytes [bsNEEDW] stores and the [bsBuff] it leaves, one pass at a time,
    and about the state at the function's end. ([rewrite ->] is Rocq's rewrite: RefinedC's
    [lithium.base] makes plain [rewrite] ssreflect's.) *)
Ltac bsw_goal :=
  lazymatch goal with
  (* Loop entry: no pass yet. *)
  | |- ?b = buff_after ?b ?j =>
      replace j with 0 by lia; symmetry; apply buff_after_0; lia
  (* A pass: [bsBuff <<= 8] (compress.c:64). *)
  | |- (buff_after ?b ?j ≪ 8) mod 2 ^ 32 = buff_after ?b ?j2 =>
      replace j2 with (j + 1) by lia; symmetry; apply buff_after_succ; lia
  (* A pass: [zbits[numZ] = (UChar)(bsBuff >> 24)] (compress.c:61-62) is the next byte. *)
  | |- zcells (?zb ++ bs_bytes ?b ?k2) ?cap !!! ?i = Some (buff_after ?b ?j ≫ 24) =>
      replace k2 with (S (Z.to_nat j)) by lia;
      rewrite -> bsw_pass_byte; rewrite -> (Z2Nat.id j) by lia; rewrite -> app_assoc;
      apply zcells_snoc_lookup_total; rewrite -> length_app, bs_bytes_length; lia
  | |- list_subequiv [?i] (zcell <$> zcells (?zb ++ bs_bytes ?b ?k1) ?cap)
                          (zcell <$> zcells (?zb ++ bs_bytes ?b ?k2) ?cap) =>
      replace k2 with (S k1) by lia;
      rewrite -> bsw_pass_byte, app_assoc; apply zcells_subequiv_snoc;
      rewrite -> length_app, bs_bytes_length; lia
  (* The function's end: the postcondition's equation, and the [bsBuff] it leaves. *)
  | |- bs_writer _ _ _ _ = write_bits _ _ _ =>
      eapply bsw_post; bsw_lia
  | |- context [Z.lor (buff_after ?b ?j) ((?v ≪ (32 - (?bl - 8 * ?j) - ?n)) mod 2 ^ 32)] =>
      let H1 := fresh "Hwf" in let H2 := fresh "Hwf" in
      destruct (bsw_post_wf b bl n v j (32 - (bl - 8 * j) - n)) as [H1 H2];
        [bsw_lia..|]; first [exact H2 | lia]
  end.

Ltac bsw_solve :=
  bsw_compare; try rewrite -> bsw_shl_result_u32 in *; bsw_div8; bsw_bounds;
  first [ bsw_goal | solve_goal ].
