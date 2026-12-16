(** The Rocq copy [Bzip2Spec.AddPairToBlock] (rocqspec/theories/AddPairToBlock.v) in the terms
    VST's proof works with: std++'s [<[_ := _]>] and [crc_get] as VST's [upd_Znth] and [Znth]
    (VST's zlist library), and [add_pair_to_block] worked out for each case of the C's [switch]
    (bzlib.c:224-246). Kept in its own file so that the std++ notations are never imported next
    to VST's separation-logic notations (both define [!!]), as in fn/BZ2_hbAssignCodes/bridge.v. *)
From Stdlib Require Import ssreflect.
From stdpp Require Import prelude.
From VST.zlist Require Import sublist list_solver.
From Bzip2Spec Require Import AddPairToBlock.
Local Open Scope Z_scope.

(** std++'s [insert] on a list is VST's [upd_Znth], at an index inside the list
    (fn/BZ2_hbAssignCodes/bridge.v has it for [list Z]; this is the same proof for any [A]). *)
Lemma insert_upd_Znth {A} (l : list A) j v :
  0 <= j < Zlength l -> <[Z.to_nat j := v]> l = upd_Znth j l v.
Proof.
  move => Hj. rewrite Zlength_correct in Hj.
  rewrite insert_take_drop; [lia|].
  rewrite upd_Znth_unfold; [rewrite Zlength_correct; lia|].
  rewrite sublist_firstn sublist_skip; [lia|].
  by replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
Qed.

Lemma Zlength_insert {A} (l : list A) i v : Zlength (<[i := v]> l) = Zlength l.
Proof. by rewrite !Zlength_correct length_insert. Qed.

(** * The CRC step (BZ_UPDATE_CRC, bzlib_private.h:167-172) *)

Lemma Zlength_crc_table : Zlength crc_table = 256.
Proof. by rewrite Zlength_correct crc_table_length. Qed.

(** Every entry of the table is a [UInt32] (and so is [Znth]'s default 0 past its ends). *)
Lemma Znth_crc_table_range j : 0 <= Znth j crc_table < 2 ^ 32.
Proof.
  rewrite /Znth. destruct (Z_lt_dec j 0); [cbv; done|].
  rewrite -crc_get_nth. apply crc_table_range.
Qed.

(** The index the C reads the table at, [(crc >> 24) ^ ch] (bzlib_private.h:170-171), is a byte
    for a 32-bit [crc] and a byte [ch]. *)
Lemma crc_idx_range crc b :
  0 <= crc < 2 ^ 32 -> 0 <= b < 256 -> 0 <= Z.lxor (Z.shiftr crc 24) b < 256.
Proof.
  move => Hc Hb. change 256 with (2 ^ 8). apply crc_lxor_range; [lia| |lia].
  rewrite Z.shiftr_div_pow2; [lia|]. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 24 * 2 ^ 8) with (2 ^ 32). lia.
Qed.

(** [crc_update_byte] (the copy of [Crc.updateByte]) is what the C computes: the [& 0xff] of the
    Oracle drops nothing from a byte, and [crc_get] is [Znth] at an index inside the table. *)
Lemma crc_update_byte_Znth crc b :
  0 <= crc < 2 ^ 32 -> 0 <= b < 256 ->
  crc_update_byte crc b =
    Z.lxor (Z.shiftl crc 8 mod 2 ^ 32) (Znth (Z.lxor (Z.shiftr crc 24) b) crc_table).
Proof.
  move => Hc Hb. pose proof (crc_idx_range crc b Hc Hb) as Hi.
  rewrite /crc_update_byte.
  change 0xff with (Z.ones 8). rewrite Z.land_ones; [lia|].
  rewrite (Z.mod_small (Z.lxor _ _)); [change (2 ^ 8) with 256; lia|].
  rewrite crc_get_nth /Znth. destruct (Z_lt_dec _ 0); [lia|]. done.
Qed.

(** One more pass of the C's CRC loop (bzlib.c:220-222). *)
Lemma apb_crc_before_step c i crc :
  0 <= i -> 0 <= apb_crc_before c i crc < 2 ^ 32 -> 0 <= c < 256 ->
  apb_crc_before c (i + 1) crc =
    Z.lxor (Z.shiftl (apb_crc_before c i crc) 8 mod 2 ^ 32)
      (Znth (Z.lxor (Z.shiftr (apb_crc_before c i crc) 24) c) crc_table).
Proof. move => ???. rewrite apb_crc_before_succ //. by apply crc_update_byte_Znth. Qed.

(** * [add_pair_to_block] in the cases of the C's switch (bzlib.c:224-246) *)

(** A run of 1 to 3 (cases 1, 2 and 3, bzlib.c:225-236): [ch] pushed [len] times. *)
Lemma apb_small B crc IU c n :
  n <= 3 ->
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
    mk_rl_state (B ++ replicate (Z.to_nat n) c) (apb_crc_before c n crc)
      (<[Z.to_nat c := true]> IU) (Some c) n.
Proof.
  move => Hn. rewrite /add_pair_to_block /=. rewrite bool_decide_true //.
  by rewrite apb_push_app.
Qed.

(** A run of 4 or more (the default, bzlib.c:237-245): [ch] 4 times, then the byte [len - 4];
    [inUse[len - 4]] is set too. *)
Lemma apb_big B crc IU c n :
  3 < n ->
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
    mk_rl_state (B ++ [c; c; c; c; (n - 4) mod 256]) (apb_crc_before c n crc)
      (<[Z.to_nat (n - 4) := true]> (<[Z.to_nat c := true]> IU)) (Some c) n.
Proof.
  move => Hn. rewrite /add_pair_to_block /=. rewrite bool_decide_false; [lia|].
  by rewrite -!app_assoc.
Qed.

(** * The same two cases in VST's terms *)

(** std++'s [replicate] is the stdlib's [repeat]. *)
Lemma replicate_repeat {A} (k : nat) (x : A) : replicate k x = repeat x k.
Proof. induction k as [|k IH]; simpl; [done|]. by rewrite IH. Qed.

(** A run of 1 to 3: the block gets [ch] [len] times, and [inUse[ch]] is set, as [upd_Znth]. *)
Lemma apb_small_Z B crc IU c n :
  n <= 3 -> 0 <= c < Zlength IU ->
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
    mk_rl_state (B ++ repeat c (Z.to_nat n)) (apb_crc_before c n crc)
      (upd_Znth c IU true) (Some c) n.
Proof.
  move => Hn Hc. rewrite apb_small //. by rewrite replicate_repeat insert_upd_Znth.
Qed.

(** A run of 4 to 255: the block gets [ch] 4 times and the byte [len - 4], and [inUse[ch]] then
    [inUse[len - 4]] are set. Below 260, [(len - 4) mod 256] is [len - 4]. *)
Lemma apb_big_Z B crc IU c n :
  3 < n < 260 -> 0 <= c < Zlength IU -> n - 4 < Zlength IU ->
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
    mk_rl_state (B ++ [c; c; c; c; n - 4]) (apb_crc_before c n crc)
      (upd_Znth (n - 4) (upd_Znth c IU true) true) (Some c) n.
Proof.
  move => Hn Hc Hl. rewrite apb_big; [lia|].
  rewrite (Z.mod_small (n - 4) 256); [lia|].
  rewrite (insert_upd_Znth IU) //. rewrite insert_upd_Znth //.
  rewrite upd_Znth_Zlength; lia.
Qed.
