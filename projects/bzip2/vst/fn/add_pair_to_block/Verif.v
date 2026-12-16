(** VST proof of [add_pair_to_block] (upstream/bzlib.c:215-247) against its funspec (Spec.v),
    about the Clight that clightgen makes of bzlib.c ([Bzip2VST.Clight.bzlib]).

    The CRC loop (bzlib.c:220-222) keeps [s->blockCRC] at [apb_crc_before c iv crc], the copy's
    CRC after [iv] passes, when [i = iv]; at the end it is [apb_crc_before c n crc], the CRC that
    [add_pair_to_block] computes. Each case of the switch (bzlib.c:224-246) ends by rewriting the
    Oracle's result for that case (bridge.v: [apb_small_Z], [apb_big_Z]) and matching the fields
    and the block against it. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
From Bzip2Spec Require Import AddPairToBlock.
Require Import Bzip2VST.Fn.add_pair_to_block.bridge.
Require Import Bzip2VST.Fn.add_pair_to_block.Spec.

(** The function calls nothing: its [Gprog] is its own spec and VST's library specs. *)
Definition Gprog : funspecs := ltac:(with_library prog [add_pair_to_block_spec]).

(** * The C's integer operations as the copy's [Z] operations *)

Lemma Znth_ints l i : 0 <= i < Zlength l -> Znth i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros. unfold ints. rewrite Znth_map; [|rewrite Zlength_map; lia].
  rewrite Znth_map; [|lia]. reflexivity.
Qed.

(** [(UChar)x] of a byte [x] is [x]. *)
Lemma zext_byte x : 0 <= x < 256 -> Int.zero_ext 8 (Int.repr x) = Int.repr x.
Proof.
  intros. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (two_p 8 - 1) with 255. lia.
Qed.

(** The table index of BZ_UPDATE_CRC, [(crc >> 24) ^ ((UChar)ch)] (bzlib_private.h:170-171),
    for a 32-bit [crc] and a byte [ch]. *)
Lemma crc_idx_int X c :
  0 <= X < 2 ^ 32 -> 0 <= c < 256 ->
  Int.xor (Int.shru (Int.repr X) (Int.repr 24)) (Int.zero_ext 8 (Int.repr c)) =
    Int.repr (Z.lxor (Z.shiftr X 24) c).
Proof.
  intros HX Hc. rewrite zext_byte by lia.
  unfold Int.xor, Int.shru.
  rewrite (Int.unsigned_repr X) by rep_lia.
  rewrite (Int.unsigned_repr 24) by rep_lia.
  rewrite (Int.unsigned_repr c) by rep_lia.
  rewrite Int.unsigned_repr; [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
  apply Z.le_trans with X; [apply Z.div_le_upper_bound; lia | rep_lia].
Qed.

(** The new CRC of BZ_UPDATE_CRC, [(crc << 8) ^ t] (bzlib_private.h:169-171). *)
Lemma crc_step_int X t :
  0 <= X < 2 ^ 32 -> 0 <= t < 2 ^ 32 ->
  Int.xor (Int.shl (Int.repr X) (Int.repr 8)) (Int.repr t) =
    Int.repr (Z.lxor (Z.shiftl X 8 mod 2 ^ 32) t).
Proof.
  intros HX Ht. unfold Int.xor, Int.shl.
  rewrite (Int.unsigned_repr X) by rep_lia.
  rewrite (Int.unsigned_repr 8) by rep_lia.
  rewrite (Int.unsigned_repr t) by rep_lia.
  rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

(** Setting a flag of [inUse] to [True] (bzlib.c:223, 238). *)
Lemma flags_upd IU j : flags (upd_Znth j IU true) = upd_Znth j (flags IU) (Vint (Int.repr 1)).
Proof. unfold flags, ints. rewrite <- !upd_Znth_map. reflexivity. Qed.

(** [forward], then the bounds VST leaves for an array subscript. *)
Ltac fwd := forward; try (match goal with |- ENTAIL _, _ |-- !! _ => entailer! end).

(** At the end of a case of the switch, after the run [X] (of [k] bytes) is written: replace the
    C's value of [s->nblock] by [Zlength (B ++ X)] and the block's contents by [ints (B ++ X)]
    followed by [rest] without its first [k] bytes, the ones the run wrote over. The
    postcondition's [rl_at] is still folded then, so the [field_at] and the [data_at] that this
    matches are the precondition's, the C's. *)
Ltac finish_case B rest X k :=
  match goal with |- context [field_at ?sh EState (DOT _nblock) (Vint ?v) ?s] =>
    replace v with (Int.repr (Zlength (B ++ X))) by (rewrite ?add_repr; f_equal; list_solve)
  end;
  match goal with |- context [data_at ?shb (tarray tuchar ?cap) ?L ?bp] =>
    replace L with (ints (B ++ X) ++ sublist k (Zlength rest) rest) by (unfold ints; list_solve)
  end.

(** Keep VST's tactics from unfolding these. Head-normalizing
    [Int.unsigned (Int.shru x (Int.repr 24))] (the [>> 24] of BZ_UPDATE_CRC) when [x] is not a
    numeral, even a variable, does not finish in 5 seconds ([Int.shl], [Int.xor] and
    [Int.zero_ext] are instant), and [forward] on the table load, whose automation does it, did
    not finish in 60; with [Int.shru] opaque the load takes seconds, and [crc_idx_int] above gives
    its value. [crc_table] is 256 numbers that nothing here needs computed. *)
Local Opaque crc_table Int.shru.

Lemma body_add_pair_to_block :
  semax_body Vprog Gprog f_add_pair_to_block add_pair_to_block_spec.
Proof.
start_function.
destruct S as [B crc IU ch n].
repeat match goal with
| H : ?T |- _ => match type of T with Prop =>
    progress (cbn [rl_block rl_crc rl_in_use rl_ch rl_len] in H) end
end.
subst ch.
match goal with H : 0 <= c < 256 |- _ => rename H into Hc end.
match goal with H : 1 <= n <= 255 |- _ => rename H into Hn end.
match goal with H : 0 <= crc <= Int.max_unsigned |- _ => rename H into Hcrc end.
match goal with H : Zlength IU = 256 |- _ => rename H into HIU end.
match goal with H : Zlength B + Zlength rest = cap |- _ => rename H into Hcap end.
match goal with H : Zlength B + run_bytes n <= cap |- _ => rename H into Hroom end.
match goal with H : Zlength B + run_bytes n <= Int.max_signed |- _ => rename H into Hmax end.
pose proof (Zlength_nonneg B) as HB.
unfold rl_at. cbn [rl_block rl_crc rl_in_use rl_ch rl_len ch_val]. Intros.
(* UChar ch = (UChar)(s->state_in_ch); (bzlib.c:219) *)
forward.
forward.
rewrite !zext_byte by lia.
(* for (i = 0; i < s->state_in_len; i++) BZ_UPDATE_CRC(s->blockCRC, ch); (bzlib.c:220-222) *)
forward.
forward_loop
  (EX iv : Z,
   PROP (0 <= iv <= n)
   LOCAL (temp _i (Vint (Int.repr iv)); temp _ch (Vint (Int.repr c)); gvars gv; temp _s s)
   SEP (field_at sh EState (DOT _block) bp s;
        field_at sh EState (DOT _nblock) (Vint (Int.repr (Zlength B))) s;
        field_at sh EState (DOT _blockCRC) (Vint (Int.repr (apb_crc_before c iv crc))) s;
        field_at sh EState (DOT _inUse) (flags IU) s;
        field_at sh EState (DOT _state_in_ch) (Vint (Int.repr c)) s;
        field_at sh EState (DOT _state_in_len) (Vint (Int.repr n)) s;
        data_at shb (tarray tuchar cap) (ints B ++ rest) bp;
        data_at sht (tarray tuint 256) (ints crc_table) (gv _BZ2_crc32Table)))%assert
  break:
  (PROP ()
   LOCAL (temp _ch (Vint (Int.repr c)); gvars gv; temp _s s)
   SEP (field_at sh EState (DOT _block) bp s;
        field_at sh EState (DOT _nblock) (Vint (Int.repr (Zlength B))) s;
        field_at sh EState (DOT _blockCRC) (Vint (Int.repr (apb_crc_before c n crc))) s;
        field_at sh EState (DOT _inUse) (flags IU) s;
        field_at sh EState (DOT _state_in_ch) (Vint (Int.repr c)) s;
        field_at sh EState (DOT _state_in_len) (Vint (Int.repr n)) s;
        data_at shb (tarray tuchar cap) (ints B ++ rest) bp;
        data_at sht (tarray tuint 256) (ints crc_table) (gv _BZ2_crc32Table))).
- (* entry: i = 0, the CRC as on entry *)
  Exists 0. entailer!.
- (* one pass *)
  Intros iv.
  forward. (* t'41 = s->state_in_len *)
  forward_if.
  + (* i < s->state_in_len: BZ_UPDATE_CRC (bzlib_private.h:167-172) *)
    forward. (* t'38 = s->blockCRC *)
    forward. (* t'39 = s->blockCRC *)
    assert (HX : 0 <= apb_crc_before c iv crc < 2 ^ 32)
      by (apply apb_crc_before_range; rep_lia).
    pose proof (crc_idx_range _ _ HX Hc) as Hk.
    forward. (* t'40 = BZ2_crc32Table[(t'39 >> 24) ^ (UChar)ch] *)
    { rewrite crc_idx_int by assumption. rewrite Int.unsigned_repr by rep_lia. entailer!. }
    { rewrite crc_idx_int by assumption. rewrite Int.unsigned_repr by rep_lia.
      rewrite Znth_ints by (rewrite Zlength_crc_table; lia). entailer!. }
    rewrite crc_idx_int by assumption. rewrite Int.unsigned_repr by rep_lia.
    rewrite Znth_ints by (rewrite Zlength_crc_table; lia).
    pose proof (Znth_crc_table_range (Z.lxor (Z.shiftr (apb_crc_before c iv crc) 24) c)) as Ht.
    forward. (* s->blockCRC = (t'38 << 8) ^ t'40 *)
    forward. (* i++ *)
    Exists (iv + 1).
    rewrite crc_step_int by assumption.
    rewrite <- apb_crc_before_step by (try lia; assumption).
    entailer!.
  + (* i == s->state_in_len: break, with the CRC after n passes *)
    forward.
    assert (iv = n) by lia. subst iv.
    entailer!.
- (* s->inUse[s->state_in_ch] = True; (bzlib.c:223) *)
  forward. (* t'37 = s->state_in_ch *)
  forward.
  replace (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 1))) with (Int.repr 1) by reflexivity.
  (* switch (s->state_in_len) (bzlib.c:224-246) *)
  forward. (* t'1 = s->state_in_len *)
  forward_if.
  + (* case 1 (bzlib.c:225-227) *)
    unfold run_bytes in Hroom, Hmax; simpl in Hroom, Hmax.
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. (* break *)
    (* the Oracle's result for a run of 1 *)
    rewrite apb_small_Z by lia. change (repeat c (Z.to_nat 1)) with [c].
    change (run_bytes (rl_len (mk_rl_state B crc IU (Some c) 1))) with 1.
    finish_case B rest [c] 1.
    unfold rl_at. cbn [rl_block rl_crc rl_in_use rl_ch rl_len ch_val].
    rewrite flags_upd.
    entailer!.
  + (* case 2 (bzlib.c:228-231) *)
    unfold run_bytes in Hroom, Hmax; simpl in Hroom, Hmax.
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. (* break *)
    (* the Oracle's result for a run of 2 *)
    rewrite apb_small_Z by lia. change (repeat c (Z.to_nat 2)) with [c; c].
    change (run_bytes (rl_len (mk_rl_state B crc IU (Some c) 2))) with 2.
    finish_case B rest [c; c] 2.
    unfold rl_at. cbn [rl_block rl_crc rl_in_use rl_ch rl_len ch_val].
    rewrite flags_upd.
    entailer!.
  + (* case 3 (bzlib.c:232-236) *)
    unfold run_bytes in Hroom, Hmax; simpl in Hroom, Hmax.
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. (* break *)
    (* the Oracle's result for a run of 3 *)
    rewrite apb_small_Z by lia. change (repeat c (Z.to_nat 3)) with [c; c; c].
    change (run_bytes (rl_len (mk_rl_state B crc IU (Some c) 3))) with 3.
    finish_case B rest [c; c; c] 3.
    unfold rl_at. cbn [rl_block rl_crc rl_in_use rl_ch rl_len ch_val].
    rewrite flags_upd.
    entailer!.
  + (* default (bzlib.c:237-245) *)
    (* not case 1, 2 or 3: n >= 4 *)
    rewrite !Int.unsigned_repr in NE, NE0, NE1 by rep_lia.
    assert (Hn4 : 4 <= n) by lia.
    unfold run_bytes in Hroom, Hmax. rewrite (proj2 (Z.leb_gt n 3)) in Hroom, Hmax by lia.
    fwd. (* t'18 = s->state_in_len *)
    fwd. (* s->inUse[t'18 - 4] = True *)
    replace (Int.zero_ext 8 (Int.zero_ext 8 (Int.repr 1))) with (Int.repr 1) by reflexivity.
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. rewrite !zext_byte by lia. (* s->block[s->nblock] = (UChar)ch; *)
    fwd. fwd. (* s->nblock++; *)
    fwd. fwd. fwd. fwd. (* s->block[s->nblock] = ((UChar)(s->state_in_len-4)); (bzlib.c:243) *)
    rewrite ?sub_repr. rewrite !zext_byte by lia.
    fwd. fwd. (* s->nblock++; *)
    fwd. (* break *)
    (* the Oracle's result for a run of 4 or more *)
    rewrite apb_big_Z by lia.
    replace (run_bytes (rl_len (mk_rl_state B crc IU (Some c) n))) with 5
      by (unfold run_bytes; cbn [rl_len]; rewrite (proj2 (Z.leb_gt n 3)) by lia; reflexivity).
    finish_case B rest [c; c; c; c; n - 4] 5.
    unfold rl_at. cbn [rl_block rl_crc rl_in_use rl_ch rl_len ch_val].
    rewrite !flags_upd.
    entailer!.
Qed.
