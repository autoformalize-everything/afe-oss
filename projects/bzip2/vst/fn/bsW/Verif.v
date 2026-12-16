(** VST proof of [bsW] (upstream/compress.c:71-78) against its funspec (Spec.v), about the
    Clight that clightgen makes of compress.c ([Bzip2VST.Clight.compress], [f_bsW]).

    The loop [bsNEEDW] (compress.c:58-67) is indexed by the number [j] of passes made: [numZ]
    is [numZ + j], [bsBuff] is [buff_after bsBuff j] ([bsBuff <<= 8], [j] times, on a [UInt32]),
    [bsLive] is [bsLive - 8 * j], and [zbits] holds [zb], then the [j] bytes of the copy's
    [bs_bytes bsBuff j] (WriteBits.v), then the rest of [room]. The loop leaves at
    [j = bsLive / 8]. compress.c:76-77 then leave [bsw_buff] in [bsBuff] and
    [bsLive mod 8 + n] in [bsLive], and bridge.v's [bsw_writer] says that the writer this state
    holds is the Oracle function [write_bits] of the writer the state held on entry.

    VST's checks along the way (each [forward]): every field access is to a field the
    precondition owns; [zbits[numZ]] (compress.c:61) is in bounds, [numZ + j < numZ +
    Zlength room]; [numZ++] (63), [bsLive -= 8] (65), [32 - bsLive - n] (76) and
    [bsLive += n] (77) do not overflow an [int]; the shift amount [32 - bsLive - n] of
    compress.c:76 is in [0 .. 31]. Every shift in the function is of an unsigned value
    ([bsBuff], [v]), where C defines the bits shifted out, so there is no signed-shift bound to
    prove (AGENTS.md, L1).

    The function calls nothing, so [Gprog] holds only its own spec (with VST's library). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.compress_env.
From Bzip2Spec Require Import WriteBits.
Require Import Bzip2VST.Fn.bsW.bridge.
Require Import Bzip2VST.Fn.bsW.Spec.

Definition Gprog : funspecs := ltac:(with_library prog [bsW_spec]).

(** * The C's [UInt32] operations on the values the invariant names *)

(** The byte compress.c:61-62 stores: [(UChar)(bsBuff >> 24)], narrowed once more by the store
    to a [UChar]. *)
Lemma stored_byte B :
  0 <= B <= Int.max_unsigned ->
  Int.zero_ext 8 (Int.zero_ext 8 (Int.shru (Int.repr B) (Int.repr 24))) =
    Int.repr (Z.shiftr B 24 mod 2 ^ 8).
Proof.
  intros HB. rewrite Int.zero_ext_idem by lia.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)).
  rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
  unfold Int.shru. rewrite (Int.unsigned_repr 24) by rep_lia.
  rewrite (Int.unsigned_repr B) by rep_lia.
  rewrite Int.unsigned_repr.
  2: { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
       apply Z.le_trans with B; [apply Z.div_le_upper_bound; lia | lia]. }
  reflexivity.
Qed.

Lemma repr_mod32 x : Int.repr (x mod 2 ^ 32) = Int.repr x.
Proof.
  rewrite <- (Int.repr_unsigned (Int.repr x)). rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

(** [bsBuff <<= 8] (compress.c:64) after [j] passes. *)
Lemma shl8_buff_after b j :
  0 <= j -> Int.shl (Int.repr (buff_after b j)) (Int.repr 8) = Int.repr (buff_after b (j + 1)).
Proof.
  intros Hj. pose proof (buff_after_range b j).
  unfold Int.shl. rewrite Int.unsigned_repr by rep_lia. rewrite (Int.unsigned_repr 8) by rep_lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite buff_after_succ by lia.
  rewrite repr_mod32. reflexivity.
Qed.

(** [bsBuff | (v << (32 - bsLive - n))] (compress.c:76) after the loop, when [bsLive] is
    [bsLive mod 8]: [bsw_buff]. [v << (32 - bsLive - n)] loses no bit, because [v < 2 ^ n]. *)
Lemma or_shl_bsw_buff bsBuff bsLive n v :
  0 <= bsLive <= 32 -> 0 <= bsBuff <= Int.max_unsigned -> bsBuff mod 2 ^ (32 - bsLive) = 0 ->
  0 <= n -> 0 < bsLive mod 8 + n <= 32 -> 0 <= v < 2 ^ n ->
  Int.or (Int.repr (buff_after bsBuff (bsLive / 8)))
    (Int.shl (Int.repr v) (Int.repr (32 - bsLive mod 8 - n))) =
  Int.repr (bsw_buff bsBuff bsLive n v).
Proof.
  intros Hl Hb Hw Hn Hmn Hv.
  pose proof (Z.mod_pos_bound bsLive 8 ltac:(lia)) as Hm.
  pose proof (buff_after_range bsBuff (bsLive / 8)).
  assert (Hvs : 0 <= v * 2 ^ (32 - bsLive mod 8 - n) < 2 ^ 32).
  { split; [apply Z.mul_nonneg_nonneg; lia|].
    replace (2 ^ 32) with (2 ^ n * 2 ^ (32 - n)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (2 ^ (32 - bsLive mod 8 - n) <= 2 ^ (32 - n)) by (apply Z.pow_le_mono_r; lia).
    assert (0 < 2 ^ (32 - bsLive mod 8 - n)) by (apply Z.pow_pos_nonneg; lia). nia. }
  assert (2 ^ n <= 2 ^ 32) by (apply Z.pow_le_mono_r; lia).
  unfold Int.or, Int.shl.
  rewrite (Int.unsigned_repr (32 - bsLive mod 8 - n)) by rep_lia.
  rewrite (Int.unsigned_repr v) by rep_lia.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite (Int.unsigned_repr (v * _)) by rep_lia.
  rewrite Int.unsigned_repr by rep_lia.
  reflexivity.
Qed.

(** * The array [zbits] points to *)

(** The store [zbits[numZ] = b] (compress.c:61-62) in pass [j]: the first byte of what is
    left of [room] becomes [b], the next byte of [zbits[0..numZ)]. *)
Lemma upd_room (zb D : list Z) (room : list val) (j b : Z) :
  Zlength D = j -> 0 <= j < Zlength room ->
  upd_Znth (Zlength zb + j)
    (map Vint (map Int.repr (zb ++ D)) ++ sublist j (Zlength room) room) (Vint (Int.repr b)) =
  map Vint (map Int.repr (zb ++ D ++ [b])) ++ sublist (j + 1) (Zlength room) room.
Proof. intros. list_solve. Qed.

Lemma Zlength_bs_bytes b j : 0 <= j -> Zlength (bs_bytes b (Z.to_nat j)) = j.
Proof. intros. rewrite Zlength_correct, bs_bytes_length. lia. Qed.

(** * The proof *)

Lemma body_bsW : semax_body Vprog Gprog f_bsW bsW_spec.
Proof.
  start_function.
  rename H into Hlive, H0 into Hbuff, H1 into Hwf, H2 into Hroom, H3 into HnumZ,
    H4 into Hn, H5 into Hmn, H6 into Hv.
  pose proof (Z.div_mod bsLive 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound bsLive 8 ltac:(lia)) as Hm8.
  pose proof (Zlength_nonneg zb) as Hzb.
  (* bsNEEDW (compress.c:60-66). The [EX] is typed as an assertion ([%assert]): left to
     inference, the [field_at]s make it pick [mpred]. *)
  forward_loop
    (EX j : Z,
       PROP (0 <= j <= bsLive / 8)
       LOCAL (temp _s s; temp _n (Vint (Int.repr n)); temp _v (Vint (Int.repr v)))
       SEP (field_at shr t_EState (DOT _zbits) zp s;
            field_at sh t_EState (DOT _numZ) (Vint (Int.repr (Zlength zb + j))) s;
            field_at sh t_EState (DOT _bsBuff) (Vint (Int.repr (buff_after bsBuff j))) s;
            field_at sh t_EState (DOT _bsLive) (Vint (Int.repr (bsLive - 8 * j))) s;
            data_at shz (tarray tuchar (Zlength zb + Zlength room))
              (map Vint (map Int.repr (zb ++ bs_bytes bsBuff (Z.to_nat j)))
                 ++ sublist j (Zlength room) room) zp))%assert
  break:
    (PROP ()
     LOCAL (temp _s s; temp _n (Vint (Int.repr n)); temp _v (Vint (Int.repr v)))
     SEP (field_at shr t_EState (DOT _zbits) zp s;
          field_at sh t_EState (DOT _numZ) (Vint (Int.repr (Zlength zb + bsLive / 8))) s;
          field_at sh t_EState (DOT _bsBuff)
            (Vint (Int.repr (buff_after bsBuff (bsLive / 8)))) s;
          field_at sh t_EState (DOT _bsLive) (Vint (Int.repr (bsLive mod 8))) s;
          data_at shz (tarray tuchar (Zlength zb + Zlength room))
            (map Vint (map Int.repr (zb ++ bs_bytes bsBuff (Z.to_nat (bsLive / 8))))
               ++ sublist (bsLive / 8) (Zlength room) room) zp)).
  - (* entry: no pass yet *)
    Exists 0. rewrite buff_after_0 by rep_lia. change (Z.to_nat 0) with O. cbn [bs_bytes].
    rewrite app_nil_r, sublist_same by lia.
    replace (Zlength zb + 0) with (Zlength zb) by lia.
    replace (bsLive - 8 * 0) with bsLive by lia.
    entailer!.
  - Intros j.
    forward. (* _t'10 = s->bsLive *)
    forward_if.
    + (* bsLive >= 8 (compress.c:60): pass j + 1 *)
      assert (Hj : j < bsLive / 8).
      { try match goal with H : Int.signed (Int.repr _) >= 8 |- _ =>
          rewrite Int.signed_repr in H by rep_lia end.
        lia. }
      assert (Hjr : 0 <= Zlength zb + j < Zlength zb + Zlength room) by lia.
      forward. forward. forward. (* _t'7 = s->zbits; _t'8 = s->numZ; _t'9 = s->bsBuff *)
      forward. (* zbits[numZ] = (UChar)(bsBuff >> 24), compress.c:61-62 *)
      forward. forward. (* numZ++, 63 *)
      forward. forward. (* bsBuff <<= 8, 64 *)
      forward. forward. (* bsLive -= 8, 65 *)
      Exists (j + 1).
      rewrite stored_byte by (pose proof (buff_after_range bsBuff j); rep_lia).
      rewrite shl8_buff_after by lia.
      rewrite upd_room by (rewrite ?Zlength_bs_bytes; lia).
      replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
      rewrite (bs_bytes_snoc bsBuff (Z.to_nat j)) by rep_lia.
      rewrite Z2Nat.id by lia. rewrite app_assoc.
      entailer!.
      replace (bsLive - 8 * j - 8) with (bsLive - 8 * (j + 1)) by lia.
      replace (Zlength zb + j + 1) with (Zlength zb + (j + 1)) by lia.
      cancel.
    + (* bsLive < 8: the loop is done, after bsLive / 8 passes *)
      assert (Hj : j = bsLive / 8).
      { try match goal with H : Int.signed (Int.repr _) < 8 |- _ =>
          rewrite Int.signed_repr in H by rep_lia end.
        lia. }
      forward.
      rewrite Hj. replace (bsLive - 8 * (bsLive / 8)) with (bsLive mod 8) by lia.
      entailer!.
  - (* compress.c:76-77 *)
    forward. forward. (* _t'2 = s->bsBuff; _t'3 = s->bsLive *)
    forward. (* s->bsBuff = _t'2 | (v << (32 - _t'3 - n)) *)
    { (* the shift amount is below 32 *)
      entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
    forward. forward. (* _t'1 = s->bsLive; s->bsLive = _t'1 + n *)
    (* The end of the function: its stack frame is empty (no addressed locals). *)
    unfold stackframe_of. simpl fn_vars. simpl fold_right.
    change (fun _ : environ => emp) with (emp : environ -> mpred). rewrite sepcon_emp.
    set (D := bs_bytes bsBuff (Z.to_nat (bsLive / 8))).
    assert (HD : Zlength D = bsLive / 8) by (apply Zlength_bs_bytes; lia).
    pose proof (bsw_writer zb bsBuff bsLive n v ltac:(lia) ltac:(rep_lia) Hwf Hn Hmn Hv) as Hw.
    destruct (bsw_buff_wf bsBuff bsLive n v ltac:(lia) ltac:(rep_lia) Hwf Hn Hmn Hv)
      as [Hr Hwf'].
    Exists D (bsw_buff bsBuff bsLive n v).
    rewrite !sub_repr, add_repr, or_shl_bsw_buff by (auto; rep_lia).
    rewrite Zlength_app, HD.
    entailer!.
    replace (Zlength zb + bsLive / 8) with (Zlength (zb ++ D)) by (rewrite Zlength_app; lia).
    exact Hw.
Qed.
