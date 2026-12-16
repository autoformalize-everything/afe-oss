(** Facts about [Bzip2Spec.WriteBits] (rocqspec/theories/WriteBits.v), the Rocq copy of the
    Oracle function of [bsW] (upstream/compress.c:71-78), that the RefinedC proof of [bsW] uses.

    The C's state is [zbits[0..numZ)], [bsBuff] and [bsLive]; [bs_writer] (WriteBits.v) is the
    Oracle's [BitWriter] it holds. [bsW] first runs [bsNEEDW] (compress.c:58-67): each pass
    stores [(UChar)(bsBuff >> 24)] at [zbits[numZ]], then [numZ++], [bsBuff <<= 8],
    [bsLive -= 8], while [bsLive >= 8]. It runs [bsLive / 8] passes, so it appends the copy's
    [bs_bytes bsBuff (bsLive / 8)] to [zbits[0..numZ)] ([bs_bytes_snoc]: one more pass appends
    the next byte) and leaves [bsBuff] shifted left by [8 * (bsLive / 8)] bits ([buff_after]) and
    [bsLive mod 8] in [bsLive]. Then compress.c:76-77 or [v << (32 - bsLive - n)] into [bsBuff]
    and add [n] to [bsLive].

    The main lemma is [bsw_writer]: [bs_writer] of the state [bsW] leaves is [write_bits], the
    Oracle function, of [bs_writer] of the state it starts from. [bsw_post] restates it, and
    [bsw_post_wf] the form of the [bsBuff] it leaves, in the terms the RefinedC proof has at the
    function's end.

    [buff_after], [bsw_buff] and the lemmas [buff_after_0] to [bsw_writer] other than
    [bs_bytes_0], [top_byte_mod] and [top_byte_small] are those of the VST track's proof of
    [bsW] (vst/fn/bsW/bridge.v), restated with [length] for VST's [Zlength] and, where the C's
    [UInt32] range of [bsBuff] is not needed ([bs_bytes_snoc], [bsw_buff_eq], [bsw_buff_wf],
    [bsw_writer]), for any integer [bsBuff]. They are about the copy alone and belong next to it
    in rocqspec, where both tracks could use them (a follow-up of the results record). [zcells]
    and its lemmas are this proof's view of the bytes [zbits] points to (bsw_rc.v).

    Plain Rocq on std++ (no RefinedC, whose [lithium.base] turns [rewrite] into ssreflect's). *)
From stdpp Require Import prelude.
From Bzip2Spec Require Import WriteBits.
Local Open Scope Z_scope.

(** * The C's values *)

(** [bsBuff] after [j] passes of [bsNEEDW]: [bsBuff <<= 8] (compress.c:64) [j] times, on a
    [UInt32], so modulo 2^32. *)
Definition buff_after (b j : Z) : Z := (b * 2 ^ (8 * j)) mod 2 ^ 32.

(** The [bsBuff] that [bsW] leaves: after the [bl / 8] passes of [bsNEEDW], [bsLive] is
    [bl mod 8], and compress.c:76 ors in [v << (32 - bsLive - n)], which is [v] times
    [2 ^ (32 - bsLive - n)] when [v < 2 ^ n] (no bit is shifted out). *)
Definition bsw_buff (b bl n v : Z) : Z :=
  Z.lor (buff_after b (bl / 8)) (v * 2 ^ (32 - bl mod 8 - n)).

(** The bytes [zbits[0..cap)] as cells: the [length zb] bytes [zb] written so far, then
    [cap - length zb] cells not written yet, which hold anything. *)
Definition zcells (zb : list Z) (cap : nat) : list (option Z) :=
  (Some <$> zb) ++ replicate (cap - length zb) None.

Lemma zcells_length zb cap : length (zcells zb cap) = (length zb + (cap - length zb))%nat.
Proof. unfold zcells. rewrite length_app, length_fmap, length_replicate. done. Qed.

(** Writing the next byte [x], at [zbits[length zb]], is appending it to [zb]. *)
Lemma zcells_snoc zb x cap :
  (length zb < cap)%nat → zcells (zb ++ [x]) cap = <[length zb := Some x]> (zcells zb cap).
Proof.
  revert cap. induction zb as [|y zb IH]; intros cap Hc; simpl in Hc.
  - destruct cap as [|cap]; [lia|]. unfold zcells. simpl. rewrite Nat.sub_0_r. done.
  - destruct cap as [|cap]; [lia|]. specialize (IH cap ltac:(lia)). unfold zcells in *.
    simpl. f_equal. exact IH.
Qed.

Lemma zcells_snoc_lookup zb x cap :
  (length zb < cap)%nat → zcells (zb ++ [x]) cap !! length zb = Some (Some x).
Proof.
  intros. rewrite zcells_snoc by done. apply list_lookup_insert_eq. rewrite zcells_length. lia.
Qed.

Lemma zcells_snoc_ne zb x cap i :
  (length zb < cap)%nat → i ≠ length zb → zcells (zb ++ [x]) cap !! i = zcells zb cap !! i.
Proof. intros. rewrite zcells_snoc by done. apply list_lookup_insert_ne. lia. Qed.

Lemma bs_bytes_0 b : bs_bytes b 0 = [].
Proof. done. Qed.

Lemma buff_after_0 b : 0 ≤ b < 2 ^ 32 → buff_after b 0 = b.
Proof.
  intros. unfold buff_after. change (2 ^ (8 * 0)) with 1. rewrite Z.mul_1_r.
  apply Z.mod_small. lia.
Qed.

(** One more pass: [bsBuff <<= 8], on a [UInt32]. *)
Lemma buff_after_succ b j :
  0 ≤ j → buff_after b (j + 1) = (buff_after b j ≪ 8) mod 2 ^ 32.
Proof.
  intros. unfold buff_after. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia.
  f_equal. rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. do 2 f_equal. lia.
Qed.

Lemma buff_after_range b j : 0 ≤ buff_after b j < 2 ^ 32.
Proof. unfold buff_after. apply Z.mod_pos_bound. lia. Qed.

(** * Bits *)

(** [a * 2 ^ n] and [b < 2 ^ n] have no bit in common, so or-ing them adds them. *)
Lemma lor_shift_add a b n : 0 ≤ n → 0 ≤ b < 2 ^ n → Z.lor (a * 2 ^ n) b = a * 2 ^ n + b.
Proof.
  intros Hn Hb.
  assert (H : Z.land (a * 2 ^ n) b = 0).
  { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    rewrite <- Z.shiftl_mul_pow2 by lia. rewrite Z.shiftl_spec by lia.
    destruct (Z.lt_ge_cases i n).
    - rewrite Z.testbit_neg_r by lia. done.
    - rewrite <- (Z.mod_small b (2 ^ n)) by lia. rewrite Z.mod_pow2_bits_high by lia.
      apply andb_false_r. }
  rewrite (Z.add_nocarry_lxor _ _ H), (Z.lxor_lor _ _ H). done.
Qed.

(** The top byte of a [UInt32] whose top [T] bits are [A]: bits [T - 8 .. T) of [A]. *)
Lemma top_byte (A T : Z) :
  8 ≤ T ≤ 32 → (((A * 2 ^ (32 - T)) mod 2 ^ 32) ≫ 24) mod 2 ^ 8 = (A ≫ (T - 8)) mod 2 ^ 8.
Proof.
  intros HT. apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
    rewrite Z.mod_pow2_bits_low by lia. rewrite <- Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftl_spec by lia. f_equal. lia.
  - rewrite !Z.mod_pow2_bits_high by lia. done.
Qed.

(** The top byte of [b] is that of [b] modulo 2^32. *)
Lemma top_byte_mod (b : Z) : ((b mod 2 ^ 32) ≫ 24) mod 2 ^ 8 = (b ≫ 24) mod 2 ^ 8.
Proof.
  apply Z.bits_inj'. intros i Hi. destruct (Z.lt_ge_cases i 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
    rewrite Z.mod_pow2_bits_low by lia. done.
  - rewrite !Z.mod_pow2_bits_high by lia. done.
Qed.

(** The top byte of a [UInt32] is below 2^8: [(UChar)(bsBuff >> 24)] (compress.c:62) keeps it. *)
Lemma top_byte_small (b : Z) : 0 ≤ b < 2 ^ 32 → (b ≫ 24) mod 2 ^ 8 = b ≫ 24.
Proof.
  intros Hb. apply Z.mod_small. rewrite Z.shiftr_div_pow2 by lia. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 24 * 2 ^ 8) with (2 ^ 32). lia.
Qed.

(** * [bsNEEDW] appends [bs_bytes] *)

(** The bytes of [j + 1] passes are those of [j] passes, then the top byte of [bsBuff] after
    [j] passes (compress.c:61-62). *)
Lemma bs_bytes_snoc (b : Z) (j : nat) :
  bs_bytes b (S j) = bs_bytes b j ++ [(buff_after b (Z.of_nat j) ≫ 24) mod 2 ^ 8].
Proof.
  revert b. induction j as [|j IH]; intros b.
  - cbn [bs_bytes app]. unfold buff_after. change (2 ^ (8 * Z.of_nat 0)) with 1.
    rewrite Z.mul_1_r, top_byte_mod. done.
  - change (bs_bytes b (S (S j)))
      with ((b ≫ 24) mod 2 ^ 8 :: bs_bytes ((b ≪ 8) mod 2 ^ 32) (S j)).
    rewrite IH. cbn [bs_bytes app].
    replace (buff_after ((b ≪ 8) mod 2 ^ 32) (Z.of_nat j))
      with (buff_after b (Z.of_nat (S j))); [done|].
    unfold buff_after. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia.
    rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
    replace (8 + 8 * Z.of_nat j) with (8 * Z.of_nat (S j)) by lia. done.
Qed.

(** * The Oracle's [flush] pushes the top bytes *)

(** [flush] (BitIO.lean:101-106), with enough fuel, on [T <= 32] bits [A] pushes the
    [T / 8] whole bytes at the top of the [UInt32] whose top [T] bits are [A], in the order
    [bs_bytes] takes them, and keeps [T mod 8] bits. *)
Lemma flush_bytes (fuel : nat) (buf : list Z) (A T : Z) :
  0 ≤ T ≤ 32 → (Z.to_nat (T / 8) < fuel)%nat →
  bw_flush buf A T fuel =
    (buf ++ bs_bytes ((A * 2 ^ (32 - T)) mod 2 ^ 32) (Z.to_nat (T / 8)), T mod 8).
Proof.
  revert buf T. induction fuel as [|fuel IH]; intros buf T HT Hf; [lia|].
  cbn [bw_flush]. case_bool_decide as H8.
  - assert (Hd : Z.to_nat (T / 8) = S (Z.to_nat ((T - 8) / 8))).
    { replace T with ((T - 8) + 1 * 8) at 1 by lia. rewrite Z.div_add by lia.
      assert (0 ≤ (T - 8) / 8) by (apply Z.div_pos; lia). lia. }
    rewrite IH by (rewrite Hd in Hf; lia). rewrite Hd. cbn [bs_bytes].
    rewrite <- app_assoc. cbn [app]. f_equal; [do 3 f_equal|].
    + unfold u64_to_u8, u64_shr, u64_of_nat.
      rewrite (Z.mod_small (T - 8) (2 ^ 64)) by lia. rewrite (Z.mod_small (T - 8) 64) by lia.
      symmetry. apply top_byte. lia.
    + rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mul_mod_idemp_l by lia.
      f_equal. rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. do 2 f_equal. lia.
    + replace T with ((T - 8) + 1 * 8) at 2 by lia. rewrite Z.mod_add by lia. done.
  - assert (Hz : T / 8 = 0) by (apply Z.div_small; lia). rewrite Hz. cbn.
    rewrite app_nil_r. rewrite Z.mod_small by lia. done.
Qed.

(** * [bsW] is [write_bits] *)

(** The C's pending bits after compress.c:76, as a number [A] of [T = bsLive mod 8 + n]
    bits: the [bsLive mod 8] bits that [bsNEEDW] leaves, which are the copy's [acc], then the
    [n] bits of [v]. *)
Lemma bsw_buff_eq b bl n v :
  0 ≤ bl ≤ 32 → b mod 2 ^ (32 - bl) = 0 →
  0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n →
  let acc := (b ≫ (32 - bl)) mod 2 ^ (bl mod 8) in
  0 ≤ acc < 2 ^ (bl mod 8) ∧
  bsw_buff b bl n v = (acc * 2 ^ n + v) * 2 ^ (32 - (bl mod 8 + n)).
Proof.
  intros Hl Hw Hn Hmn Hv acc.
  pose proof (Z.div_mod bl 8 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound bl 8 ltac:(lia)) as Hm.
  set (k := bl / 8) in *. set (m := bl mod 8) in *.
  assert (Hk : 0 ≤ k) by (apply Z.div_pos; lia).
  set (P := b / 2 ^ (32 - bl)).
  assert (HP : b = P * 2 ^ (32 - bl)).
  { pose proof (Z.div_mod b (2 ^ (32 - bl)) ltac:(lia)) as H. lia. }
  assert (Hacc : acc = P mod 2 ^ m).
  { unfold acc. rewrite Z.shiftr_div_pow2 by lia. done. }
  split.
  - rewrite Hacc. apply Z.mod_pos_bound. lia.
  - unfold bsw_buff, buff_after. fold k m.
    assert (Hbk : (b * 2 ^ (8 * k)) mod 2 ^ 32 = acc * 2 ^ n * 2 ^ (32 - (m + n))).
    { rewrite HP, <- Z.mul_assoc, <- Z.pow_add_r by lia.
      replace (32 - bl + 8 * k) with (32 - m) by lia.
      replace (2 ^ 32) with (2 ^ m * 2 ^ (32 - m))
        by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
      rewrite Z.mul_mod_distr_r by lia. rewrite <- Hacc.
      rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia. do 2 f_equal. lia. }
    rewrite Hbk. replace (32 - m - n) with (32 - (m + n)) by lia.
    rewrite <- !Z.shiftl_mul_pow2 by lia. rewrite <- Z.shiftl_lor.
    rewrite !Z.shiftl_mul_pow2 by lia. f_equal. apply lor_shift_add; lia.
Qed.

(** [bsW] leaves a well-formed state again: [bsBuff] is a [UInt32] whose bits below its
    [bsLive mod 8 + n] pending ones are 0, as the next call's precondition asks. *)
Lemma bsw_buff_wf b bl n v :
  0 ≤ bl ≤ 32 → b mod 2 ^ (32 - bl) = 0 →
  0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n →
  0 ≤ bsw_buff b bl n v < 2 ^ 32 ∧
  bsw_buff b bl n v mod 2 ^ (32 - (bl mod 8 + n)) = 0.
Proof.
  intros Hl Hw Hn Hmn Hv.
  destruct (bsw_buff_eq b bl n v Hl Hw Hn Hmn Hv) as [Hacc ->].
  pose proof (Z.mod_pos_bound bl 8 ltac:(lia)) as Hm.
  set (acc := (b ≫ (32 - bl)) mod 2 ^ (bl mod 8)) in *.
  set (m := bl mod 8) in *.
  assert (HA : 0 ≤ acc * 2 ^ n + v < 2 ^ (m + n)).
  { rewrite Z.pow_add_r by lia. nia. }
  split.
  - split; [nia|].
    replace (2 ^ 32) with (2 ^ (m + n) * 2 ^ (32 - (m + n)))
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    apply Z.mul_lt_mono_pos_r; [lia|]. lia.
  - apply Z.mod_mul. lia.
Qed.

(** The main lemma: [bs_writer] of the state [bsW] leaves (the bytes [zb] of [zbits[0..numZ)]
    followed by the [bl / 8] bytes [bsNEEDW] stores, [numZ + bl / 8], [bsw_buff],
    [bl mod 8 + n]) is the Oracle function [write_bits] of [bs_writer] of the state it
    starts from. *)
Lemma bsw_writer (zb : list Z) (b bl n v : Z) :
  0 ≤ bl ≤ 32 → b mod 2 ^ (32 - bl) = 0 →
  0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n →
  let zb' := zb ++ bs_bytes b (Z.to_nat (bl / 8)) in
  bs_writer zb' (Z.of_nat (length zb')) (bsw_buff b bl n v) (bl mod 8 + n) =
    write_bits (bs_writer zb (Z.of_nat (length zb)) b bl) n v.
Proof.
  intros Hl Hw Hn Hmn Hv zb'.
  destruct (bsw_buff_eq b bl n v Hl Hw Hn Hmn Hv) as [Hacc Heq].
  rewrite Heq.
  set (acc := (b ≫ (32 - bl)) mod 2 ^ (bl mod 8)) in *.
  set (m := bl mod 8) in *.
  pose proof (Z.mod_pos_bound bl 8 ltac:(lia)) as Hm. fold m in Hm.
  assert (HA : 0 ≤ acc * 2 ^ n + v < 2 ^ (m + n)).
  { rewrite Z.pow_add_r by lia. nia. }
  assert (HAs : 0 ≤ (acc * 2 ^ n + v) * 2 ^ (32 - (m + n)) < 2 ^ 32).
  { split; [nia|].
    replace (2 ^ 32) with (2 ^ (m + n) * 2 ^ (32 - (m + n)))
      by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    apply Z.mul_lt_mono_pos_r; [lia|]. lia. }
  unfold write_bits, bs_writer. fold m. fold acc. cbn [bw_buf bw_acc bw_nbits].
  rewrite (bool_decide_eq_false_2 (n > 32)) by lia.
  (* The Oracle's mask keeps all of [v], and its shift of [acc] does not wrap. *)
  assert (Hn64 : u64_of_nat n = n) by (unfold u64_of_nat; apply Z.mod_small; lia).
  assert (Hmask : Z.land v (u64_sub (u64_shl 1 n) 1) = v).
  { unfold u64_sub, u64_shl. rewrite (Z.mod_small n 64) by lia.
    rewrite Z.shiftl_1_l. rewrite (Z.mod_small (2 ^ n) (2 ^ 64)).
    2: { split; [lia|]. apply Z.pow_lt_mono_r; lia. }
    rewrite Z.mod_small.
    2: { split; [lia|]. assert (2 ^ n ≤ 2 ^ 64) by (apply Z.pow_le_mono_r; lia). lia. }
    replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  assert (Hshl : u64_shl acc n = acc * 2 ^ n).
  { unfold u64_shl. rewrite (Z.mod_small n 64) by lia. rewrite Z.shiftl_mul_pow2 by lia.
    apply Z.mod_small. split; [nia|].
    assert (2 ^ (m + n) ≤ 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
    rewrite Z.pow_add_r in * by lia. nia. }
  rewrite Hn64, Hmask, Hshl, lor_shift_add by lia.
  rewrite flush_bytes.
  2: lia.
  2: { assert ((m + n) / 8 ≤ 4) by (apply Z.div_le_upper_bound; lia).
       assert (0 ≤ (m + n) / 8) by (apply Z.div_pos; lia). lia. }
  cbn [bw_buf bw_acc bw_nbits]. rewrite (Z.mod_small _ (2 ^ 32)) by lia.
  f_equal.
  - (* buf: the bytes so far, the whole bytes [bsNEEDW] stores, then those [flush] pushes. *)
    unfold zb'. rewrite !Nat2Z.id, !firstn_all. done.
  - (* acc: the [T mod 8] bits after the whole bytes. *)
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by (apply Z.pow_nonzero; lia).
    unfold u64_sub, u64_shl, u64_of_nat.
    set (r := (m + n) mod 8).
    assert (Hr : 0 ≤ r < 8) by (apply Z.mod_pos_bound; lia).
    assert (Hr1 : 0 < 2 ^ r) by (apply Z.pow_pos_nonneg; lia).
    assert (Hr64 : 2 ^ r < 2 ^ 64) by (apply Z.pow_lt_mono_r; lia).
    assert (H64 : 64 < 2 ^ 64) by (vm_compute; done).
    rewrite (Z.mod_small r (2 ^ 64)) by lia. rewrite (Z.mod_small r 64) by lia.
    rewrite Z.shiftl_1_l. rewrite (Z.mod_small (2 ^ r) (2 ^ 64)) by lia.
    rewrite (Z.mod_small (2 ^ r - 1) (2 ^ 64)) by lia.
    replace (2 ^ r - 1) with (Z.ones r) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by lia. done.
Qed.

(** * The state at the function's end, as the RefinedC proof has it *)

(** At the loop's exit, [bsNEEDW] has made [j] passes and left [bsLive = bl - 8 * j], which is
    below 8: [j] is [bl / 8] and [bsLive] is [bl mod 8]. *)
Lemma bsw_exit_div bl j : 0 ≤ bl - 8 * j < 8 → j = bl / 8 ∧ bl - 8 * j = bl mod 8.
Proof.
  intros. split.
  - apply Z.div_unique with (r := bl - 8 * j); [left; lia | lia].
  - apply Z.mod_unique with (q := j); [left; lia | lia].
Qed.

(** The [bsBuff] compress.c:76 leaves, [buff_after b j | (v << (32 - (bl - 8 * j) - n))] with
    the [UInt32] shift reduced modulo 2^32, is [bsw_buff b bl n v]: no bit of [v] is shifted
    out. *)
Lemma bsw_c_buff b bl n v j :
  0 ≤ bl ≤ 32 → 0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n → 0 ≤ bl - 8 * j < 8 →
  Z.lor (buff_after b j) ((v ≪ (32 - (bl - 8 * j) - n)) mod 2 ^ 32) = bsw_buff b bl n v.
Proof.
  intros Hl Hn Hmn Hv Hj. destruct (bsw_exit_div bl j Hj) as [Hd Hm].
  unfold bsw_buff. rewrite Hm, <- Hd. f_equal.
  pose proof (Z.mod_pos_bound bl 8 ltac:(lia)).
  rewrite Z.shiftl_mul_pow2 by lia. apply Z.mod_small. split; [nia|].
  assert (H2 : 2 ^ n * 2 ^ (32 - bl mod 8 - n) ≤ 2 ^ 32).
  { rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  assert (0 < 2 ^ (32 - bl mod 8 - n)) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.

(** The postcondition's equation, in the terms the proof has at the function's end: [k] bytes
    stored by [bsNEEDW] ([k = j]), [numZ] as [nz = length zb + j], [bsBuff] as compress.c:76
    computes it, with the shift amount [s = 32 - bsLive - n]. *)
Lemma bsw_post (zb : list Z) (b bl n v j s nz : Z) (k : nat) :
  0 ≤ bl ≤ 32 → b mod 2 ^ (32 - bl) = 0 → 0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n →
  0 ≤ bl - 8 * j < 8 → Z.of_nat k = j → s = 32 - (bl - 8 * j) - n →
  nz = Z.of_nat (length zb) + j →
  bs_writer (zb ++ bs_bytes b k) nz (Z.lor (buff_after b j) ((v ≪ s) mod 2 ^ 32)) (bl mod 8 + n)
  = write_bits (bs_writer zb (Z.of_nat (length zb)) b bl) n v.
Proof.
  intros Hl Hw Hn Hmn Hv Hj Hk Hs Hnz. subst s. rewrite bsw_c_buff by lia.
  destruct (bsw_exit_div bl j Hj) as [Hd _].
  assert (k = Z.to_nat (bl / 8)) by lia. subst k.
  replace nz with (Z.of_nat (length (zb ++ bs_bytes b (Z.to_nat (bl / 8))))).
  2: { rewrite length_app, bs_bytes_length. lia. }
  apply bsw_writer; lia.
Qed.

(** The [bsBuff] compress.c:76 leaves is a [UInt32] whose bits below the [bl mod 8 + n] pending
    ones are 0. *)
Lemma bsw_post_wf (b bl n v j s : Z) :
  0 ≤ bl ≤ 32 → b mod 2 ^ (32 - bl) = 0 → 0 ≤ n → 0 < bl mod 8 + n ≤ 32 → 0 ≤ v < 2 ^ n →
  0 ≤ bl - 8 * j < 8 → s = 32 - (bl - 8 * j) - n →
  0 ≤ Z.lor (buff_after b j) ((v ≪ s) mod 2 ^ 32) < 2 ^ 32 ∧
  Z.lor (buff_after b j) ((v ≪ s) mod 2 ^ 32) mod 2 ^ (32 - (bl mod 8 + n)) = 0.
Proof. intros. subst s. rewrite bsw_c_buff by lia. apply bsw_buff_wf; lia. Qed.

(** One pass of [bsNEEDW]: the byte it stores (compress.c:61-62), [bsBuff >> 24] of the [bsBuff]
    after [k] passes, is the next of [bs_bytes]; [(UChar)] keeps it, as it is below 2^8. *)
Lemma bsw_pass_byte b (k : nat) :
  bs_bytes b (S k) = bs_bytes b k ++ [buff_after b (Z.of_nat k) ≫ 24].
Proof.
  rewrite bs_bytes_snoc, top_byte_small; [done|]. apply buff_after_range.
Qed.

Lemma shr24_range x : 0 ≤ x < 2 ^ 32 → 0 ≤ x ≫ 24 < 2 ^ 8.
Proof.
  intros Hx. rewrite Z.shiftr_div_pow2 by lia. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 24 * 2 ^ 8) with (2 ^ 32). lia.
Qed.

Lemma zcells_snoc_lookup_total zb x cap i :
  (length zb < cap)%nat → i = length zb → zcells (zb ++ [x]) cap !!! i = Some x.
Proof. intros ? ->. apply list_lookup_total_correct. by apply zcells_snoc_lookup. Qed.
