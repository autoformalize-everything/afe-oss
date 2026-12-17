(** Facts about [Bzip2Spec.AddPairToBlock.add_pair_to_block], the Rocq copy of the Oracle
    function of add_pair_to_block (rocqspec/theories/AddPairToBlock.v), that the RefinedC proof
    uses: the CRC step the C computes (BZ_UPDATE_CRC, upstream/bzlib_private.h:167-172), the
    Oracle's result in the two cases of the C's switch (upstream/bzlib.c:224-246: a run of 1 to 3
    bytes, cases 1-3, or of 4 or more, the default), and the block array once the run is written.

    Plain Rocq on std++ (no RefinedC, whose [lithium.base] turns [rewrite] into ssreflect's): the
    lemmas about the copy belong next to it in rocqspec (a follow-up of the results record). *)
From stdpp Require Import prelude.
From Bzip2Spec Require Import AddPairToBlock.
Local Open Scope Z_scope.

(** The index of [BZ2_crc32Table] that [BZ_UPDATE_CRC] reads is a byte. *)
Lemma apb_crc_idx_range (x c : Z) :
  0 ≤ x ≤ 4294967295 → 0 ≤ c < 256 → 0 ≤ Z.lxor (Z.shiftr x 24) c < 256.
Proof.
  intros Hx Hc. change 4294967295 with (2 ^ 32 - 1) in Hx.
  assert (Hs : 0 ≤ Z.shiftr x 24 < 2 ^ 8).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|].
    apply Z.div_lt_upper_bound; [lia|]. lia. }
  change 256 with (2 ^ 8). apply crc_lxor_range; lia.
Qed.

(** One pass of the CRC loop: what the C computes, [(crc << 8) ^ BZ2_crc32Table[(crc >> 24) ^ ch]]
    with the [UInt32] shift reduced modulo 2^32, is [crc_update_byte]. *)
Lemma apb_crc_step (x c y : Z) :
  0 ≤ x ≤ 4294967295 → 0 ≤ c < 256 →
  crc_table !! Z.to_nat (Z.lxor (Z.shiftr x 24) c) = Some y →
  Z.lxor (Z.shiftl x 8 mod 2 ^ 32) y = crc_update_byte x c.
Proof.
  intros Hx Hc Hy. unfold crc_update_byte.
  pose proof (apb_crc_idx_range x c Hx Hc) as Hi.
  replace (Z.land (Z.lxor (Z.shiftr x 24) c) 0xff) with (Z.lxor (Z.shiftr x 24) c).
  2:{ change 0xff with (Z.ones 8). rewrite Z.land_ones by lia.
      rewrite Z.mod_small; [done|]. change (2 ^ 8) with 256. lia. }
  unfold crc_get. rewrite Hy. done.
Qed.

(** The Oracle's result for a run of 1 to 3 bytes: [c] [n] times. *)
Lemma apb_oracle_small B crc IU c n :
  n ≤ 3 →
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
  mk_rl_state (B ++ replicate (Z.to_nat n) c) (apb_crc_before c n crc)
    (<[Z.to_nat c := true]> IU) (Some c) n.
Proof.
  intros Hn. unfold add_pair_to_block. cbn [rl_ch rl_len rl_block rl_crc rl_in_use].
  rewrite bool_decide_true by lia. rewrite apb_push_app. done.
Qed.

(** For a run of 4 or more: [c] 4 times, then the byte [n - 4]. *)
Lemma apb_oracle_big B crc IU c n :
  ¬ n ≤ 3 →
  add_pair_to_block (mk_rl_state B crc IU (Some c) n) =
  mk_rl_state (B ++ [c; c; c; c; (n - 4) mod 256]) (apb_crc_before c n crc)
    (<[Z.to_nat (n - 4) := true]> (<[Z.to_nat c := true]> IU)) (Some c) n.
Proof.
  intros Hn. unfold add_pair_to_block. cbn [rl_ch rl_len rl_block rl_crc rl_in_use].
  rewrite bool_decide_false by lia. rewrite apb_push_app, <- app_assoc. done.
Qed.

(** How many bytes the run adds to the block. *)
Lemma apb_oracle_block_length B crc IU c n :
  length (rl_block (add_pair_to_block (mk_rl_state B crc IU (Some c) n))) =
  (length B + (if bool_decide (n ≤ 3)%Z then Z.to_nat n else 5))%nat.
Proof.
  unfold add_pair_to_block. cbn [rl_ch rl_len rl_block].
  case_bool_decide; cbn [rl_block]; rewrite ?length_app, apb_push_app, length_app, length_replicate;
    simpl; lia.
Qed.

(** The block array once the run is written ([list_subequiv ig], unfolded): the entries before
    [nblock] are as they were, the [length W] written ones are among the indices [ig] the C
    wrote, and the rest are still [t]. *)
Lemma apb_block_agree {A} (f : Z → A) (t : A) (B W : list Z) (cap r : nat) (ig : list nat) :
  (length B + length W ≤ cap)%nat → r = (cap - (length B + length W))%nat →
  (∀ k, (length B ≤ k < length B + length W)%nat → k ∈ ig) →
  ∀ i, length ((f <$> B) ++ replicate (cap - length B) t) =
         length ((f <$> (B ++ W)) ++ replicate r t) ∧
       (i ∉ ig → ((f <$> B) ++ replicate (cap - length B) t) !! i =
                 ((f <$> (B ++ W)) ++ replicate r t) !! i).
Proof.
  intros Hcap -> Hig i. rewrite fmap_app, <- app_assoc. split.
  { rewrite !length_app, !length_fmap, !length_replicate. lia. }
  intros Hi. destruct (decide (i < length B)%nat).
  { rewrite !lookup_app_l by (rewrite length_fmap; lia). done. }
  rewrite !lookup_app_r by (rewrite length_fmap; lia). rewrite !length_fmap.
  destruct (decide (i < length B + length W)%nat) as [Hw|Hw].
  { exfalso. apply Hi, Hig. lia. }
  rewrite lookup_app_r by (rewrite length_fmap; lia). rewrite length_fmap.
  destruct (decide (i < cap)%nat).
  - rewrite !lookup_replicate_2 by lia. done.
  - rewrite !lookup_ge_None_2 by (rewrite length_replicate; lia). done.
Qed.
