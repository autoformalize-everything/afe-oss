(** The Rocq copy of [Bzip2.Oracle.Compress.Blocks.addPairToBlock]
    (oracle/Bzip2/Oracle/Compress/Blocks.lean:81-100), the Oracle function of [add_pair_to_block]
    (upstream/bzlib.c:215-247), with the part of [Bzip2.Oracle.Crc] it calls: [Crc.updateByte] and
    the table it reads (oracle/Bzip2/Oracle/Crc.lean:25-46).

    [add_pair_to_block] is the Oracle function itself: [add_pair_to_block s] is
    [addPairToBlock s], with the Oracle's [Blocks.State] (Blocks.lean:67-79) as the record
    [rl_state] (the Oracle's stream state calls this record its [rl], Stream/Compress.lean:103).
    Its fields are the fields of the C's [EState] that add_pair_to_block reads and writes
    (upstream/bzlib_private.h:217-245):
    - [rl_block]: [block], the C's [s->block[0 .. nblock-1]], so [nblock] is its length;
    - [rl_crc]: [crc], the C's [s->blockCRC], not finalised;
    - [rl_in_use]: [inUse], the C's [s->inUse] ([True] is [true], [False] is [false]);
    - [rl_ch]: [ch], the C's [s->state_in_ch]: [Some c] for [c < 256], [None] for 256;
    - [rl_len]: [len], the C's [s->state_in_len].
    The C function is the [Some] case: its callers test [state_in_ch < 256] (bzlib.c:254, 277).

    The definitions are the Oracle's, which are the C's, one Rocq function per loop, so that a
    loop invariant can name the state when the C's loop variable has a given value (as [ac_before]
    of AssignCodes.v does):
    - the CRC loop (bzlib.c:220-222; Blocks.lean:88-89): [apb_crc_loop ch k crc] after [k] passes
      over the byte [ch] from [crc], and [apb_crc_before ch i crc] when the C's [i] reaches [i];
      [add_pair_to_block] takes [apb_crc_before ch len crc], the CRC when the loop ends;
    - the bytes the run is written as (bzlib.c:224-246; Blocks.lean:92-99): [apb_push ch k block],
      [block] with [ch] pushed [k] times ([k] = [len] if [len <= 3], else 4 and then the byte
      [len - 4]). The C's switch writes them one by one; [apb_push_app] gives them as an append.
    - the CRC step [crc_update_byte] (BZ_UPDATE_CRC, bzlib_private.h:167-172) reads [crc_table],
      the Oracle's [Crc.table], which is generated as [Crc.entry] generates it, not pasted: the
      C's [BZ2_crc32Table] (crctable.c:31-99) is the same 256 numbers (fuzz/unit/crc_diff.c checks
      [Crc.table] against it).
    No other copy in this directory has the CRC, so it is copied here, under the names of the
    Oracle's [Crc] ([crc_]); a later copy that needs it can import this file.

    Where the copy is written differently from the Lean, computing the same:
    - Numbers are [Z]: the Oracle's [UInt8] (the bytes of [block], and [ch]), [UInt32] ([crc] and
      the table) and [Nat] ([len]). Every [UInt32] operation that can leave 32 bits wraps as
      Lean's does: [c <<< n] is [Z.shiftl c n mod 2 ^ 32]; [>>>], [^^^] and [&&&] are [Z.shiftr],
      [Z.lxor] and [Z.land], which stay below [2 ^ 32] on numbers below [2 ^ 32]
      ([crc_lxor_range]). The [Nat] [len - 4] is taken only where [len > 3], where it is the [Z]
      one, and [(len - 4).toUInt8] is [(len - 4) mod 256].
    - Arrays are lists: [ByteArray.push b x] is [b ++ [x]], [a.set! i x] is [<[i := x]> a] (both
      leave [a] as it is past its end), and [a[i]!] is [crc_get a i] (0 past the end).
    - Each [for _ in [0:n]] loop is a [Fixpoint] over its number of passes, [n].
    Within the C's preconditions (trial/difffuzz/add_pair_to_block.c: [rl_ch s = Some ch] with
    [0 <= ch < 256], [1 <= rl_len s <= 255], [rl_crc s] below [2 ^ 32], 256 entries in
    [rl_in_use s]) no write is past the end of [rl_in_use], and nothing wraps but the CRC.

    The file builds without warnings on Rocq 9.1.1 with std++ 1.12.0 (the VST track's versions,
    and the extraction's). For Rocq 9.3.0 with std++ dev (the RefinedC track's) it keeps to what
    AssignCodes.v builds with there (rocqspec/README.md, "Rocq versions"): plain Ltac, and of
    std++ [bool_decide], the tactic [done], the list operations by their definitions and one
    lemma, [length_insert]; the other lemmas it uses are the Rocq stdlib's ([Z.shiftr_lxor],
    [Z.div_small_iff], [in_map_iff], ...). It has not been compiled on that image yet.

    trial/difffuzz/add_pair_to_block.c checks [add_pair_to_block] and [crc_table] against the
    Lean Oracle, through their extraction to OCaml (extraction/AddPairToBlock.v). *)
From stdpp Require Import prelude.
Local Open Scope Z_scope.

(** * The CRC (oracle/Bzip2/Oracle/Crc.lean) *)

(** [Crc.poly] (Crc.lean:26): the generator polynomial, [BZ2_crc32Table[1]]. *)
Definition crc_poly : Z := 0x04c11db7.

(** One pass of the loop of [Crc.entry] (Crc.lean:31-32): [c <<< 1] in 32 bits, reduced by
    [crc_poly] when the top bit of [c] is set. *)
Definition crc_entry_step (c : Z) : Z :=
  if bool_decide (Z.land c 0x80000000 ≠ 0) then Z.lxor (Z.shiftl c 1 mod 2 ^ 32) crc_poly
  else Z.shiftl c 1 mod 2 ^ 32.

(** The first [k] passes. *)
Fixpoint crc_entry_loop (k : nat) (c : Z) : Z :=
  match k with
  | O => c
  | S k => crc_entry_step (crc_entry_loop k c)
  end.

(** [Crc.entry i] (Crc.lean:29-33): [i] shifted into the top byte, then eight passes. *)
Definition crc_entry (i : Z) : Z := crc_entry_loop 8 (Z.shiftl i 24 mod 2 ^ 32).

(** [Crc.table] (Crc.lean:36): entry [i] is [crc_entry i], for [i] = 0 to 255. *)
Definition crc_table : list Z := map (λ i, crc_entry (Z.of_nat i)) (seq 0 256).

(** The Oracle's [a[i]!] on an [Array UInt32]: entry [i], or [default] = 0 past the end. *)
Definition crc_get (l : list Z) (i : nat) : Z :=
  match l !! i with
  | Some x => x
  | None => 0
  end.

(** [Crc.updateByte c b] (Crc.lean:45-46), the C's [BZ_UPDATE_CRC(c, b)]
    (bzlib_private.h:167-172): the CRC state [c] after the byte [b]. *)
Definition crc_update_byte (c b : Z) : Z :=
  Z.lxor (Z.shiftl c 8 mod 2 ^ 32)
    (crc_get crc_table (Z.to_nat (Z.land (Z.lxor (Z.shiftr c 24) b) 0xff))).

(** * The state (oracle/Bzip2/Oracle/Compress/Blocks.lean:67-79) *)

(** The Oracle's [Blocks.State]: the block being filled and the run pending. *)
Record rl_state := mk_rl_state {
  rl_block : list Z;
  rl_crc : Z;
  rl_in_use : list bool;
  rl_ch : option Z;
  rl_len : Z;
}.

(** * [add_pair_to_block] (bzlib.c:215-247; Blocks.lean:81-100) *)

(** The CRC loop (bzlib.c:220-222; Blocks.lean:88-89): the CRC after the first [k] passes over
    the byte [ch], from [crc]. *)
Fixpoint apb_crc_loop (ch : Z) (k : nat) (crc : Z) : Z :=
  match k with
  | O => crc
  | S k => crc_update_byte (apb_crc_loop ch k crc) ch
  end.

(** The CRC when the loop reaches [i]: [i] passes done. *)
Definition apb_crc_before (ch i crc : Z) : Z := apb_crc_loop ch (Z.to_nat i) crc.

(** [block.push ch], [k] times (Blocks.lean:93-94 and 97-98): the C's
    [s->block[s->nblock] = (UChar)ch; s->nblock++], [k] times (bzlib.c:226, 229-230, 233-235,
    239-242). *)
Fixpoint apb_push (ch : Z) (k : nat) (block : list Z) : list Z :=
  match k with
  | O => block
  | S k => apb_push ch k block ++ [ch]
  end.

(** [addPairToBlock s] (Blocks.lean:83-100): the Oracle function of add_pair_to_block. The CRC
    takes [len] passes; [inUse] gets [ch], and for a run of more than 3 also [len - 4]; the block
    gets [ch] [len] times, or 4 times and the byte [len - 4]. [ch] and [len] stay. *)
Definition add_pair_to_block (s : rl_state) : rl_state :=
  match rl_ch s with
  | None => s
  | Some ch =>
      let crc := apb_crc_before ch (rl_len s) (rl_crc s) in
      let in_use := <[Z.to_nat ch := true]> (rl_in_use s) in
      if bool_decide (rl_len s ≤ 3) then
        {| rl_block := apb_push ch (Z.to_nat (rl_len s)) (rl_block s);
           rl_crc := crc;
           rl_in_use := in_use;
           rl_ch := rl_ch s;
           rl_len := rl_len s |}
      else
        {| rl_block := apb_push ch 4 (rl_block s) ++ [(rl_len s - 4) mod 256];
           rl_crc := crc;
           rl_in_use := <[Z.to_nat (rl_len s - 4) := true]> in_use;
           rl_ch := rl_ch s;
           rl_len := rl_len s |}
  end.

(** * Facts for the proofs *)

(** ** The CRC stays a [UInt32] *)

(** [Z.lxor] of two numbers of [n] bits has [n] bits. *)
Lemma crc_lxor_range (n a b : Z) :
  0 ≤ n → 0 ≤ a < 2 ^ n → 0 ≤ b < 2 ^ n → 0 ≤ Z.lxor a b < 2 ^ n.
Proof.
  intros Hn Ha Hb.
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hx : 0 ≤ Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  assert (Hs : Z.lxor a b ≫ n = 0).
  { rewrite Z.shiftr_lxor, !Z.shiftr_div_pow2, !Z.div_small by lia. reflexivity. }
  rewrite Z.shiftr_div_pow2 in Hs by lia.
  apply Z.div_small_iff in Hs; lia.
Qed.

Lemma crc_mod_range (x : Z) : 0 ≤ x mod 2 ^ 32 < 2 ^ 32.
Proof. apply Z.mod_pos_bound. lia. Qed.

Lemma crc_entry_step_range (c : Z) : 0 ≤ crc_entry_step c < 2 ^ 32.
Proof.
  unfold crc_entry_step. destruct (bool_decide _); [|apply crc_mod_range].
  apply crc_lxor_range; [lia|apply crc_mod_range|unfold crc_poly; lia].
Qed.

Lemma crc_entry_loop_range k c : 0 ≤ c < 2 ^ 32 → 0 ≤ crc_entry_loop k c < 2 ^ 32.
Proof. intros. destruct k; simpl; [done|apply crc_entry_step_range]. Qed.

Lemma crc_entry_range (i : Z) : 0 ≤ crc_entry i < 2 ^ 32.
Proof. apply crc_entry_loop_range, crc_mod_range. Qed.

Lemma crc_table_length : length crc_table = 256%nat.
Proof. reflexivity. Qed.

Lemma crc_lookup_In (l : list Z) (i : nat) (x : Z) : l !! i = Some x → In x l.
Proof.
  revert i. induction l as [|y l IH]; intros [|i] H; simpl in *; try discriminate.
  - left. congruence.
  - right. eapply IH. exact H.
Qed.

(** Every entry of the table, and the [0] read past its end, is a [UInt32]. *)
Lemma crc_table_range (i : nat) : 0 ≤ crc_get crc_table i < 2 ^ 32.
Proof.
  unfold crc_get. destruct (crc_table !! i) as [x|] eqn:E; [|lia].
  apply crc_lookup_In in E. unfold crc_table in E. apply in_map_iff in E.
  destruct E as [k [<- _]]. apply crc_entry_range.
Qed.

(** [crc_get] is the stdlib's [nth] with default 0, which VST's [Znth] unfolds to. *)
Lemma crc_get_nth (l : list Z) (i : nat) : crc_get l i = nth i l 0.
Proof.
  unfold crc_get. revert i. induction l as [|y l IH]; intros [|i]; simpl;
    [reflexivity|reflexivity|reflexivity|apply IH].
Qed.

(** [BZ_UPDATE_CRC] leaves a [UInt32], from any state. *)
Lemma crc_update_byte_range (c b : Z) : 0 ≤ crc_update_byte c b < 2 ^ 32.
Proof.
  unfold crc_update_byte. apply crc_lxor_range; [lia|apply crc_mod_range|apply crc_table_range].
Qed.

Lemma apb_crc_loop_range ch k crc : 0 ≤ crc < 2 ^ 32 → 0 ≤ apb_crc_loop ch k crc < 2 ^ 32.
Proof. intros. destruct k; simpl; [done|apply crc_update_byte_range]. Qed.

Lemma apb_crc_before_range ch i crc :
  0 ≤ crc < 2 ^ 32 → 0 ≤ apb_crc_before ch i crc < 2 ^ 32.
Proof. apply apb_crc_loop_range. Qed.

(** ** The loops, one pass at a time *)

Lemma apb_crc_before_0 ch crc : apb_crc_before ch 0 crc = crc.
Proof. reflexivity. Qed.

Lemma apb_crc_before_succ ch i crc :
  0 ≤ i → apb_crc_before ch (i + 1) crc = crc_update_byte (apb_crc_before ch i crc) ch.
Proof.
  intros. unfold apb_crc_before.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. reflexivity.
Qed.

Lemma apb_push_app ch k block : apb_push ch k block = block ++ replicate k ch.
Proof.
  assert (Hr : ∀ n, replicate n ch ++ [ch] = ch :: replicate n ch).
  { induction n as [|n IH]; simpl; [done|]. rewrite IH. done. }
  induction k as [|k IH]; simpl; [rewrite app_nil_r; done|].
  rewrite IH, <- app_assoc, Hr. done.
Qed.

(** ** What [add_pair_to_block] keeps *)

Lemma add_pair_to_block_none s : rl_ch s = None → add_pair_to_block s = s.
Proof. intros H. unfold add_pair_to_block. rewrite H. done. Qed.

Lemma add_pair_to_block_ch s : rl_ch (add_pair_to_block s) = rl_ch s.
Proof.
  unfold add_pair_to_block. destruct (rl_ch s) eqn:E; [destruct (bool_decide _)|]; done.
Qed.

Lemma add_pair_to_block_len s : rl_len (add_pair_to_block s) = rl_len s.
Proof. unfold add_pair_to_block. destruct (rl_ch s); [destruct (bool_decide _)|]; done. Qed.

Lemma add_pair_to_block_in_use_length s :
  length (rl_in_use (add_pair_to_block s)) = length (rl_in_use s).
Proof.
  unfold add_pair_to_block. destruct (rl_ch s); [|done].
  destruct (bool_decide _); simpl; rewrite ?length_insert; done.
Qed.
