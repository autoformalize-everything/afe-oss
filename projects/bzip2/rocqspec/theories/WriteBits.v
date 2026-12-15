(** The Rocq copy of [Bzip2.Oracle.BitIO.BitWriter.writeBits]
    (oracle/Bzip2/Oracle/BitIO.lean:108-114, with its private [flush], 100-106), the Oracle
    function of [bsW] (upstream/compress.c:71-78).

    [write_bits w n v] is the Oracle function itself: [w.writeBits n v], with [w] the Oracle's
    [BitWriter] ([bit_writer]: [buf], [acc], [nbits], BitIO.lean:82-90). [bw_flush] is its
    [flush]. [writeBits] calls no other Oracle function, so no other copy is imported.

    Integers have the Oracle's widths, each operation its wrap-around: [acc] is a [UInt64], [v]
    a [UInt32], a byte of [buf] a [UInt8], [n] and [nbits] [Nat]s, all [Z] here. [u64_of_nat],
    [u64_shl], [u64_shr], [u64_sub] and [u64_to_u8] are Lean's [Nat.toUInt64], [<<<], [>>>], [-]
    and [toUInt8] on [UInt64]: the shifts take their amount modulo 64, as Lean's do, and the
    results are reduced modulo 2^64 or 2^8. [&&&] and [|||] are [Z.land] and [Z.lor], which stay
    below 2^64 on values below 2^64; [v.toUInt64] is [v]; [+] and [-] on [Nat] ([nbits + n],
    [nb - 8] when [nb ≥ 8]) do not wrap. [buf.push b] is [buf ++ [b]], and [flush]'s fuel is a
    [nat].

    [bs_writer zbits numZ bsBuff bsLive] is the [BitWriter] the C's state holds, so that a proof
    states what [bsW] does as [bs_writer] of the state it leaves = [write_bits] of [bs_writer] of
    the state it starts from (trial/oracle-map.tsv: the bits [zbits[0..numZ)] ++ the top
    [bsLive] bits of [bsBuff]). The C keeps up to 32 pending bits, at the top of the [UInt32]
    [bsBuff], and its loop [bsNEEDW] (compress.c:58-67) moves whole bytes to [zbits[numZ..]]
    before [v] is or-ed in (compress.c:76); the Oracle or-s [v] in first and then [flush] pushes
    whole bytes, keeping at most 7 bits. [bs_writer] puts the C's pending bits in the Oracle's
    form: their whole bytes at the end of [buf], in the order [bsNEEDW] moves them ([bs_bytes]),
    the [bsLive mod 8] bits after them in [acc]. A pass of [bsNEEDW] leaves it unchanged
    ([bs_writer_push]), so the loop's invariant is that [bs_writer] keeps its value.

    For [bs_writer] of the state [bsW] leaves to be [write_bits] of [bs_writer] of the state it
    starts from, and for [bsW] to have no undefined behaviour, a proof assumes, in the C's
    variables (trial/difffuzz/bsW.c checks every one):
    - [0 ≤ bsLive ≤ 32] and [bsBuff mod 2 ^ (32 - bsLive) = 0]: the bits of [bsBuff] below the
      pending ones are 0 ([BZ2_bsInitWrite], compress.c:37-41, and every [bsW] keep this);
    - [0 ≤ numZ] and [numZ + bsLive / 8 ≤ length zbits]: room for the bytes [bsNEEDW] stores;
    - [0 ≤ n] and [0 < bsLive mod 8 + n ≤ 32]: the shift [32 - bsLive - n] of compress.c:76,
      after [bsNEEDW] leaves [bsLive mod 8], is 0..31. Every call in compress.c has
      [1 ≤ n ≤ 24] (trial/oracle-map.tsv), which implies it;
    - [0 ≤ v < 2 ^ n]: the C or-s [v] in unmasked (compress.c:76), the Oracle masks it.
    Under these the Oracle's writer has [nbits ≤ 7] and [acc < 2 ^ nbits], [n ≤ 32] is not
    clamped, [v] is not changed by its mask, no shift amount reaches 64 and no shift of [acc]
    wraps, and [flush] pushes at most 4 bytes, so its fuel of 5 passes does not run out.

    The file builds without warnings on Rocq 9.1.1 with std++ 1.12.0 (the VST track's versions
    and the extraction's). It has not been compiled on Rocq 9.3.0 with std++ dev (the RefinedC
    track's; rocqspec/README.md, "Rocq versions"), for want of that image here. For it, the file
    is written as AssignCodes.v is, which builds there: plain Ltac, the coercion [Z.of_nat]
    declared here, the list operations ([take], std++'s [<[_:=_]>]) by their definitions and no
    std++ list lemma ([take_insert_here] is proved here). Unlike AssignCodes.v, [bs_writer_push]
    uses Stdlib's [Z] bit lemmas ([Z.bits_inj'], [Z.mod_pow2_bits_low], [Z.mod_pow2_bits_high],
    [Z.shiftl_spec], [Z.shiftr_spec]).

    trial/difffuzz/bsW.c checks [write_bits] and [bs_writer] against the Lean Oracle, through
    their extraction to OCaml (extraction/WriteBits.v). *)
From stdpp Require Import prelude.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** * The Oracle's [UInt64] operations *)

(** [Nat.toUInt64]: [x] modulo 2^64. *)
Definition u64_of_nat (x : Z) : Z := x mod 2 ^ 64.

(** [a <<< b] ([UInt64.shiftLeft]): [a] shifted left by [b] modulo 64, modulo 2^64. *)
Definition u64_shl (a b : Z) : Z := (a ≪ (b mod 64)) mod 2 ^ 64.

(** [a >>> b] ([UInt64.shiftRight]): [a] shifted right by [b] modulo 64. *)
Definition u64_shr (a b : Z) : Z := a ≫ (b mod 64).

(** [a - b] ([UInt64.sub]): modulo 2^64. *)
Definition u64_sub (a b : Z) : Z := (a - b) mod 2 ^ 64.

(** [a.toUInt8] ([UInt64.toUInt8]): modulo 2^8. *)
Definition u64_to_u8 (a : Z) : Z := a mod 2 ^ 8.

(** * The Oracle's bit writer (BitIO.lean:82-114) *)

(** [BitWriter]: the whole bytes written ([buf], a [ByteArray]), and the [nbits] bits after
    them, in the low bits of [acc] (a [UInt64]). The Oracle keeps [nbits ≤ 7] and the rest of
    [acc] zero; [write_bits] takes any. *)
Record bit_writer := mk_bit_writer {
  bw_buf : list Z;
  bw_acc : Z;
  bw_nbits : Z;
}.

(** [flush buf acc nb fuel] (BitIO.lean:101-106): while [nb ≥ 8], for at most [fuel] passes,
    push the byte of [acc] whose lowest bit is bit [nb - 8], and take 8 from [nb]. *)
Fixpoint bw_flush (buf : list Z) (acc nb : Z) (fuel : nat) : list Z * Z :=
  match fuel with
  | O => (buf, nb)
  | S fuel =>
      if bool_decide (nb >= 8)
      then bw_flush (buf ++ [u64_to_u8 (u64_shr acc (u64_of_nat (nb - 8)))]) acc (nb - 8) fuel
      else (buf, nb)
  end.

(** [w.writeBits n v] (BitIO.lean:109-114), the Oracle function of [bsW]: the low [n] bits of
    [v] (at most 32) after the bits of [w], most significant first. *)
Definition write_bits (w : bit_writer) (n v : Z) : bit_writer :=
  let n := if bool_decide (n > 32) then 32 else n in
  let masked := Z.land v (u64_sub (u64_shl 1 (u64_of_nat n)) 1) in
  let acc := Z.lor (u64_shl (bw_acc w) (u64_of_nat n)) masked in
  let '(buf, nb) := bw_flush (bw_buf w) acc (bw_nbits w + n) 5 in
  {| bw_buf := buf;
     bw_acc := Z.land acc (u64_sub (u64_shl 1 (u64_of_nat nb)) 1);
     bw_nbits := nb |}.

(** * The C's bit writer (compress.c:37-78) *)

(** The first [k] bytes that [bsNEEDW] stores from [bsBuff] (compress.c:60-66): each is the
    top byte, [(UChar)(bsBuff >> 24)], after which [bsBuff <<= 8] (a [UInt32]: modulo
    2^32). *)
Fixpoint bs_bytes (bsBuff : Z) (k : nat) : list Z :=
  match k with
  | O => []
  | S k => (bsBuff ≫ 24) mod 2 ^ 8 :: bs_bytes ((bsBuff ≪ 8) mod 2 ^ 32) k
  end.

(** The [BitWriter] of the C's state: the bytes [zbits[0..numZ)], then the top [bsLive] bits of
    [bsBuff], [0 ≤ bsLive ≤ 32]: their [bsLive / 8] whole bytes end [buf], and the
    [bsLive mod 8] bits after those are [acc]. *)
Definition bs_writer (zbits : list Z) (numZ bsBuff bsLive : Z) : bit_writer :=
  {| bw_buf := take (Z.to_nat numZ) zbits ++ bs_bytes bsBuff (Z.to_nat (bsLive / 8));
     bw_acc := (bsBuff ≫ (32 - bsLive)) mod 2 ^ (bsLive mod 8);
     bw_nbits := bsLive mod 8 |}.

(** * Facts for the proofs *)

Lemma bs_bytes_length b k : length (bs_bytes b k) = k.
Proof. revert b. induction k as [|k IH]; intros b; simpl; [done|]. rewrite IH. done. Qed.

(** [take (i + 1)] of a list with entry [i] replaced. Proved here by induction, as AssignCodes.v
    proves [lookup_total_insert_here], rather than with std++'s [insert] lemmas, some of which
    std++ 1.12 and std++ dev state differently (rocqspec/README.md, "Rocq versions"). *)
Lemma take_insert_here (l : list Z) (i : nat) (x : Z) :
  (i < length l)%nat → take (S i) (<[i := x]> l) = take i l ++ [x].
Proof.
  revert i. induction l as [|y l IH]; intros [|i] ?; simpl in *; try lia; try done.
  rewrite IH by lia. done.
Qed.

(** A pass of [bsNEEDW] (compress.c:61-65: [zbits[numZ] = (UChar)(bsBuff >> 24)], [numZ++],
    [bsBuff <<= 8], [bsLive -= 8], when [bsLive ≥ 8]) leaves [bs_writer] unchanged. *)
Lemma bs_writer_push (zbits : list Z) (numZ bsBuff bsLive : Z) :
  0 ≤ numZ < length zbits → 8 ≤ bsLive ≤ 32 → 0 ≤ bsBuff →
  bs_writer (<[Z.to_nat numZ := (bsBuff ≫ 24) mod 2 ^ 8]> zbits) (numZ + 1)
    ((bsBuff ≪ 8) mod 2 ^ 32) (bsLive - 8) =
  bs_writer zbits numZ bsBuff bsLive.
Proof.
  intros Hz Hl Hb. unfold bs_writer.
  assert (Hm : (bsLive - 8) mod 8 = bsLive mod 8).
  { replace (bsLive - 8) with (bsLive + (-1) * 8) by lia. apply Z.mod_add. lia. }
  assert (Hd : Z.to_nat (bsLive / 8) = S (Z.to_nat ((bsLive - 8) / 8))).
  { replace (bsLive - 8) with (bsLive + (-1) * 8) by lia. rewrite Z.div_add by lia.
    assert (1 ≤ bsLive / 8) by (apply Z.div_le_lower_bound; lia). lia. }
  rewrite Hm, Hd. f_equal.
  - replace (Z.to_nat (numZ + 1)) with (S (Z.to_nat numZ)) by lia.
    rewrite take_insert_here by lia. simpl. rewrite <- app_assoc. done.
  - pose proof (Z.mod_pos_bound bsLive 8 ltac:(lia)) as Hmb.
    assert (Hle : bsLive mod 8 ≤ bsLive - 8).
    { pose proof (Z.div_mod bsLive 8 ltac:(lia)).
      assert (1 ≤ bsLive / 8) by (apply Z.div_le_lower_bound; lia). lia. }
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i (bsLive mod 8)) as [Hlt|Hge].
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
      rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia.
      f_equal. lia.
    + rewrite !Z.mod_pow2_bits_high by lia. done.
Qed.
