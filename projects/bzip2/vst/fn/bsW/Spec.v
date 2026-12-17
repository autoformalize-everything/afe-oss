(** The funspec of [bsW] (upstream/compress.c:71-78), about the Clight that clightgen makes of
    compress.c ([Bzip2VST.Clight.compress]); proved in Verif.v. Its callers in compress.c are
    [bsPutUInt32] (85-88), [bsPutUChar] (96), [sendMTFValues] (505-586) and
    [BZ2_compressBlock] (648, 650); a proof of one of them puts [bsW_spec] in its Gprog.

    [bsW] touches four fields of the [EState] [s] (bzlib_private.h:219, 232, 241, 242): it
    reads the pointer [zbits], and reads and writes [numZ], [bsBuff] and [bsLive]. It writes
    [bsLive / 8] bytes of the array [zbits] points to, from [zbits[numZ]] on
    ([bsNEEDW], compress.c:58-67), and reads none of it. So the spec owns those four fields,
    with [field_at] (the rest of the [EState], its big arrays included, stays with the caller),
    and the array as [zb], the bytes [zbits[0..numZ)] written so far, followed by [room],
    any values, initialized or not ([zbits] points into [arr2], which bzlib.c:178 allocates,
    after the block: compress.c:619).

    The postcondition applies the Oracle function itself, [write_bits]
    ([Bzip2Spec.WriteBits.write_bits], the Rocq copy of
    [Bzip2.Oracle.BitIO.BitWriter.writeBits], rocqspec/theories/WriteBits.v), to the
    [BitWriter] the state holds before the call, [bs_writer zb numZ bsBuff bsLive]: the bits
    [zbits[0..numZ)] followed by the top [bsLive] bits of [bsBuff] (trial/oracle-map.tsv). The
    state the call leaves holds [write_bits] of it. That state has the precondition's form
    again, with [zb ++ D] for [zb], the rest of [room] for [room], [bsBuff'] for [bsBuff] and
    [bsLive mod 8 + n] for [bsLive], and meets its conditions on [bsLive] and [bsBuff], so that
    a caller chains calls by meeting the conditions on the room, [numZ], [n] and [v] of the next
    one. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.compress_env.
From Bzip2Spec Require Import WriteBits.

(** [EState] (bzlib_private.h:196-266), an anonymous struct, which clightgen names [__1293]. *)
Notation t_EState := (Tstruct __1293 noattr).

(** [sh]: a writable share of the fields [numZ], [bsBuff] and [bsLive]; [shr]: a readable
    share of the field [zbits]; [shz]: a writable share of the array [zbits] points to, at
    [zp]. [zb]: the bytes [zbits[0..numZ)], so [numZ = Zlength zb]; [room]: what [zbits]
    holds after them. [bsBuff], [bsLive]: the fields. [n], [v]: the arguments. *)
Definition bsW_spec : ident * funspec :=
 DECLARE _bsW
  WITH sh : share, shr : share, shz : share, s : val, zp : val,
       zb : list Z, room : list val, bsBuff : Z, bsLive : Z, n : Z, v : Z
  PRE [ tptr t_EState, tint, tuint ]
    PROP (writable_share sh; readable_share shr; writable_share shz;
          0 <= bsLive <= 32;
          0 <= bsBuff <= Int.max_unsigned;
          bsBuff mod 2 ^ (32 - bsLive) = 0;
          bsLive / 8 <= Zlength room;
          Zlength zb + bsLive / 8 <= Int.max_signed;
          0 <= n;
          0 < bsLive mod 8 + n <= 32;
          0 <= v < 2 ^ n)
    PARAMS (s; Vint (Int.repr n); Vint (Int.repr v))
    SEP (field_at shr t_EState (DOT _zbits) zp s;
         field_at sh t_EState (DOT _numZ) (Vint (Int.repr (Zlength zb))) s;
         field_at sh t_EState (DOT _bsBuff) (Vint (Int.repr bsBuff)) s;
         field_at sh t_EState (DOT _bsLive) (Vint (Int.repr bsLive)) s;
         data_at shz (tarray tuchar (Zlength zb + Zlength room))
           (map Vint (map Int.repr zb) ++ room) zp)
  POST [ tvoid ]
    EX D : list Z, EX bsBuff' : Z,
    PROP (bs_writer (zb ++ D) (Zlength (zb ++ D)) bsBuff' (bsLive mod 8 + n) =
            write_bits (bs_writer zb (Zlength zb) bsBuff bsLive) n v;
          Zlength D = bsLive / 8;
          0 <= bsBuff' <= Int.max_unsigned;
          bsBuff' mod 2 ^ (32 - (bsLive mod 8 + n)) = 0)
    RETURN ()
    SEP (field_at shr t_EState (DOT _zbits) zp s;
         field_at sh t_EState (DOT _numZ) (Vint (Int.repr (Zlength (zb ++ D)))) s;
         field_at sh t_EState (DOT _bsBuff) (Vint (Int.repr bsBuff')) s;
         field_at sh t_EState (DOT _bsLive) (Vint (Int.repr (bsLive mod 8 + n))) s;
         data_at shz (tarray tuchar (Zlength zb + Zlength room))
           (map Vint (map Int.repr (zb ++ D)) ++ sublist (bsLive / 8) (Zlength room) room) zp).
