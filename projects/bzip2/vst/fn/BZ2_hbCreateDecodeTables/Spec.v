(** The funspec of [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200), about the Clight
    that clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]); proved in Verif.v. A proof of
    its one caller, BZ2_decompress (decompress.c:345-351), would put
    [BZ2_hbCreateDecodeTables_spec] in its Gprog; that function is at L0 on this track, blocked
    by its gotos (results/BZ2_decompress.toml).

    The postcondition applies the Oracle function itself:
    [Bzip2Spec.CreateDecodeTables.create_decode_tables] (rocqspec/theories/CreateDecodeTables.v),
    the Rocq copy of [Bzip2.Oracle.Decompress.Huffman.createDecodeTables], to the first
    [alphaSize] lengths, as the Oracle's [length] ([alphaSize = length.size]). Its result is the
    Oracle's [Tables]; the out-parameters [limit], [base] and [perm] are its fields ([minLen], the
    fourth field, is the argument):
    - [limit[0..23)] is its [limit] and [base[0..23)] its [base]: the C sets those 23 entries
      ([BZ_MAX_CODE_LEN], huffman.c:185, 190) and no others;
    - [perm[0..pp)] is the first [pp] entries of its [perm], where [pp = n_coded length alphaSize
      minLen maxLen] is the number of the first [alphaSize] symbols whose length is in
      [minLen..maxLen]: the entries the C sets (huffman.c:180-183). The C leaves the rest of
      [perm] as it was; the Oracle has 0 there.
    Every other entry of the three arrays keeps its contents, which may be uninitialized on entry
    ([s->limit], [s->base], [s->perm] are in the DState that bzlib.c:508 allocates, and only this
    function writes them). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import CreateDecodeTables.

(** An array's contents as VST sees them: [data_at sh (tarray tint n) (ints l) p] says that [p]
    holds the integers [l]. *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

(** The number of the first [a] symbols of [L] whose length is in [mn..mx]: the entries of
    [perm] that huffman.c:180-183 sets. *)
Definition n_coded (L : list Z) (a mn mx : Z) : Z :=
  Zlength (filter (fun x => (mn <=? x) && (x <=? mx))%bool (sublist 0 a L)).

(** [lv], [bv], [pv]: what [limit], [base], [perm] hold on entry, any values. [L]: the bytes
    [length] holds. [mn], [mx], [a]: [minLen], [maxLen], [alphaSize]. *)
Definition BZ2_hbCreateDecodeTables_spec : ident * funspec :=
 DECLARE _BZ2_hbCreateDecodeTables
  WITH sh : share, shl : share, limp : val, basep : val, permp : val, lp : val,
       lv : list val, bv : list val, pv : list val, L : list Z, mn : Z, mx : Z, a : Z
  PRE [ tptr tint, tptr tint, tptr tint, tptr tuchar, tint, tint, tint ]
    PROP (writable_share sh; readable_share shl;
          0 <= mn <= 21; 0 <= mx <= 21; 0 <= a <= 258;
          23 <= Zlength lv; 23 <= Zlength bv; a <= Zlength pv; a <= Zlength L;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) L;
          Forall (fun x => x <= 21) (sublist 0 a L))
    PARAMS (limp; basep; permp; lp; Vint (Int.repr mn); Vint (Int.repr mx); Vint (Int.repr a))
    SEP (data_at sh (tarray tint (Zlength lv)) lv limp;
         data_at sh (tarray tint (Zlength bv)) bv basep;
         data_at sh (tarray tint (Zlength pv)) pv permp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh (tarray tint (Zlength lv))
           (ints (dt_limit (create_decode_tables (sublist 0 a L) mn mx))
              ++ sublist 23 (Zlength lv) lv) limp;
         data_at sh (tarray tint (Zlength bv))
           (ints (dt_base (create_decode_tables (sublist 0 a L) mn mx))
              ++ sublist 23 (Zlength bv) bv) basep;
         data_at sh (tarray tint (Zlength pv))
           (ints (sublist 0 (n_coded L a mn mx)
                    (dt_perm (create_decode_tables (sublist 0 a L) mn mx)))
              ++ sublist (n_coded L a mn mx) (Zlength pv) pv) permp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp).
