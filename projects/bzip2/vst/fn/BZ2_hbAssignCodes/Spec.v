(** The funspec of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166), about the Clight that
    clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]); proved in Verif.v. Callers
    (sendMTFValues, compress.c:490) put [BZ2_hbAssignCodes_spec] in their Gprog.

    The postcondition applies the Oracle function itself: [Bzip2Spec.AssignCodes.assign_codes]
    (rocqspec/theories/AssignCodes.v), the Rocq copy of
    [Bzip2.Oracle.Compress.Huffman.assignCodes], to the first [alphaSize] lengths, as the
    Oracle's [length] ([alphaSize = length.size]). The Oracle starts [code] from zeros, the C
    from whatever [code] holds (possibly uninitialized); both set [code[i]] only for a symbol
    whose length is in [[minLen, maxLen]] (huffman.c:161-163), so every other entry is 0 in the
    Oracle's result and unchanged in the C's. The postcondition says it entry by entry: the
    Oracle's code where the C writes, the old contents elsewhere. When every length is in
    [[minLen, maxLen]], as sendMTFValues makes sure (compress.c:482-489), that is
    [code[0..alphaSize) = assign_codes length[0..alphaSize) minLen maxLen]: Post.v. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import AssignCodes.

(** An array's contents as VST sees them: [data_at sh (tarray tuchar n) (ints l) p] says that
    [p] holds the bytes [l]. *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

Lemma Znth_ints l i : 0 <= i < Zlength l -> Znth i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros. unfold ints. rewrite Znth_map; [|rewrite Zlength_map; lia].
  rewrite Znth_map; [|lia]. reflexivity.
Qed.

(** [cv]: what [code] holds on entry, any values ([Vundef] for an entry never written: [s->code]
    is malloc'd memory, bzlib.c:168, and only this function writes it). [L]: the bytes [length]
    holds. [mn], [mx], [a]: [minLen], [maxLen], [alphaSize]. *)
Definition BZ2_hbAssignCodes_spec : ident * funspec :=
 DECLARE _BZ2_hbAssignCodes
  WITH sh : share, shl : share, cp : val, lp : val, cv : list val, L : list Z,
       mn : Z, mx : Z, a : Z
  PRE [ tptr tint, tptr tuchar, tint, tint, tint ]
    PROP (writable_share sh; readable_share shl;
          0 <= mn <= Int.max_signed; Int.min_signed <= mx <= 20;
          0 <= a <= 258; a <= Zlength L; a <= Zlength cv;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) L)
    PARAMS (cp; lp; Vint (Int.repr mn); Vint (Int.repr mx); Vint (Int.repr a))
    SEP (data_at sh (tarray tint (Zlength cv)) cv cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp)
  POST [ tvoid ]
    EX cv' : list val,
    PROP (Zlength cv' = Zlength cv;
          forall i, 0 <= i < Zlength cv ->
            Znth i cv' =
              if ((i <? a) && (mn <=? Znth i L) && (Znth i L <=? mx))%bool
              then Vint (Int.repr (Znth i (assign_codes (sublist 0 a L) mn mx)))
              else Znth i cv)
    RETURN ()
    SEP (data_at sh (tarray tint (Zlength cv)) cv' cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp).
