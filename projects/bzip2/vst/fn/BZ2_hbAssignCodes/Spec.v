(** The funspec of [BZ2_hbAssignCodes] (upstream/huffman.c:152-166), about the Clight that
    clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]); proved in Verif.v. The spec is the
    Rocq copy of the Oracle's loops in assign_codes.v, the same as the RefinedC track's. Callers
    (sendMTFValues) put [hbAssignCodes_spec] in their Gprog. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
Require Import Bzip2VST.Fn.BZ2_hbAssignCodes.assign_codes.

(** An array's contents as VST sees them: [data_at sh (tarray tint n) (ints c) p] says that
    [p] holds the [int]s [c] (for [tuchar], the bytes). *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

Lemma Znth_ints l i : 0 <= i < Zlength l -> Znth i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros. unfold ints. rewrite Znth_map; [|rewrite Zlength_map; lia].
  rewrite Znth_map; [|lia]. reflexivity.
Qed.

Definition hbAssignCodes_spec : ident * funspec :=
 DECLARE _BZ2_hbAssignCodes
  WITH sh : share, shl : share, cp : val, lp : val, c : list Z, L : list Z, mn : Z, mx : Z, a : Z
  PRE [ tptr tint, tptr tuchar, tint, tint, tint ]
    PROP (writable_share sh; readable_share shl;
          0 <= mn; mn <= mx; mx <= 20; 0 <= a <= 258; a <= Zlength L; a <= Zlength c;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) L)
    PARAMS (cp; lp; Vint (Int.repr mn); Vint (Int.repr mx); Vint (Int.repr a))
    SEP (data_at sh (tarray tint (Zlength c)) (ints c) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh (tarray tint (Zlength c)) (ints (fst (ac_before L (Z.to_nat a) mn (mx + 1) (c, 0)))) cp;
         data_at shl (tarray tuchar (Zlength L)) (ints L) lp).

