(** The funspec of [mainGtU] (upstream/blocksort.c:345-469), about the Clight that clightgen
    makes of blocksort.c ([Bzip2VST.Clight.blocksort]); proved in Verif.v. Its one caller is
    [mainSimpleSort] (blocksort.c:514-516, 528-530, 542-544); a proof of it puts [mainGtU_spec]
    in its Gprog.

    [mainGtU] reads the block ([block]) and the quadrant values ([quadrant]), each with the 34
    overshoot entries after the [nblock] of the block (BZ_N_OVERSHOOT, bzlib_private.h:186-189),
    and reads and writes [*budget]. So the spec owns the two arrays under readable shares, and
    the [Int32] at [budget] under a writable share, as three separate resources.

    The postcondition applies the Oracle function itself, [main_gt]
    ([Bzip2Spec.Gt.main_gt], the Rocq copy of [Bzip2.Oracle.Compress.MainSort.gt],
    rocqspec/theories/Gt.v), to the arguments: the C returns its first component, [True] (1) or
    [False] (0) (bzlib_private.h:49-50), and leaves its second in [*budget]. The arrays are
    unchanged.

    The preconditions, and why [mainSimpleSort]'s calls meet them:
    - [8 <= nblock]: keeps every read in the arrays (below). Every call has [nblock >= 10000]:
      [BZ2_blockSort] sorts shorter blocks with [fallbackSort] (blocksort.c:1044-1045);
    - [nblock + 8 <= Int.max_signed]: [k = nblock + 8] (blocksort.c:408) is an [Int32].
      [nblock < 900000] (bzlib.c:160, 194);
    - [0 <= i1, i2 <= nblock + 14]: a call passes [ptr[j-h] + d] and [v + d], a place of the
      block plus a depth [d <= 15] ([mainQSort3] starts at [d = BZ_N_RADIX = 2],
      blocksort.c:897-900, and pushes [d + 1] only when [d <= MAIN_QSORT_DEPTH_THRESH = 14],
      blocksort.c:617, 649-651, 692, 704, so it calls [mainSimpleSort] with [d <= 15]). The twelve
      comparisons then read up to [nblock + 25], and each round from a place of at most
      [nblock + 26] reads up to [nblock + 33] and ends at most at [nblock + 26] again
      (Gt.v, [mgt_wrap_range], which needs [8 <= nblock]). [i1 <> i2] (the [AssertD] of
      blocksort.c:358, empty without [BZ_DEBUG], bzlib_private.h:70) is not needed;
    - the block holds [nblock + 34] bytes and the quadrant [nblock + 34] [UInt16]s:
      [mainSort] sets the quadrant to 0 and copies the block's first 34 bytes after its end
      (blocksort.c:772-798) before it sorts;
    - [budget <= Int.max_signed] and [Int.min_signed <= (main_gt ...).2]: [*budget] is an
      [Int32], and so is every value [( *budget)--] (blocksort.c:464) gives it. The C lowers
      [*budget] once per round that runs to its end, down to [(main_gt ...).2]; below
      [Int.min_signed] that would be a signed overflow. This is the exact condition, a
      function of the arguments. [Int.min_signed + (nblock / 8 + 2) <= budget] implies it
      (Gt.v, [main_gt_budget]: at most [nblock / 8 + 2] rounds). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.blocksort_env.
From Bzip2Spec Require Import Gt.

(** An array's contents as VST sees them: [data_at sh (tarray tuchar n) (ints l) p] says that
    [p] holds the numbers [l]. *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

(** [shb], [shq]: readable shares of the block at [bp] and of the quadrant at [qp]; [shg]: a
    writable share of the [Int32] at [gp], the argument [budget]. [B], [Q]: what the block and
    the quadrant hold, [nblock + 34] entries each. [n], [i1], [i2]: the arguments [nblock],
    [i1] and [i2]; [budget]: what [*budget] holds on entry. *)
Definition mainGtU_spec : ident * funspec :=
 DECLARE _mainGtU
  WITH shb : share, shq : share, shg : share, bp : val, qp : val, gp : val,
       B : list Z, Q : list Z, n : Z, i1 : Z, i2 : Z, budget : Z
  PRE [ tuint, tuint, tptr tuchar, tptr tushort, tuint, tptr tint ]
    PROP (readable_share shb; readable_share shq; writable_share shg;
          8 <= n; n + 8 <= Int.max_signed;
          0 <= i1 <= n + 14; 0 <= i2 <= n + 14;
          (Zlength B = n + 34)%Z; (Zlength Q = n + 34)%Z;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) B;
          Forall (fun x => 0 <= x <= 65535) Q;
          budget <= Int.max_signed;
          Int.min_signed <= snd (main_gt B Q n i1 i2 budget))
    PARAMS (Vint (Int.repr i1); Vint (Int.repr i2); bp; qp; Vint (Int.repr n); gp)
    SEP (data_at shb (tarray tuchar (n + 34)) (ints B) bp;
         data_at shq (tarray tushort (n + 34)) (ints Q) qp;
         data_at shg tint (Vint (Int.repr budget)) gp)
  POST [ tuchar ]
    PROP ()
    RETURN (Val.of_bool (fst (main_gt B Q n i1 i2 budget)))
    SEP (data_at shb (tarray tuchar (n + 34)) (ints B) bp;
         data_at shq (tarray tushort (n + 34)) (ints Q) qp;
         data_at shg tint (Vint (Int.repr (snd (main_gt B Q n i1 i2 budget)))) gp).
