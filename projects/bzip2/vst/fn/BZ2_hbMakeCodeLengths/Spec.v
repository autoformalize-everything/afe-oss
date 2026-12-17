(** The funspec of [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148), about the Clight that
    clightgen makes of huffman.c ([Bzip2VST.Clight.huffman]); proved in Verif.v. Its one caller,
    sendMTFValues (compress.c:450-451), would put [BZ2_hbMakeCodeLengths_spec] in its Gprog.

    The postcondition applies the Oracle function itself:
    [Bzip2Spec.MakeCodeLengths.make_code_lengths] (rocqspec/theories/MakeCodeLengths.v), the
    Rocq copy of [Bzip2.Oracle.Compress.Huffman.makeCodeLengths], to the frequencies [F]
    ([alphaSize = length F]) and [maxLen]. [len[0..alphaSize)] holds its result, each entry as
    the byte [len[i-1] = j] stores (huffman.c:119): the [Int32] [j] converted to [UChar], i.e.
    modulo 256 ([len_bytes]). The postcondition also says that every length is in
    [0..maxLen], so for [maxLen <= 255] (sendMTFValues passes 17) each byte is the length itself.

    VST proves partial correctness: if the call returns, this holds. The C loops forever on some
    inputs, and those are not excluded here: with [maxLen] below what the weights allow (the
    outer loop never ends), or with frequencies whose sum makes a merged weight reach [2 ^ 31]
    (huffman.c:105; the [UPHEAP] after it then never ends: Up.v's [up3_doomed_semax], used in
    Merge.v's [merge_pass]).

    The preconditions:
    - [0 < alphaSize <= 258] ([BZ_MAX_ALPHA_SIZE], the size of the C's local arrays,
      huffman.c:75-77);
    - every frequency in [0 .. 2^23): huffman.c:80 shifts it (0 counted as 1) left by 8 in an
      [Int32], which is undefined in C for a negative value or one of [2^23] or more;
    - [maxLen] an [Int32] (the argument's type);
    - [len] holds [alphaSize] bytes, writable, and [freq] [alphaSize] [Int32]s, readable; the two
      are separate (one [SEP]). sendMTFValues passes [&s->len[t][0]] and [&s->rfreq[t][0]],
      fields of its [EState]. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.

(** An array's contents as VST sees them: [data_at sh (tarray tint n) (ints l) p] says that [p]
    holds the integers [l]. *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

(** The bytes [len] holds for the lengths [l]: [len[i-1] = j] (huffman.c:119) converts each
    [Int32] length to [UChar]. *)
Definition len_bytes (l : list Z) : list val := map (fun x => Vint (Int.zero_ext 8 (Int.repr x))) l.

(** [F]: the frequencies [freq] holds; [mx]: [maxLen]. *)
Definition BZ2_hbMakeCodeLengths_spec : ident * funspec :=
 DECLARE _BZ2_hbMakeCodeLengths
  WITH shl : share, shf : share, lenp : val, freqp : val, F : list Z, mx : Z
  PRE [ tptr tuchar, tptr tint, tint, tint ]
    PROP (writable_share shl; readable_share shf;
          0 < Zlength F <= 258;
          Forall (fun f => 0 <= f < 2 ^ 23) F;
          Int.min_signed <= mx <= Int.max_signed)
    PARAMS (lenp; freqp; Vint (Int.repr (Zlength F)); Vint (Int.repr mx))
    SEP (data_at_ shl (tarray tuchar (Zlength F)) lenp;
         data_at shf (tarray tint (Zlength F)) (ints F) freqp)
  POST [ tvoid ]
    PROP (Forall (fun x => 0 <= x <= mx) (make_code_lengths F mx))
    RETURN ()
    SEP (data_at shl (tarray tuchar (Zlength F)) (len_bytes (make_code_lengths F mx)) lenp;
         data_at shf (tarray tint (Zlength F)) (ints F) freqp).
