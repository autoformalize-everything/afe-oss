(** The funspec of [add_pair_to_block] (upstream/bzlib.c:215-247), about the Clight that
    clightgen makes of bzlib.c ([Bzip2VST.Clight.bzlib]); proved in Verif.v. Its callers,
    flush_RL (bzlib.c:254) and ADD_CHAR_TO_BLOCK in copy_input_until_stop (bzlib.c:277-278, 302,
    320), put [add_pair_to_block_spec] in their Gprog.

    The statement is the Oracle function itself: [rl_at] says which fields of [*s] (and which
    bytes of the array [s->block] points to) stand for a state of the Oracle,
    [Bzip2Spec.AddPairToBlock.rl_state] (rocqspec/theories/AddPairToBlock.v), the Rocq copy of
    [Bzip2.Oracle.Compress.Blocks.State]; before the call they stand for [S], after it for
    [add_pair_to_block S], the copy of [Bzip2.Oracle.Compress.Blocks.addPairToBlock]. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
From Bzip2Spec Require Import AddPairToBlock.

(** [EState] (bzlib_private.h:196-266): clightgen names the anonymous struct [__1293]. *)
Notation EState := (Tstruct __1293 noattr).

(** An array's contents as VST sees them: [ints l] for the numbers [l]. *)
Definition ints (l : list Z) : list val := map Vint (map Int.repr l).

(** [s->inUse]'s flags (bzlib_private.h:237): [True] is 1 and [False] is 0 (bzlib_private.h:49-50). *)
Definition flags (l : list bool) : list val := ints (map Z.b2z l).

(** [s->state_in_ch] for the Oracle's [ch]: [Some c] is [c], [None] is 256 (no run pending, as
    init_RL sets it, bzlib.c:133; Blocks.lean:72, 77-78). *)
Definition ch_val (o : option Z) : Z :=
  match o with Some c => c | None => 256 end.

(** The bytes a run of [n] adds to the block: [n] for a run of 1 to 3 (bzlib.c:225-236), else
    four copies of the byte and the count [n - 4] (bzlib.c:237-245). *)
Definition run_bytes (n : Z) : Z := if n <=? 3 then n else 5.

(** [s] stands for the Oracle's state [S]: [s->block] is [bp], an array of [cap] bytes whose first
    [nblock] are [rl_block S], with [nblock = length (rl_block S)], then the bytes [rest]; and
    [s->blockCRC], [s->inUse], [s->state_in_ch], [s->state_in_len] are [rl_crc S],
    [rl_in_use S], [rl_ch S] and [rl_len S]. The six fields are under the share [sh], the
    array under [shb]; nothing else of [*s] is part of it. *)
Local Open Scope logic.
Definition rl_at (sh shb : share) (S : rl_state) (cap : Z) (rest : list val) (bp s : val) : mpred :=
  field_at sh EState (DOT _block) bp s *
  field_at sh EState (DOT _nblock) (Vint (Int.repr (Zlength (rl_block S)))) s *
  field_at sh EState (DOT _blockCRC) (Vint (Int.repr (rl_crc S))) s *
  field_at sh EState (DOT _inUse) (flags (rl_in_use S)) s *
  field_at sh EState (DOT _state_in_ch) (Vint (Int.repr (ch_val (rl_ch S)))) s *
  field_at sh EState (DOT _state_in_len) (Vint (Int.repr (rl_len S))) s *
  data_at shb (tarray tuchar cap) (ints (rl_block S) ++ rest) bp.
Local Close Scope logic.

(** [gv]: the program's globals, of which the function reads [BZ2_crc32Table] (bzlib_private.h:155,
    through BZ_UPDATE_CRC, bzlib_private.h:167-172). [sh], [shb], [sht]: the shares of [*s]'s six
    fields, of the block array and of the table. [s]: the argument. [S]: the Oracle's state
    that [*s] stands for, with [rl_ch S = Some c]. [bp], [cap], [rest]: the block array, its
    size and the bytes in it past [rl_block S]. *)
Definition add_pair_to_block_spec : ident * funspec :=
 DECLARE _add_pair_to_block
  WITH gv : globals, sh : share, shb : share, sht : share, s : val, S : rl_state, c : Z,
       bp : val, cap : Z, rest : list val
  PRE [ tptr EState ]
    PROP (writable_share sh; writable_share shb; readable_share sht;
          rl_ch S = Some c; 0 <= c < 256;
          1 <= rl_len S <= 255;
          0 <= rl_crc S <= Int.max_unsigned;
          Zlength (rl_in_use S) = 256;
          Forall (fun x => 0 <= x <= Byte.max_unsigned) (rl_block S);
          (Zlength (rl_block S) + Zlength rest = cap)%Z;
          (Zlength (rl_block S) + run_bytes (rl_len S) <= cap)%Z;
          (Zlength (rl_block S) + run_bytes (rl_len S) <= Int.max_signed)%Z)
    PARAMS (s) GLOBALS (gv)
    SEP (rl_at sh shb S cap rest bp s;
         data_at sht (tarray tuint 256) (ints crc_table) (gv _BZ2_crc32Table))
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (rl_at sh shb (add_pair_to_block S) cap
           (sublist (run_bytes (rl_len S)) (Zlength rest) rest) bp s;
         data_at sht (tarray tuint 256) (ints crc_table) (gv _BZ2_crc32Table)).
