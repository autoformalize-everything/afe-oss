(** Stream ownership for [myfeof] (bzlib.c:906-912) and its two trusted
    stdio calls. The external state records only the handles open for byte
    input. Membership makes a live stream distinct from arbitrary storage.
    The FILE object itself is writable, with its contents hidden on both
    sides of each call. Buffers and other libc internals are external. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.

Definition input_stream (sh : share) (inputs : list val) (f : val) : mpred :=
  (has_ext inputs * data_at_ sh (Tstruct __IO_FILE noattr) f)%logic.

(** [fgetc] can return EOF (including on a read error) or a byte. *)
Definition fgetc_spec : ident * funspec :=
 DECLARE _fgetc
  WITH sh : share, inputs : list val, f : val
  PRE [ tptr (Tstruct __IO_FILE noattr) ]
    PROP (writable_share sh; In f inputs)
    PARAMS (f)
    SEP (input_stream sh inputs f)
  POST [ tint ]
    EX c : Z,
    PROP (c = -1 \/ 0 <= c <= Byte.max_unsigned)
    RETURN (Vint (Int.repr c))
    SEP (input_stream sh inputs f).

(** Only the byte case is needed. The caller ignores the result, so
    this contract allows pushback to fail. *)
Definition ungetc_spec : ident * funspec :=
 DECLARE _ungetc
  WITH sh : share, inputs : list val, f : val, c : Z
  PRE [ tint, tptr (Tstruct __IO_FILE noattr) ]
    PROP (writable_share sh; In f inputs; 0 <= c <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr c); f)
    SEP (input_stream sh inputs f)
  POST [ tint ]
    EX r : int,
    PROP ()
    RETURN (Vint r)
    SEP (input_stream sh inputs f).

(** The caller recovers the stream for further input. Its position,
    contents, EOF and error indicators are all unspecified. *)
Definition myfeof_spec : ident * funspec :=
 DECLARE _myfeof
  WITH sh : share, inputs : list val, f : val
  PRE [ tptr (Tstruct __IO_FILE noattr) ]
    PROP (writable_share sh; In f inputs)
    PARAMS (f)
    SEP (input_stream sh inputs f)
  POST [ tuchar ]
    EX b : bool,
    PROP ()
    RETURN (Val.of_bool b)
    SEP (input_stream sh inputs f).
