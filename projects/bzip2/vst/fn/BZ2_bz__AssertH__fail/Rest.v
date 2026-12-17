(** The rest of [BZ2_bz__AssertH__fail]'s body (upstream/bzlib.c:41-85) verifies in VST: every
    statement before and after the variadic fprintf call of bzlib.c:43-54 ([Stuck.first_fprintf]),
    the one statement that keeps the function at L0 (Stuck.v; results/BZ2_bz__AssertH__fail.toml).

    The Clight body is [Ssequence (Ssequence s_version (Ssequence s_stderr first_fprintf)) s_tail]
    ([body_is]), each part taken from [fn_body] itself:
    - [s_version]: [_t'1 = BZ2_bzlibVersion()], the %s argument (bzlib.c:53), which clightgen
      evaluates before the call;
    - [s_stderr]: [_t'3 = stderr], the stream argument (bzlib.c:43);
    - [first_fprintf]: the call fprintf(stderr, format, errcode, _t'1) (bzlib.c:43-54);
    - [s_tail]: [if (errcode == 1007) { _t'2 = stderr; fprintf(_t'2, note); }] (bzlib.c:56-82),
      then [exit(3)] (bzlib.c:84).

    [semax_version], [semax_stderr] and [semax_tail] are VST triples for these three statements,
    in the function's own type context [Delta_fn] (the one [semax_body] uses), each from a
    satisfiable precondition. The postcondition of [semax_stderr] is the precondition of
    [semax_tail]. A rule that gave the variadic call this same state back, as a call of fprintf
    that returns would, would join the three with [semax_seq] into the whole body: from the
    precondition of [semax_version] to the postcondition [False] (the function exits). That rule
    is what VST 2.17 lacks (forward_call leaves [typecheck_error wrong_signature]), and Clight's
    semantics has no step to justify it (Stuck.v).

    [Gprog] holds the specs of the three functions the body calls:
    - [BZ2_bzlibVersion_spec]: the callee's proved spec (fn/BZ2_bzlibVersion/Spec.v,
      results/BZ2_bzlibVersion.toml at L1), used through forward_call, not its code;
    - [exit_spec']: VST's spec of exit (VST/floyd/library.v:52-57): any int, no memory,
      postcondition [False]. Listed by hand: [with_library] from VST.floyd.proofauto
      (VST/floyd/forward.v:4893-4894) adds no library spec, and the one from VST.floyd.library
      (library.v:179-192) also adds malloc's and free's specs for bzlib.c, whose [mem_mgr] and
      [malloc_token] are not among the allowed axioms;
    - [fprintf_spec]: written here and trusted, at the program's type of fprintf (two fixed
      parameters, [cc_vararg = Some 2]). It is only used for the call that passes no variadic
      argument (bzlib.c:57-81). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Bzip2VST.Clight.bzlib_env.
Require Import Bzip2VST.Fn.BZ2_bzlibVersion.Spec.
Require Import Bzip2VST.Fn.BZ2_bz__AssertH__fail.Stuck.

Definition s_version : statement :=
  match fn_body f_BZ2_bz__AssertH__fail with
  | Ssequence (Ssequence c _) _ => c
  | _ => Sskip
  end.

Definition s_stderr : statement :=
  match fn_body f_BZ2_bz__AssertH__fail with
  | Ssequence (Ssequence _ (Ssequence c _)) _ => c
  | _ => Sskip
  end.

Definition s_tail : statement :=
  match fn_body f_BZ2_bz__AssertH__fail with
  | Ssequence _ c => c
  | _ => Sskip
  end.

Lemma body_is :
  fn_body f_BZ2_bz__AssertH__fail =
  Ssequence (Ssequence s_version (Ssequence s_stderr first_fprintf)) s_tail.
Proof. reflexivity. Qed.

(** Trusted: fprintf called with a stream and a format and nothing after them. It reads the
    format, a C string under a readable share, and gives it back; it returns some int. The
    format may contain no '%' (byte 37): with no argument after the format, a conversion that
    takes an argument would be undefined (C11 7.21.6.1p2), and no '%' at all is the simple
    condition that rules it out. The stream is passed as is: VST has no model of stdio
    (AGENTS.md), so the spec trusts fprintf with the value that stderr holds. *)
Definition fprintf_spec : ident * funspec :=
  (_fprintf,
   NDmk_funspec (fprintf_params, tint) fprintf_cc
     (val * val * share * list byte)
     (fun x => match x with (stream, fmt, sh, s) =>
        PROP (readable_share sh; ~ In (Byte.repr 37) s)
        PARAMS (stream; fmt)
        SEP (cstring sh s fmt) end%argsassert)
     (fun x => match x with (stream, fmt, sh, s) =>
        EX r : int, PROP () RETURN (Vint r) SEP (cstring sh s fmt) end%assert)).

(** The note that the second call prints (bzlib.c:58-80, clightgen's [___stringlit_2]) has no
    '%': no byte of its initializer is 37. *)
Lemma note_has_no_percent :
  forallb (fun d => match d with Init_int8 i => negb (Int.eq i (Int.repr 37)) | _ => true end)
    (gvar_init v___stringlit_2) = true.
Proof. vm_compute. reflexivity. Qed.

Definition Gprog : funspecs := [(_exit, exit_spec'); BZ2_bzlibVersion_spec; fprintf_spec].

Definition Delta_fn : tycontext := func_tycontext f_BZ2_bz__AssertH__fail Vprog Gprog nil.

Section Triples.
Context (Espec : OracleKind) (errcode : Z) (gv : globals)
        (sh : share) (stream : val)
        (sh1 : share) (s1 : list byte) (sh2 : share) (s2 : list byte)
        (sh6 : share) (s6 : list byte).

(** The memory the function reads, held all along: the variable stderr (a [FILE *]) and the
    three string literals the two calls read, the format of bzlib.c:44-51 ([___stringlit_1]),
    the note of bzlib.c:58-80 ([___stringlit_2]) and BZ_VERSION, the %s ([___stringlit_6]). *)
Definition resources : list mpred :=
  [data_at sh (tptr (Tstruct __IO_FILE noattr)) stream (gv _stderr);
   cstring sh1 s1 (gv ___stringlit_1); cstring sh2 s2 (gv ___stringlit_2);
   cstring sh6 s6 (gv ___stringlit_6)].

(** [_t'1 = BZ2_bzlibVersion()]: the callee's proved spec gives [_t'1 = gv ___stringlit_6]. *)
Lemma semax_version :
  semax Delta_fn
    (PROPx nil (LOCALx [temp _errcode (Vint (Int.repr errcode)); gvars gv] (SEPx resources)))
    s_version
    (normal_ret_assert
      (PROPx nil (LOCALx [temp _t'1 (gv ___stringlit_6); temp _errcode (Vint (Int.repr errcode));
                          gvars gv] (SEPx resources)))).
Proof.
unfold Delta_fn, resources, s_version; simpl fn_body; cbv match.
simplify_func_tycontext. abbreviate_semax.
forward_call gv.
entailer!.
Qed.

(** [_t'3 = stderr]: a load from the variable stderr, which holds a pointer (or null). *)
Lemma semax_stderr :
  readable_share sh -> is_pointer_or_null stream ->
  semax Delta_fn
    (PROPx nil (LOCALx [temp _t'1 (gv ___stringlit_6); temp _errcode (Vint (Int.repr errcode));
                        gvars gv] (SEPx resources)))
    s_stderr
    (normal_ret_assert
      (PROPx nil (LOCALx [temp _t'3 stream; temp _t'1 (gv ___stringlit_6);
                          temp _errcode (Vint (Int.repr errcode)); gvars gv] (SEPx resources)))).
Proof.
intros Hsh Hs.
unfold Delta_fn, resources, s_stderr; simpl fn_body; cbv match.
simplify_func_tycontext. abbreviate_semax.
forward.
entailer!.
Qed.

(** The rest, from the state [semax_stderr] ends in: the test, the second fprintf on the
    errcode == 1007 path, and exit(3). exit does not return, so any postcondition [R] holds. *)
Lemma semax_tail :
  readable_share sh -> is_pointer_or_null stream -> readable_share sh2 ->
  ~ In (Byte.repr 37) s2 ->
  forall R : ret_assert,
  semax Delta_fn
    (PROPx nil (LOCALx [temp _t'3 stream; temp _t'1 (gv ___stringlit_6);
                        temp _errcode (Vint (Int.repr errcode)); gvars gv] (SEPx resources)))
    s_tail R.
Proof.
intros Hsh Hs Hsh2 Hpct R.
unfold Delta_fn, resources, s_tail; simpl fn_body; cbv match.
simplify_func_tycontext. abbreviate_semax.
forward_if (PROP () LOCAL (temp _errcode (Vint (Int.repr errcode)); gvars gv)
            SEP (data_at sh (tptr (Tstruct __IO_FILE noattr)) stream (gv _stderr);
                 cstring sh1 s1 (gv ___stringlit_1); cstring sh2 s2 (gv ___stringlit_2);
                 cstring sh6 s6 (gv ___stringlit_6))).
- forward.
  forward_call (stream, gv ___stringlit_2, sh2, s2).
  entailer!.
- forward.
  entailer!.
- forward_call 3.
  contradiction.
Qed.

End Triples.
