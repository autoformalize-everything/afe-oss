(** Why [BZ2_bz__AssertH__fail] (upstream/bzlib.c:41-85) stays at L0 on this track: Clight's
    semantics has no step for its first fprintf call (bzlib.c:43-54), which every call of the
    function reaches.

    The C passes four arguments to fprintf: stderr, the format of bzlib.c:44-51 (it has a %d and
    a %s), errcode and BZ2_bzlibVersion() (bzlib.c:53). fprintf is declared
    [int fprintf(FILE *, const char *, ...)]. In the Clight that clightgen makes of bzlib.c
    (clight/bzlib.v, [f_BZ2_bz__AssertH__fail]), the call site gives fprintf the type of its
    declaration: the two fixed parameters [FILE *] and [char *], with [cc_vararg = Some 2]. The
    call still passes four arguments ([first_fprintf_is]).

    Clight has one rule for a call, [step_call] (compcert/cfrontend/Clight.v:574-581). It takes the
    parameter types [tyargs] from [classify_fun (typeof a)] and evaluates the arguments with
    [eval_exprlist e le m al tyargs vargs] (Clight.v:443-450), which pairs each argument with one
    parameter type. Four arguments never pair up with two types ([first_fprintf_args_mismatch]),
    so a state that is about to execute this call has no step ([first_fprintf_stuck]): in Clight's
    semantics the call goes wrong. VST's operational semantics has the same rule
    (VST/veric/Clight_core.v:186-193), and its typechecker refuses the call for the same reason
    (results/BZ2_bz__AssertH__fail.toml, [blocked]). CompCert's compiler does translate such a
    call: Cshmgen.transl_arglist casts the extra arguments with default_argument_conversion
    ("Tolerance for calls to K&R or variadic functions", compcert/cfrontend/Cshmgen.v:581-598).
    The semantics, which VST's soundness is stated against, gives the call no meaning. *)
From compcert Require Import Coqlib Maps Integers Values AST Ctypes Cop Clight Clightdefs.
Require Import Bzip2VST.Clight.bzlib.

(** The call of bzlib.c:43-54 as it stands in the Clight body: the third statement, after
    [_t'1 = BZ2_bzlibVersion()] and [_t'3 = stderr], which clightgen hoists out of the
    arguments. Taken from [fn_body], so it is the body's own statement. *)
Definition first_fprintf : statement :=
  match fn_body f_BZ2_bz__AssertH__fail with
  | Ssequence (Ssequence _ (Ssequence _ c)) _ => c
  | _ => Sskip
  end.

(** fprintf's calling convention and fixed parameters in the program, as declared
    (the [_fprintf] entry of [global_definitions] in clight/bzlib.v). *)
Definition fprintf_cc : calling_convention :=
  {| cc_vararg := Some 2; cc_unproto := false; cc_structret := false |}.
Definition fprintf_params : list type :=
  tptr (Tstruct __IO_FILE noattr) :: tptr tschar :: nil.

(** Two parameters in the call site's type, four arguments. *)
Lemma first_fprintf_is :
  first_fprintf =
  Scall None (Evar _fprintf (Tfunction fprintf_params tint fprintf_cc))
    (Etempvar _t'3 (tptr (Tstruct __IO_FILE noattr)) ::
     Evar ___stringlit_1 (tarray tschar 413) ::
     Etempvar _errcode tint ::
     Etempvar _t'1 (tptr tschar) :: nil).
Proof. reflexivity. Qed.

(** Whatever the global environment, local variables, temporaries and memory, the arguments of
    this call cannot be evaluated against the parameter types its function expression has: the
    premise [eval_exprlist] of [step_call] never holds for it. *)
Lemma first_fprintf_args_mismatch :
  forall a al, first_fprintf = Scall None a al ->
  forall tyargs tyres cconv, classify_fun (typeof a) = fun_case_f tyargs tyres cconv ->
  forall ge e le m vargs, ~ eval_exprlist ge e le m al tyargs vargs.
Proof.
  intros a al Hs tyargs tyres cconv Hcl ge e le m vargs Hev.
  rewrite first_fprintf_is in Hs. injection Hs as Ha Hal. subst a al.
  simpl in Hcl. injection Hcl as Htys _ _. subst tyargs.
  inversion Hev as [|? ? ? ? ? ? ? _ _ Hev1]; subst.
  inversion Hev1 as [|? ? ? ? ? ? ? _ _ Hev2]; subst.
  inversion Hev2.
Qed.

(** Hence Clight is stuck there: no step, in any function, continuation and state, and with
    either way of entering functions ([fe]: [function_entry1] or [function_entry2]).
    [Print Assumptions] lists, besides allowed axioms, [Events.external_functions_sem] and
    [Events.inline_assembly_sem] (compcert/common/Events.v:1483, 1490): CompCert's declared, not
    defined, semantics of external calls and inline assembly, which [Clight.step] mentions
    through [external_call]. They are not on this track's list of allowed axioms (AGENTS.md), so
    this lemma is not in the record's [theorems]; [first_fprintf_args_mismatch], the fact it
    rests on, is. *)
Lemma first_fprintf_stuck :
  forall ge fe f k e le m t s,
  ~ Clight.step ge fe (State f first_fprintf k e le m) t s.
Proof.
  intros ge fe f k e le m t s Hstep.
  pose proof first_fprintf_is as Hs.
  rewrite Hs in Hstep.
  inversion Hstep; subst;
    try match goal with H : _ = _ \/ _ = _ |- _ => destruct H as [H|H]; discriminate H end.
  eapply first_fprintf_args_mismatch; eauto.
Qed.
