(** VST proof of [BZ2_bzlibVersion] (upstream/bzlib.c:1369-1372) against its funspec (Spec.v),
    about the Clight that clightgen makes of bzlib.c ([Bzip2VST.Clight.bzlib]).

    The body is one statement, [Sreturn (Some (Evar ___stringlit_6 (tarray tschar 19)))]. After
    [start_function] the goal is that statement from [PROP () LOCAL (gvars gv) SEP ()].
    [forward] proves it: VST's typechecker accepts the expression and its cast to the return
    type [tptr tschar] (the function has no local variables, and [Vprog] has [___stringlit_6]
    as a global of type [tarray tschar 19]), so it evaluates to the global's address
    [gv ___stringlit_6], which is the value the postcondition returns.

    The function calls nothing, so [Gprog] holds only its own spec (with VST's library). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
Require Import Bzip2VST.Fn.BZ2_bzlibVersion.Spec.

Definition Gprog : funspecs := ltac:(with_library prog [BZ2_bzlibVersion_spec]).

Lemma body_BZ2_bzlibVersion : semax_body Vprog Gprog f_BZ2_bzlibVersion BZ2_bzlibVersion_spec.
Proof.
  start_function.
  forward.
Qed.
