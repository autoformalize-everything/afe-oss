(** The funspec of [BZ2_bzlibVersion] (upstream/bzlib.c:1369-1372), about the Clight that
    clightgen makes of bzlib.c ([Bzip2VST.Clight.bzlib]); proved in Verif.v. Its one caller in
    the library, [BZ2_bz__AssertH__fail] (bzlib.c:53), would put [BZ2_bzlibVersion_spec] in its
    Gprog.

    The C is [return BZ_VERSION;] (bzlib.c:1371), with [BZ_VERSION] the string literal
    ["1.0.8, 13-Jul-2019"] (bzlib_private.h:39). clightgen makes the literal a global of its
    own, [___stringlit_6] ([Bzip2VST.Clight.bzlib.v___stringlit_6]: a read-only [char[19]]), and
    the body [Sreturn (Some (Evar ___stringlit_6 (tarray tschar 19)))]: the array's address,
    converted to [char *].

    The function takes no argument and reads and writes no memory (it returns the string's
    address without reading the string), so [SEP] is empty in both PRE and POST: a caller frames
    whatever it holds, including the string's bytes. [GLOBALS (gv)]: [gv] gives the address of
    each global ([gvars_denote]); the result is exactly [gv ___stringlit_6]. Literal.v proves
    what that global holds: BZ_VERSION's 18 characters and a NUL, read only. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.

Definition BZ2_bzlibVersion_spec : ident * funspec :=
 DECLARE _BZ2_bzlibVersion
  WITH gv : globals
  PRE [ ]
    PROP ()
    PARAMS ()
    GLOBALS (gv)
    SEP ()
  POST [ tptr tschar ]
    PROP ()
    RETURN (gv ___stringlit_6)
    SEP ().
