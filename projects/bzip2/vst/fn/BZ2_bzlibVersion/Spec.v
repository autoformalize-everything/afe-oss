(** The funspec of [BZ2_bzlibVersion] (upstream/bzlib.c:1369-1372), about the Clight that
    clightgen makes of bzlib.c ([Bzip2VST.Clight.bzlib]); proved in Verif.v. Its one caller in
    the library, BZ2_bz__AssertH__fail (bzlib.c:53), would put [BZ2_bzlibVersion_spec] in its
    Gprog; that function is at L0 on this track, blocked by its variadic fprintf
    (results/BZ2_bz__AssertH__fail.toml).

    The C is [return BZ_VERSION;] (bzlib.c:1371), and [BZ_VERSION] is the string literal
    "1.0.8, 13-Jul-2019" (bzlib_private.h:39). clightgen makes the literal a global of the
    program, [___stringlit_6] (defined as [v___stringlit_6]: a read-only array of 19 [char], the
    18 characters and a NUL), and the body [Sreturn (Some (Evar ___stringlit_6 (tarray tschar
    19)))]: the array as an rvalue, which is its address, cast to the return type [tptr tschar].

    The function reads and writes no memory: it returns the literal's address without reading
    its bytes. So the precondition has no condition and no resource, only [GLOBALS (gv)]: the
    addresses of the program's globals, which VST needs to evaluate the address of a global.
    The postcondition gives the result exactly, [gv ___stringlit_6], and an empty SEP: a caller
    keeps every resource it holds across the call. No Oracle function models the version
    string (trial/oracle-map.tsv), so L1 is the highest level. L1 asks only for memory safety
    and the type of the result; the result is stated exactly because that is all the function
    does, and a caller needs it: BZ2_bz__AssertH__fail prints it with fprintf's %s
    (bzlib.c:43-54).

    What is at that address is in Version.v: [___stringlit_6] is a global variable of [prog]
    ([stringlit_6_in_prog_vars]) whose definition is the C string [BZ_VERSION], read-only
    ([stringlit_6_is_BZ_VERSION]), and the [globvar2pred] that VST's [main_pre] gives for it
    entails [cstring Ers BZ_VERSION (gv ___stringlit_6)], given that the address is the start
    of a block ([headptr], as for any global; [stringlit_6_cstring]). *)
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
