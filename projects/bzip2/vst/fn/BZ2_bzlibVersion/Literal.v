(** What [BZ2_bzlibVersion] (upstream/bzlib.c:1369-1372) returns the address of. Its body is
    [return BZ_VERSION;] (bzlib.c:1371), with [#define BZ_VERSION "1.0.8, 13-Jul-2019"]
    (bzlib_private.h:39). clightgen makes the literal a global of its own, [___stringlit_6], and
    the Clight body returns that global's address ([Evar ___stringlit_6 (tarray tschar 19)];
    Spec.v's postcondition: [gv ___stringlit_6]).

    [version_literal] says what that global is in the program clightgen made of bzlib.c: a
    read-only array of [char] (signed on x86_64), initialized with BZ_VERSION's characters, one
    byte each, then the NUL that ends a C string literal (C11 6.4.5p6), 19 bytes in all. The
    string is written here as in the header, not copied from the Clight, and [vm_compute]
    checks that the two agree. *)
From Stdlib Require Import String Ascii List.
From compcert Require Import Coqlib Maps Integers AST Ctypes Clightdefs.
Require Bzip2VST.Clight.bzlib.

(** [BZ_VERSION], bzlib_private.h:39. *)
Definition BZ_VERSION : string := "1.0.8, 13-Jul-2019".

(** The initializer of a [char] array made from a string literal: each character's code, then
    a NUL. *)
Definition literal_init (s : string) : list init_data :=
  map (fun c => Init_int8 (Int.repr (Z.of_N (N_of_ascii c)))) (list_ascii_of_string s)
    ++ Init_int8 Int.zero :: nil.

Lemma version_literal :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib.___stringlit_6 =
    Some (Gvar {| gvar_info := tarray tschar (Z.of_nat (String.length BZ_VERSION) + 1);
                  gvar_init := literal_init BZ_VERSION;
                  gvar_readonly := true;
                  gvar_volatile := false |}).
Proof. vm_compute. reflexivity. Qed.
