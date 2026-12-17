(** L0 for [default_bzfree] (upstream/bzlib.c:108-112): its formal object is
    [Bzip2VST.Clight.bzlib.f_default_bzfree], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [default_bzfree] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._default_bzfree =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_default_bzfree)).
Proof. vm_compute. reflexivity. Qed.
