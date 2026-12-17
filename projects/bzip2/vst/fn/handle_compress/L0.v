(** L0 for [handle_compress] (upstream/bzlib.c:360-403): its formal object is
    [Bzip2VST.Clight.bzlib.f_handle_compress], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [handle_compress] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._handle_compress =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_handle_compress)).
Proof. vm_compute. reflexivity. Qed.
