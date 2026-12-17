(** L0 for [default_bzalloc] (upstream/bzlib.c:101-106): its formal object is
    [Bzip2VST.Clight.bzlib.f_default_bzalloc], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [default_bzalloc] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._default_bzalloc =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_default_bzalloc)).
Proof. vm_compute. reflexivity. Qed.
