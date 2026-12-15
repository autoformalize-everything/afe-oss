(** L0 for [myfeof] (upstream/bzlib.c:906-912): its formal object is
    [Bzip2VST.Clight.bzlib.f_myfeof], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [myfeof] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._myfeof =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_myfeof)).
Proof. vm_compute. reflexivity. Qed.
