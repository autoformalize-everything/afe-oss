(** L0 for [BZ2_bzRead] (upstream/bzlib.c:1164-1220): its formal object is
    [Bzip2VST.Clight.bzlib.f_BZ2_bzRead], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [BZ2_bzRead] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._BZ2_bzRead =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_BZ2_bzRead)).
Proof. vm_compute. reflexivity. Qed.
