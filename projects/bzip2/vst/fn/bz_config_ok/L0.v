(** L0 for [bz_config_ok] (upstream/bzlib.c:90-97): its formal object is
    [Bzip2VST.Clight.bzlib.f_bz_config_ok], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [bz_config_ok] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._bz_config_ok =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_bz_config_ok)).
Proof. vm_compute. reflexivity. Qed.
