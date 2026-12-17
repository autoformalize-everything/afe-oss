(** L0 for [flush_RL] (upstream/bzlib.c:251-256): its formal object is
    [Bzip2VST.Clight.bzlib.f_flush_RL], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [flush_RL] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._flush_RL =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_flush_RL)).
Proof. vm_compute. reflexivity. Qed.
