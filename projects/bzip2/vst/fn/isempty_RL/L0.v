(** L0 for [isempty_RL] (upstream/bzlib.c:138-144): its formal object is
    [Bzip2VST.Clight.bzlib.f_isempty_RL], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [isempty_RL] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._isempty_RL =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_isempty_RL)).
Proof. vm_compute. reflexivity. Qed.
