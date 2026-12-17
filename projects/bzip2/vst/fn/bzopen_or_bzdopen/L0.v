(** L0 for [bzopen_or_bzdopen] (upstream/bzlib.c:1385-1454): its formal object is
    [Bzip2VST.Clight.bzlib.f_bzopen_or_bzdopen], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [bzopen_or_bzdopen] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._bzopen_or_bzdopen =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_bzopen_or_bzdopen)).
Proof. vm_compute. reflexivity. Qed.
