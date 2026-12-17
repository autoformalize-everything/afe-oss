(** L0 for [BZ2_bzerror] (upstream/bzlib.c:1562-1569): its formal object is
    [Bzip2VST.Clight.bzlib.f_BZ2_bzerror], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [BZ2_bzerror] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._BZ2_bzerror =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_BZ2_bzerror)).
Proof. vm_compute. reflexivity. Qed.
