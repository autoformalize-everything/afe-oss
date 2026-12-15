(** L0 for [BZ2_bzDecompress] (upstream/bzlib.c:808-858): its formal object is
    [Bzip2VST.Clight.bzlib.f_BZ2_bzDecompress], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [BZ2_bzDecompress] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._BZ2_bzDecompress =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_BZ2_bzDecompress)).
Proof. vm_compute. reflexivity. Qed.
