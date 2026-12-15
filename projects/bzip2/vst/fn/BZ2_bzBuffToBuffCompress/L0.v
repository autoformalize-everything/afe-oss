(** L0 for [BZ2_bzBuffToBuffCompress] (upstream/bzlib.c:1250-1298): its formal object is
    [Bzip2VST.Clight.bzlib.f_BZ2_bzBuffToBuffCompress], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [BZ2_bzBuffToBuffCompress] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._BZ2_bzBuffToBuffCompress =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_BZ2_bzBuffToBuffCompress)).
Proof. vm_compute. reflexivity. Qed.
