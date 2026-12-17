(** L0 for [BZ2_bsInitWrite] (upstream/compress.c:37-41): its formal object is
    [Bzip2VST.Clight.compress.f_BZ2_bsInitWrite], in the Clight that clightgen makes of the unmodified
    upstream/compress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.compress.

(** The program clightgen made of compress.c defines [BZ2_bsInitWrite] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.compress.prog) ! Bzip2VST.Clight.compress._BZ2_bsInitWrite =
    Some (Gfun (Internal Bzip2VST.Clight.compress.f_BZ2_bsInitWrite)).
Proof. vm_compute. reflexivity. Qed.
