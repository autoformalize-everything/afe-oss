(** L0 for [bsFinishWrite] (upstream/compress.c:45-54): its formal object is
    [Bzip2VST.Clight.compress.f_bsFinishWrite], in the Clight that clightgen makes of the unmodified
    upstream/compress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.compress.

(** The program clightgen made of compress.c defines [bsFinishWrite] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.compress.prog) ! Bzip2VST.Clight.compress._bsFinishWrite =
    Some (Gfun (Internal Bzip2VST.Clight.compress.f_bsFinishWrite)).
Proof. vm_compute. reflexivity. Qed.
