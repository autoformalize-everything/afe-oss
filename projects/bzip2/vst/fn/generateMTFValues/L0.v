(** L0 for [generateMTFValues] (upstream/compress.c:119-231): its formal object is
    [Bzip2VST.Clight.compress.f_generateMTFValues], in the Clight that clightgen makes of the unmodified
    upstream/compress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.compress.

(** The program clightgen made of compress.c defines [generateMTFValues] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.compress.prog) ! Bzip2VST.Clight.compress._generateMTFValues =
    Some (Gfun (Internal Bzip2VST.Clight.compress.f_generateMTFValues)).
Proof. vm_compute. reflexivity. Qed.
