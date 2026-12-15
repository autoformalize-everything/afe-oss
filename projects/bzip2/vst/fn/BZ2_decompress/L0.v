(** L0 for [BZ2_decompress] (upstream/decompress.c:106-647): its formal object is
    [Bzip2VST.Clight.decompress.f_BZ2_decompress], in the Clight that clightgen makes of the unmodified
    upstream/decompress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.decompress.

(** The program clightgen made of decompress.c defines [BZ2_decompress] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.decompress.prog) ! Bzip2VST.Clight.decompress._BZ2_decompress =
    Some (Gfun (Internal Bzip2VST.Clight.decompress.f_BZ2_decompress)).
Proof. vm_compute. reflexivity. Qed.
