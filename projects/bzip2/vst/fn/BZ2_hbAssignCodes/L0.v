(** L0 for [BZ2_hbAssignCodes] (upstream/huffman.c:152-166): its formal object is
    [Bzip2VST.Clight.huffman.f_BZ2_hbAssignCodes], in the Clight that clightgen makes of the unmodified
    upstream/huffman.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.huffman.

(** The program clightgen made of huffman.c defines [BZ2_hbAssignCodes] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.huffman.prog) ! Bzip2VST.Clight.huffman._BZ2_hbAssignCodes =
    Some (Gfun (Internal Bzip2VST.Clight.huffman.f_BZ2_hbAssignCodes)).
Proof. vm_compute. reflexivity. Qed.
