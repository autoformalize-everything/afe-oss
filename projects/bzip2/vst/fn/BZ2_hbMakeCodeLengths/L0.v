(** L0 for [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148): its formal object is
    [Bzip2VST.Clight.huffman.f_BZ2_hbMakeCodeLengths], in the Clight that clightgen makes of the unmodified
    upstream/huffman.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.huffman.

(** The program clightgen made of huffman.c defines [BZ2_hbMakeCodeLengths] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.huffman.prog) ! Bzip2VST.Clight.huffman._BZ2_hbMakeCodeLengths =
    Some (Gfun (Internal Bzip2VST.Clight.huffman.f_BZ2_hbMakeCodeLengths)).
Proof. vm_compute. reflexivity. Qed.
