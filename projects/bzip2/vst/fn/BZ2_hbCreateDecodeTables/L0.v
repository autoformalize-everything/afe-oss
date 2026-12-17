(** L0 for [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200): its formal object is
    [Bzip2VST.Clight.huffman.f_BZ2_hbCreateDecodeTables], in the Clight that clightgen makes of the unmodified
    upstream/huffman.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.huffman.

(** The program clightgen made of huffman.c defines [BZ2_hbCreateDecodeTables] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.huffman.prog) ! Bzip2VST.Clight.huffman._BZ2_hbCreateDecodeTables =
    Some (Gfun (Internal Bzip2VST.Clight.huffman.f_BZ2_hbCreateDecodeTables)).
Proof. vm_compute. reflexivity. Qed.
