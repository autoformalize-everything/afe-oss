(** L0 for [BZ2_blockSort] (upstream/blocksort.c:1031-1089): its formal object is
    [Bzip2VST.Clight.blocksort.f_BZ2_blockSort], in the Clight that clightgen makes of the unmodified
    upstream/blocksort.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.blocksort.

(** The program clightgen made of blocksort.c defines [BZ2_blockSort] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.blocksort.prog) ! Bzip2VST.Clight.blocksort._BZ2_blockSort =
    Some (Gfun (Internal Bzip2VST.Clight.blocksort.f_BZ2_blockSort)).
Proof. vm_compute. reflexivity. Qed.
