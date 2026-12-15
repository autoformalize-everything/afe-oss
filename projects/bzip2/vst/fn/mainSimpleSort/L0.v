(** L0 for [mainSimpleSort] (upstream/blocksort.c:484-555): its formal object is
    [Bzip2VST.Clight.blocksort.f_mainSimpleSort], in the Clight that clightgen makes of the unmodified
    upstream/blocksort.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.blocksort.

(** The program clightgen made of blocksort.c defines [mainSimpleSort] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.blocksort.prog) ! Bzip2VST.Clight.blocksort._mainSimpleSort =
    Some (Gfun (Internal Bzip2VST.Clight.blocksort.f_mainSimpleSort)).
Proof. vm_compute. reflexivity. Qed.
