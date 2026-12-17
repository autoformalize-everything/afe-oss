(** L0 for [mainQSort3] (upstream/blocksort.c:620-717): its formal object is
    [Bzip2VST.Clight.blocksort.f_mainQSort3], in the Clight that clightgen makes of the unmodified
    upstream/blocksort.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.blocksort.

(** The program clightgen made of blocksort.c defines [mainQSort3] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.blocksort.prog) ! Bzip2VST.Clight.blocksort._mainQSort3 =
    Some (Gfun (Internal Bzip2VST.Clight.blocksort.f_mainQSort3)).
Proof. vm_compute. reflexivity. Qed.
