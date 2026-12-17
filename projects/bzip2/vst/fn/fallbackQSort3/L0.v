(** L0 for [fallbackQSort3] (upstream/blocksort.c:92-180): its formal object is
    [Bzip2VST.Clight.blocksort.f_fallbackQSort3], in the Clight that clightgen makes of the unmodified
    upstream/blocksort.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.blocksort.

(** The program clightgen made of blocksort.c defines [fallbackQSort3] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.blocksort.prog) ! Bzip2VST.Clight.blocksort._fallbackQSort3 =
    Some (Gfun (Internal Bzip2VST.Clight.blocksort.f_fallbackQSort3)).
Proof. vm_compute. reflexivity. Qed.
