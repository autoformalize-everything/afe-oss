(** L0 for [prepare_new_block] (upstream/bzlib.c:116-126): its formal object is
    [Bzip2VST.Clight.bzlib.f_prepare_new_block], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [prepare_new_block] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._prepare_new_block =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_prepare_new_block)).
Proof. vm_compute. reflexivity. Qed.
