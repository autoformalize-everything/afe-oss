(** L0 for [add_pair_to_block] (upstream/bzlib.c:215-247): its formal object is
    [Bzip2VST.Clight.bzlib.f_add_pair_to_block], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [add_pair_to_block] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._add_pair_to_block =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_add_pair_to_block)).
Proof. vm_compute. reflexivity. Qed.
