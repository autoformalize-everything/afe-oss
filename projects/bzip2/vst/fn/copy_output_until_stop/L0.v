(** L0 for [copy_output_until_stop] (upstream/bzlib.c:333-356): its formal object is
    [Bzip2VST.Clight.bzlib.f_copy_output_until_stop], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [copy_output_until_stop] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._copy_output_until_stop =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_copy_output_until_stop)).
Proof. vm_compute. reflexivity. Qed.
