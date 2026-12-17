(** L0 for [bsPutUInt32] (upstream/compress.c:82-89): its formal object is
    [Bzip2VST.Clight.compress.f_bsPutUInt32], in the Clight that clightgen makes of the unmodified
    upstream/compress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.compress.

(** The program clightgen made of compress.c defines [bsPutUInt32] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.compress.prog) ! Bzip2VST.Clight.compress._bsPutUInt32 =
    Some (Gfun (Internal Bzip2VST.Clight.compress.f_bsPutUInt32)).
Proof. vm_compute. reflexivity. Qed.
