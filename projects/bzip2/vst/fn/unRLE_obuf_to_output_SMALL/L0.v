(** L0 for [unRLE_obuf_to_output_SMALL] (upstream/bzlib.c:705-804): its formal object is
    [Bzip2VST.Clight.bzlib.f_unRLE_obuf_to_output_SMALL], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [unRLE_obuf_to_output_SMALL] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._unRLE_obuf_to_output_SMALL =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_unRLE_obuf_to_output_SMALL)).
Proof. vm_compute. reflexivity. Qed.
