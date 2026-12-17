(** L0 for [unRLE_obuf_to_output_FAST] (upstream/bzlib.c:535-682): its formal object is
    [Bzip2VST.Clight.bzlib.f_unRLE_obuf_to_output_FAST], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [unRLE_obuf_to_output_FAST] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._unRLE_obuf_to_output_FAST =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_unRLE_obuf_to_output_FAST)).
Proof. vm_compute. reflexivity. Qed.
