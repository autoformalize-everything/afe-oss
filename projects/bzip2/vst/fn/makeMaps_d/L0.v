(** L0 for [makeMaps_d] (upstream/decompress.c:26-36): its formal object is
    [Bzip2VST.Clight.decompress.f_makeMaps_d], in the Clight that clightgen makes of the unmodified
    upstream/decompress.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.decompress.

(** The program clightgen made of decompress.c defines [makeMaps_d] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.decompress.prog) ! Bzip2VST.Clight.decompress._makeMaps_d =
    Some (Gfun (Internal Bzip2VST.Clight.decompress.f_makeMaps_d)).
Proof. vm_compute. reflexivity. Qed.
