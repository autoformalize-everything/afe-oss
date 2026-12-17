(** L0 for [BZ2_bz__AssertH__fail] (upstream/bzlib.c:41-85): its formal object is
    [Bzip2VST.Clight.bzlib.f_BZ2_bz__AssertH__fail], in the Clight that clightgen makes of the unmodified
    upstream/bzlib.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.bzlib.

(** The program clightgen made of bzlib.c defines [BZ2_bz__AssertH__fail] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.bzlib.prog) ! Bzip2VST.Clight.bzlib._BZ2_bz__AssertH__fail =
    Some (Gfun (Internal Bzip2VST.Clight.bzlib.f_BZ2_bz__AssertH__fail)).
Proof. vm_compute. reflexivity. Qed.
