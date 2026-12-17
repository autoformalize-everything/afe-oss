(** L1 for the generated Clight of [myfeof] (bzlib.c:906-912). *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.bzlib_env.
Require Import Bzip2VST.Fn.myfeof.Spec.

Definition Gprog : funspecs :=
  ltac:(with_library prog [fgetc_spec; ungetc_spec; myfeof_spec]).

Lemma body_myfeof : semax_body Vprog Gprog f_myfeof myfeof_spec.
Proof.
  start_function.
  forward_call (sh, inputs, f).
  Intros c.
  forward_if.
  - forward. Exists true. entailer!.
  - (* The comparison excluded EOF, so [c] is a byte. *)
    destruct H0 as [-> | Hbyte].
    { exfalso. apply H1. reflexivity. }
    forward_call (sh, inputs, f, c).
    forward. Exists false. entailer!.
Qed.
