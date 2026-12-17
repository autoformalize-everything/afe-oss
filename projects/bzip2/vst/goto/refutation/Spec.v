(* forward_exit's specification, and the Floyd side: IF Floyd's semax_body held for it, Floyd's
   own tactics would put the whole program in semax_prog. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Goto.refutation.forward_exit.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition forward_exit_spec : ident * funspec :=
 DECLARE _forward_exit
  WITH x : Z
  PRE [ tint ]
    PROP (Int.min_signed <= x <= Int.max_signed)
    PARAMS (Vint (Int.repr x))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if Z.ltb x 0 then -1 else x)))
    SEP ().

Definition main_spec :=
 DECLARE _main
  WITH gv : globals
  PRE [] main_pre prog tt gv
  POST [ tint ] main_post prog gv.

Definition Gprog : funspecs := [forward_exit_spec; main_spec].

Lemma body_main : semax_body Vprog Gprog f_main main_spec.
Proof. start_function. forward. Qed.

#[export] Existing Instance NullExtension.Espec.

Lemma prog_correct (H : semax_body Vprog Gprog f_forward_exit forward_exit_spec) :
  semax_prog prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons H.
  semax_func_cons body_main.
Qed.
