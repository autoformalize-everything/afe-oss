(* forward_exit's precondition at x = -1 holds of the empty heap. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Goto.refutation.forward_exit Bzip2VST.Goto.refutation.Spec.
Lemma pre_holds : forall gv : genviron,
  emp |-- PROPx ((Int.min_signed <= -1 <= Int.max_signed)%Z :: nil)
     (PARAMSx (Vint (Int.repr (-1)) :: nil) (GLOBALSx nil (SEPx nil)))
     (gv, Vint (Int.repr (-1)) :: nil).
Proof.
  intros. unfold PROPx, PARAMSx, GLOBALSx, LOCALx, SEPx, argsassert2assert. simpl.
  apply andp_right; [apply prop_right; rep_lia|].
  apply andp_right; [apply prop_right; reflexivity|].
  apply andp_right; [apply prop_right; simpl; auto|].
  auto.
Qed.
