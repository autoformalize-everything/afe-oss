From refinedc.typing Require Import typing.
From refinedc.typing Require Import type_options.

Section shl.
  Context `{!typeG Σ}.

  Definition shl_result (it : int_type) (n : Z) : Z :=
    if it_signed it then n else n `mod` int_modulus it.

  Lemma type_shl_int_int_wrap n1 n2 it v1 v2 T :
    (⌜n1 ∈ it⌝ -∗ ⌜n2 ∈ it⌝ -∗
       ⌜0 ≤ n2 < bits_per_int it⌝ ∗ ⌜0 ≤ n1⌝ ∗ ⌜it_signed it = true → n1 ≪ n2 ≤ max_int it⌝ ∗
       T (i2v (shl_result it (n1 ≪ n2)) it) (shl_result it (n1 ≪ n2) @ int it))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ n1 @ int it) v2 (v2 ◁ᵥ n2 @ int it) ShlOp (IntOp it) (IntOp it) T.
  Proof.
    iIntros "HT". rw /typed_bin_op. iIntros "Hv1 Hv2".
    unfold int; simpl_type. iDestruct "Hv1" as %Hv1. iDestruct "Hv2" as %Hv2.
    iIntros (Φ) "HΦ".
    have Hr1 := val_to_Z_in_range _ _ _ Hv1. have Hr2 := val_to_Z_in_range _ _ _ Hv2.
    iDestruct ("HT" with "[//] [//]") as (Hn2 Hn1 Hsg) "HT".
    have Hin : shl_result it (n1 ≪ n2) ∈ it.
    { unfold shl_result. destruct (it_signed it) eqn:Hs.
      - have ? : 0 ≤ n1 ≪ n2 by apply Z.shiftl_nonneg.
        have ? := Hsg eq_refl. split; [|done].
        have := min_int_le_0 it. lia.
      - by apply int_modulus_mod_in_range. }
    have [v Hv] := val_of_Z_is_Some None _ _ Hin.
    iApply (wp_binop_det_pure v).
    { move => ??. split.
      - inversion 1; simplify_eq/=.
        rw bool_decide_true in H1; [|lia]. simplify_eq.
        rw /shl_result in Hv. by simplify_eq.
      - move => ->. apply: ArithOpII; [|done|done|done].
        rw bool_decide_true //. }
    iIntros "!>". rw /i2v Hv /=. iApply ("HΦ" with "[] HT").
    simpl_type. iPureIntro. by apply: val_to_of_Z.
  Qed.
  Definition type_shl_int_int_wrap_inst n1 n2 := [instance type_shl_int_int_wrap n1 n2].
  Global Existing Instance type_shl_int_int_wrap_inst | 0.
End shl.
