(** The stream total uses wrapping UInt32 addition (bzlib.c:552-553, 664-667).
    The standard arithmetic typing rule requires the mathematical sum to fit.
    This rule follows the unsigned addition in Caesium's bin_op_eval. *)
From refinedc.typing Require Import typing type_options.

Section counters.
  Context `{!typeG Σ}.

  Lemma type_add_u32_wrap n1 n2 v1 v2 T :
    T (i2v ((n1 + n2) `mod` int_modulus u32) u32)
      (((n1 + n2) `mod` int_modulus u32) @ int u32)
    ⊢ typed_bin_op v1 (v1 ◁ᵥ n1 @ int u32) v2 (v2 ◁ᵥ n2 @ int u32)
        AddOp (IntOp u32) (IntOp u32) T.
  Proof.
    iIntros "HT". rewrite /typed_bin_op. iIntros "Hv1 Hv2".
    unfold int; simpl_type. iDestruct "Hv1" as %Hv1. iDestruct "Hv2" as %Hv2.
    iIntros (Φ) "HΦ".
    have Hin : ((n1 + n2) `mod` int_modulus u32) ∈ u32
      by apply int_modulus_mod_in_range.
    have [v Hv] := val_of_Z_is_Some None _ _ Hin.
    iApply (wp_binop_det_pure v).
    { move => ??. split.
      - inversion 1; simplify_eq/=. by simplify_eq.
      - move => ->. eapply ArithOpII; [reflexivity|exact Hv1|exact Hv2|exact Hv].
    }
    iIntros "!>". rewrite /i2v Hv /=. iApply ("HΦ" with "[] HT").
    simpl_type. iPureIntro. by apply: val_to_of_Z.
  Qed.
End counters.
