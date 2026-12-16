(** A typing rule for [<<] on integers that wraps on unsigned ones, as C and Caesium do.

    [bsNEEDW] (upstream/compress.c:58-67), which bsW runs first (compress.c:75), computes
    [s->bsBuff <<= 8] (compress.c:64) on the [UInt32] [bsBuff] while it holds 8 or more pending
    bits, so whenever its top byte is not 0: in C an unsigned shift is reduced modulo 2^32, and so
    is it in Caesium (theories/caesium/lang.v:327 and 336 of RefinedC e52b77f: [n1 ≪ n2] if
    [0 ≤ n1] and [0 ≤ n2 < bits_per_int it], then [mod int_modulus it] for an unsigned [it]).
    RefinedC's own rule for [<<] (theories/typing/int.v:141-170, through int_arithop_sidecond of
    theories/caesium/lifting.v:555-568) asks [n1 ≪ n2 ≤ max_int it] for unsigned types too, which
    the top byte of [bsBuff] breaks.

    [bsw_type_shl_int_int_wrap] is that rule with the result [bsw_shl_result it (n1 ≪ n2)]: the
    same as RefinedC's for a signed [it] (and the same side conditions), and
    [(n1 ≪ n2) mod int_modulus it] with no bound for an unsigned one. It is proved from Caesium's
    semantics, as RefinedC's wrapping_add example proves its rule
    (examples/proofs/wrapping_add/wrapping_rules.v), and declared with priority 0 after
    RefinedC's instance, so that it is the one tried.

    It is the rule [type_shl_int_int_wrap] of fn/add_pair_to_block/proofs/add_pair_to_block/
    apb_shl.v, renamed so that a proof that imports both theories has no clash: a function task
    may not import the theory of a function that is not its callee (trial/CONTRACT.md section 3).
    It belongs in the track's shared library (a follow-up of the results record).

    This file imports [type_options] (as the wrapping_add example does), which must not be
    loaded where the automation runs, so the rule has a file of its own. *)
From refinedc.typing Require Import typing.
From refinedc.typing Require Import type_options.

Section shl.
  Context `{!typeG Σ}.

  (** The value of [n1 << n2] in Caesium, for [n = n1 ≪ n2]. *)
  Definition bsw_shl_result (it : int_type) (n : Z) : Z :=
    if it_signed it then n else n `mod` int_modulus it.

  Lemma bsw_type_shl_int_int_wrap n1 n2 it v1 v2 T :
    (⌜n1 ∈ it⌝ -∗ ⌜n2 ∈ it⌝ -∗
       ⌜0 ≤ n2 < bits_per_int it⌝ ∗ ⌜0 ≤ n1⌝ ∗ ⌜it_signed it = true → n1 ≪ n2 ≤ max_int it⌝ ∗
       T (i2v (bsw_shl_result it (n1 ≪ n2)) it) (bsw_shl_result it (n1 ≪ n2) @ int it))
    ⊢ typed_bin_op v1 (v1 ◁ᵥ n1 @ int it) v2 (v2 ◁ᵥ n2 @ int it) ShlOp (IntOp it) (IntOp it) T.
  Proof.
    iIntros "HT". rw /typed_bin_op. iIntros "Hv1 Hv2".
    unfold int; simpl_type. iDestruct "Hv1" as %Hv1. iDestruct "Hv2" as %Hv2.
    iIntros (Φ) "HΦ".
    have Hr1 := val_to_Z_in_range _ _ _ Hv1. have Hr2 := val_to_Z_in_range _ _ _ Hv2.
    iDestruct ("HT" with "[//] [//]") as (Hn2 Hn1 Hsg) "HT".
    have Hin : bsw_shl_result it (n1 ≪ n2) ∈ it.
    { unfold bsw_shl_result. destruct (it_signed it) eqn:Hs.
      - have ? : 0 ≤ n1 ≪ n2 by apply Z.shiftl_nonneg.
        have ? := Hsg eq_refl. split; [|done].
        have := min_int_le_0 it. lia.
      - by apply int_modulus_mod_in_range. }
    have [v Hv] := val_of_Z_is_Some None _ _ Hin.
    iApply (wp_binop_det_pure v).
    { move => ??. split.
      - inversion 1; simplify_eq/=.
        match goal with
        | H : (if bool_decide _ then _ else _) = Some _ |- _ => rw bool_decide_true in H; [|lia]
        end.
        simplify_eq. rw /bsw_shl_result in Hv. by simplify_eq.
      - move => ->. apply: ArithOpII; [|done|done|done].
        rw bool_decide_true //. }
    iIntros "!>". rw /i2v Hv /=. iApply ("HΦ" with "[] HT").
    simpl_type. iPureIntro. by apply: val_to_of_Z.
  Qed.
  Definition bsw_type_shl_int_int_wrap_inst n1 n2 := [instance bsw_type_shl_int_int_wrap n1 n2].
  Global Existing Instance bsw_type_shl_int_int_wrap_inst | 0.
End shl.
