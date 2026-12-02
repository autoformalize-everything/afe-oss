import Bzip2.Proofs.Quirks

/-!
What task `bzip2/proofs/quirks` provides: the leniencies of `Bzip2.Spec.Quirks` only widen what
`Bzip2.Spec.Format.decode` accepts. Turning one on never rejects a stream that was accepted, and
never changes what it decodes to. In particular, whatever the strict decoder accepts, `bzip2 -d`
(`Quirks.upstream`) decodes the same way.
-/

open Bzip2.Spec

/-- `decode_mono`: more leniency, the same result on every accepted stream. -/
example : ∀ (q q' : Quirks) (input output : List UInt8), q ≤ q' →
    Format.decode input q = .ok output → Format.decode input q' = .ok output :=
  @Bzip2.Proofs.Quirks.decode_mono

/-- `decode_upstream_of_strict`: the strict decoder is a refinement of `bzip2 -d`. -/
example : ∀ (input output : List UInt8),
    Format.decode input .strict = .ok output → Format.Decodes input output :=
  @Bzip2.Proofs.Quirks.decode_upstream_of_strict
