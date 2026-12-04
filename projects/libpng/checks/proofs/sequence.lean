import Png.Proofs.Sequence

/-! What task `libpng/proofs/sequence` proves: chunk ordering and multiplicity are the spec's. -/

open Png.Spec (Quirks)
open Png.Proofs.Sequence

example (q : Quirks) (cs : List Png.Decoder.Chunk.Chunk) :
    (Png.Decoder.Sequence.effective q cs).map (List.map Png.Proofs.Chunk.toSpec) =
      Png.Spec.Sequence.effective q (cs.map Png.Proofs.Chunk.toSpec) :=
  decoder_effective_eq_spec q cs
