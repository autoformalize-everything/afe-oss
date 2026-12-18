import Png.Proofs.Sequence

/-! What task `libpng/proofs/sequence` proves: chunk ordering and multiplicity are the spec's, with
the checks of one chunk in libpng's order (`Png.Spec.Sequence.CheckOrder.libpng`). -/

open Png.Spec (Quirks)
open Png.Proofs.Sequence

example (q : Quirks) (cs : List Png.Decoder.Chunk.Chunk) :
    (Png.Decoder.Sequence.effective q cs).map (List.map Png.Proofs.Chunk.toSpec) =
      Png.Spec.Sequence.effective .libpng q (cs.map Png.Proofs.Chunk.toSpec) :=
  decoder_effective_eq_spec q cs
