import Png.Proofs.Chunk

/-! What task `libpng/proofs/chunk` proves: the decoder's chunk parsing is the spec's, for every `Quirks`. -/

open Png.Spec (Quirks)
open Png.Proofs.Chunk

#check (toSpec : Png.Decoder.Chunk.Chunk → Png.Spec.Chunk.Chunk)

example : Png.Decoder.Chunk.signature = Png.Spec.Chunk.signature := decoder_signature_eq_spec

example (q : Quirks) (b : List UInt8) :
    (Png.Decoder.Chunk.parse q b).map (List.map toSpec) = Png.Spec.Chunk.parse q b :=
  decoder_parse_eq_spec q b
