import Png.Proofs.Decode

/-! What task `libpng/proofs/decode` proves: the decoder meets the spec, for every `Quirks`, with the
checks of one chunk in libpng's order (`Png.Spec.Sequence.CheckOrder.libpng`). -/

open Png.Spec (Quirks)
open Png.Proofs.Decode

example (i : Png.Decoder.Zlib.Inflate) (q : Quirks) (x : List UInt8) :
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decodeWith ⟨2147483647, 2147483647⟩ i q x) =
      Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng (Png.Proofs.Zlib.toSpec i) q x) :=
  decoder_encode_decode_with_eq_spec i q x

#check @decode_eq_decode_with_of_small
