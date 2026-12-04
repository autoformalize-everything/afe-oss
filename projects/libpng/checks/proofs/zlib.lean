import Png.Proofs.Zlib

/-! What task `libpng/proofs/zlib` proves: the decoder's zlib wrapper is the spec's. -/

open Png.Spec (Quirks)
open Png.Proofs.Zlib

#check (toSpec : Png.Decoder.Zlib.Inflate → Png.Spec.Zlib.Inflate)

example (l : List UInt8) : Png.Decoder.Zlib.adler32 l = Png.Spec.Zlib.adler32 l :=
  decoder_adler32_eq_spec l

example : toSpec Png.Decoder.Zlib.stored = Png.Spec.Zlib.stored := decoder_stored_eq_spec

example (q : Quirks) (i : Png.Decoder.Zlib.Inflate) (n : Nat) (z : List UInt8) :
    Png.Decoder.Zlib.decompress q i n z = Png.Spec.Zlib.decompress q (toSpec i) n z :=
  decoder_decompress_eq_spec q i n z
