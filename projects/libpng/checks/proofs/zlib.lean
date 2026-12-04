import Png.Proofs.Zlib

/-! What task `libpng/proofs/zlib` proves: the decoder's zlib module is the spec's. -/

open Png.Spec (Quirks)
open Png.Proofs.Zlib

#check (toSpec : Png.Decoder.Zlib.Inflate → Png.Spec.Zlib.Inflate)

example (l : List UInt8) : Png.Decoder.Zlib.adler32 l = Png.Spec.Zlib.adler32 l :=
  decoder_adler32_eq_spec l

/- The two references give the same results on every sequence of calls on a new stream (their states
are their own types). -/
example (calls : List (List UInt8 × Nat)) :
    (toSpec Png.Decoder.Zlib.stored).feed calls = Png.Spec.Zlib.stored.feed calls :=
  decoder_stored_eq_spec calls

example (q : Quirks) (i : Png.Decoder.Zlib.Inflate) (rows : List Nat) (full : Nat)
    (idat : List (List UInt8)) :
    Png.Decoder.Zlib.decompress q i rows full idat =
      Png.Spec.Zlib.decompress q (toSpec i) rows full idat :=
  decoder_decompress_eq_spec q i rows full idat
