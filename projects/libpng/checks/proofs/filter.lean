import Png.Proofs.Filter

/-! What task `libpng/proofs/filter` proves: the decoder's filters are the spec's. -/

open Png.Proofs.Filter

example (a b c : Nat) : Png.Decoder.Filter.paeth a b c = Png.Spec.Filter.paeth a b c :=
  decoder_paeth_eq_spec a b c

example (bpp : Nat) (ft : UInt8) (prior row : List UInt8) :
    Png.Decoder.Filter.unfilterRow bpp ft prior row = Png.Spec.Filter.unfilterRow bpp ft prior row :=
  decoder_unfilter_row_eq_spec bpp ft prior row

example (bpp rowBytes rows : Nat) (data : List UInt8) :
    Png.Decoder.Filter.unfilter bpp rowBytes rows data =
      Png.Spec.Filter.unfilter bpp rowBytes rows data :=
  decoder_unfilter_eq_spec bpp rowBytes rows data
