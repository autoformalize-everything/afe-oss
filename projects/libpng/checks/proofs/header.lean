import Png.Proofs.Header

/-! What task `libpng/proofs/header` proves: header, PLTE and tRNS handling are the spec's. -/

open Png.Proofs.Header

#check (toSpec : Png.Decoder.Header.Header → Png.Spec.Header.Header)

example (d : List UInt8) :
    (Png.Decoder.Header.parse d).map toSpec = Png.Spec.Header.parse d := decoder_parse_eq_spec d

example (h : Png.Decoder.Header.Header) : h.channels = (toSpec h).channels :=
  decoder_channels_eq_spec h

example (h : Png.Decoder.Header.Header) : h.bitsPerPixel = (toSpec h).bitsPerPixel :=
  decoder_bits_per_pixel_eq_spec h

example (h : Png.Decoder.Header.Header) (n : Nat) : h.rowBytes n = (toSpec h).rowBytes n :=
  decoder_row_bytes_eq_spec h n

#check @decoder_plte_eq_spec
#check @decoder_trns_eq_spec
