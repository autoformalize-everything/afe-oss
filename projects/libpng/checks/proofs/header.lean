import Png.Proofs.Header

/-! What task `libpng/proofs/header` proves: header, PLTE, tRNS and bKGD handling are the spec's. -/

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

#check (dispositionToSpec :
  {α : Type} → Png.Decoder.Palette.Disposition α → Png.Spec.Palette.Disposition α)

example (q : Png.Spec.Quirks) (h : Png.Decoder.Header.Header) (d : List UInt8) :
    dispositionToSpec (Png.Decoder.Palette.plte q h d) = Png.Spec.Palette.plte q (toSpec h) d :=
  decoder_plte_eq_spec q h d

example (q : Png.Spec.Quirks) (h : Png.Decoder.Header.Header) (p : List Png.Spec.Palette.Rgb)
    (d : List UInt8) :
    dispositionToSpec (Png.Decoder.Palette.trns q h p d) = Png.Spec.Palette.trns q (toSpec h) p d :=
  decoder_trns_eq_spec q h p d

example (q : Png.Spec.Quirks) (h : Png.Decoder.Header.Header) (d : List UInt8) :
    Png.Decoder.Palette.bkgd q h d = Png.Spec.Palette.bkgd q (toSpec h) d :=
  decoder_bkgd_eq_spec q h d
