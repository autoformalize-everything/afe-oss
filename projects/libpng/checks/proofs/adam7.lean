import Png.Proofs.Adam7

/-! What task `libpng/proofs/adam7` proves: pass geometry, de-interlacing and unpacking are the spec's. -/

open Png.Proofs.Adam7
open Png.Proofs.Header (toSpec)

example (p : Nat) : Png.Decoder.Adam7.passParams p = Png.Spec.Adam7.passParams p :=
  decoder_pass_params_eq_spec p

example (w p : Nat) : Png.Decoder.Adam7.passWidth w p = Png.Spec.Adam7.passWidth w p :=
  decoder_pass_width_eq_spec w p

example (h p : Nat) : Png.Decoder.Adam7.passHeight h p = Png.Spec.Adam7.passHeight h p :=
  decoder_pass_height_eq_spec h p

example (p i j : Nat) : Png.Decoder.Adam7.position p i j = Png.Spec.Adam7.position p i j :=
  decoder_position_eq_spec p i j

#check @decoder_deinterlace_eq_spec

example (h : Png.Decoder.Header.Header) :
    Png.Decoder.Scanline.passSizes h = Png.Spec.Scanline.passSizes (toSpec h) :=
  decoder_pass_sizes_eq_spec h

example (h : Png.Decoder.Header.Header) :
    Png.Decoder.Scanline.dataSize h = Png.Spec.Scanline.dataSize (toSpec h) :=
  decoder_data_size_eq_spec h

example (depth n : Nat) (row : List UInt8) :
    Png.Decoder.Scanline.unpackRow depth n row = Png.Spec.Scanline.unpackRow depth n row :=
  decoder_unpack_row_eq_spec depth n row
