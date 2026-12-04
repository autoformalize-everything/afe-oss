import Png.Proofs.Witnesses

/-!
What task `libpng/proofs/witnesses` proves: for each of the 19 quirks the witness of
`checks/spec/quirks.lean` decodes to libpng's outcome with the quirk and to the standard's without it,
by the spec and by the decoder, and the two outcomes differ.
-/

open Png.Spec (Quirks)
open Png.Proofs.Witnesses

#check @Witness
#check (all : List Witness)

example : all.length = 19 := all_length
example : (all.map (·.field)).Nodup := fields_nodup

example : ∀ w ∈ all,
    Png.Spec.Outcome.encode (Png.Spec.Decode.decode Png.Spec.Zlib.stored w.on w.bytes) = w.onEnc ∧
    Png.Spec.Outcome.encode (Png.Spec.Decode.decode Png.Spec.Zlib.stored w.off w.bytes) = w.offEnc :=
  spec_outcomes

example : ∀ w ∈ all,
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decode Png.Decoder.Zlib.stored w.on w.bytes) = w.onEnc ∧
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decode Png.Decoder.Zlib.stored w.off w.bytes) = w.offEnc :=
  decoder_outcomes

example : ∀ w ∈ all, w.onEnc ≠ w.offEnc := on_ne_off
