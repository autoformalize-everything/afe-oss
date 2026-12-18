import Png.Proofs.Witnesses

/-!
What task `libpng/proofs/witnesses` proves: for each of the 21 quirks the witness of
`checks/spec/quirks.lean` decodes to libpng's outcome with the quirk and to the standard's without it,
by the spec and by the decoder, and the two outcomes differ. The `#guard`s pin `all`: the fields in the
order of `Png.Spec.Quirks`, each witness's length and CRC-32 (its bytes are those of
`checks/spec/quirks.lean`), its two `Quirks`, and its two encoded outcomes (those of
`checks/spec/decode.lean`).
-/

open Png.Spec (Quirks)
open Png.Proofs.Witnesses

#check (Witness.mk : String → List UInt8 → Quirks → Quirks → List UInt8 → List UInt8 → Witness)
#check (all : List Witness)

example : all.length = 21 := all_length
example : (all.map (·.field)).Nodup := fields_nodup

/-- CRC-32 as PNG's chunks use it (ISO 3309), bit by bit; here only to pin the witnesses' bytes. -/
def crc32 (l : List UInt8) : UInt32 :=
  let bit (c : UInt32) (_ : Nat) : UInt32 := if c &&& 1 = 1 then (c >>> 1) ^^^ 0xEDB88320 else c >>> 1
  ~~~(l.foldl (fun c b => (List.range 8).foldl bit (c ^^^ b.toUInt32)) 0xFFFFFFFF)

#guard crc32 "IEND".toUTF8.toList == 0xAE426082

#guard all.map (·.field) ==
  ["rejectReservedBit", "skipTypeCheckAfterIdat", "allowUnknownBeforeIhdr", "ignoreTrailingData",
   "ignoreIendData", "ignoreIendCrc", "ignoreAncillaryCrc", "allowMisplacedAncillary",
   "allowDuplicateAncillary", "ignoreLateIdat", "truncatePalette", "ignorePlteInGrey",
   "ignoreInvalidPlteInRgb", "useBadCrcPlteInRgb", "ignoreInvalidTrns", "keepUnmaskedTrns",
   "ignoreUnmaskedBkgd", "allowExtraImageData", "allowTrailingIdatData",
   "ignoreZlibErrorAfterImage", "allowIndexBeyondPalette"]
#guard all.map (fun w => (w.bytes.length, crc32 w.bytes)) ==
  [(87, 0x2ECCE6AB), (86, 0x2A3801C5), (87, 0x7023934C), (78, 0xEDA888A1), (75, 0xCE7FC601),
   (74, 0xDC36032E), (89, 0x6B93F7CD), (90, 0x6C92C835), (106, 0xA692F3C7), (105, 0x4888732E),
   (91, 0xA219326C), (89, 0x6079514D), (91, 0x678B7524), (90, 0x54317586), (87, 0xFFC52D05),
   (88, 0xFE78FC3E), (108, 0xEE4FFE54), (76, 0x9AFAA652), (88, 0xDBF827B1), (86, 0xFF4C8F62),
   (89, 0x0CB5F879)]
#guard all.all (·.on == Quirks.libpng)
#guard all.map (·.off) ==
  [{ Quirks.libpng with rejectReservedBit := false },
   { Quirks.libpng with skipTypeCheckAfterIdat := false },
   { Quirks.libpng with allowUnknownBeforeIhdr := false },
   { Quirks.libpng with ignoreTrailingData := false },
   { Quirks.libpng with ignoreIendData := false },
   { Quirks.libpng with ignoreIendCrc := false },
   { Quirks.libpng with ignoreAncillaryCrc := false },
   { Quirks.libpng with allowMisplacedAncillary := false },
   { Quirks.libpng with allowDuplicateAncillary := false },
   { Quirks.libpng with ignoreLateIdat := false },
   { Quirks.libpng with truncatePalette := false },
   { Quirks.libpng with ignorePlteInGrey := false },
   { Quirks.libpng with ignoreInvalidPlteInRgb := false },
   { Quirks.libpng with useBadCrcPlteInRgb := false },
   { Quirks.libpng with ignoreInvalidTrns := false },
   { Quirks.libpng with keepUnmaskedTrns := false },
   { Quirks.libpng with ignoreUnmaskedBkgd := false },
   { Quirks.libpng with allowExtraImageData := false },
   { Quirks.libpng with allowTrailingIdatData := false },
   { Quirks.libpng with ignoreZlibErrorAfterImage := false },
   { Quirks.libpng with allowIndexBeyondPalette := false }]
/- The libpng column and the standard column of `checks/spec/decode.lean`. -/
#guard all.map (·.onEnc) ==
  [[0],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0, 0, 2, 255, 0, 0, 0, 255, 0, 0, 0, 0, 0, 1],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0, 0, 0, 0, 0, 10, 0, 20, 0, 30, 0, 40, 0, 50, 0, 60],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0, 0, 1, 1, 2, 3, 0, 0, 10, 0, 20, 0, 30, 0, 40, 0, 50, 0,
     60],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 5, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0, 0, 1, 1, 2, 3, 0, 0, 10, 0, 20, 0, 30, 0, 40, 0, 50, 0,
     60],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 8, 3, 0, 0, 0, 0, 2, 9, 9, 9, 8, 8, 8, 0, 0, 0, 0, 5]]
#guard all.map (·.offEnc) ==
  [[1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 32, 0, 48, 0, 64],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [0],
   [1, 0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 5, 0, 16, 0, 32, 0, 48, 0, 64],
   [1, 0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0, 0, 0, 0, 0, 10, 0, 20, 0, 30, 0, 40, 0, 50, 0, 60],
   [0],
   [0],
   [0],
   [0]]

example : ∀ w ∈ all,
    Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng Png.Spec.Zlib.stored w.on w.bytes) = w.onEnc ∧
    Png.Spec.Outcome.encode (Png.Spec.Decode.decode .libpng Png.Spec.Zlib.stored w.off w.bytes) = w.offEnc :=
  spec_outcomes

example : ∀ w ∈ all,
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decode Png.Decoder.Zlib.stored w.on w.bytes) = w.onEnc ∧
    Png.Decoder.Outcome.encode (Png.Decoder.Decode.decode Png.Decoder.Zlib.stored w.off w.bytes) = w.offEnc :=
  decoder_outcomes

example : ∀ w ∈ all, w.onEnc ≠ w.offEnc := on_ne_off
