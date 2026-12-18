import Png.Spec.Palette

/-! Unit tests of `Png.Spec.Palette`: `plte`, `trns` and `bkgd`, each quirk in both directions. -/

open Png.Spec Png.Spec.Palette

/-- A header of colour type `c` and bit depth `d` (the other fields are not read). -/
private def hdr (c d : Nat) : Header :=
  { width := 2, height := 1, bitDepth := d, colorType := c, compressionMethod := 0,
    filterMethod := 0, interlaceMethod := 0 }

/-- `n` palette entries `(i, i, i)`. -/
private def pal (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i => [i.toUInt8, i.toUInt8, i.toUInt8]

/-- A quirk set that is `strict` except for the one field `f` set to `true`. -/
private def only (f : Quirks → Quirks) : Quirks := f Quirks.strict

-- plte, truncation (`truncatePalette`): a 1-bit image holds two entries.
#guard plte .strict (hdr 3 1) (pal 2) == .keep [(0, 0, 0), (1, 1, 1)]
#guard plte .strict (hdr 3 1) (pal 3) == .reject
#guard plte (only ({ · with truncatePalette := true })) (hdr 3 1) (pal 3)
  == .keep [(0, 0, 0), (1, 1, 1)]
#guard plte .strict (hdr 3 8) (pal 256) == .keep ((List.range 256).map fun i =>
  (i.toUInt8, i.toUInt8, i.toUInt8))
#guard plte .libpng (hdr 3 4) (pal 17) == .keep ((List.range 16).map fun i =>
  (i.toUInt8, i.toUInt8, i.toUInt8))
-- more than 256 entries, or a length that is not a multiple of 3, is fatal in an indexed image
#guard plte .libpng (hdr 3 8) (pal 257) == .reject
#guard plte .libpng (hdr 3 8) (pal 1 ++ [9]) == .reject
#guard plte .libpng (hdr 3 8) (pal 1 ++ [9, 9]) == .reject
-- the empty PLTE
#guard plte .strict (hdr 3 8) [] == .reject
#guard plte .libpng (hdr 3 8) [] == .reject
#guard plte .strict (hdr 2 8) [] == .reject
#guard plte .libpng (hdr 2 8) [] == .reject
#guard plte .libpng (hdr 6 16) [] == .reject

-- plte in greyscale (`ignorePlteInGrey`), of any length, the empty one too
#guard plte .strict (hdr 0 8) (pal 2) == .reject
#guard plte (only ({ · with ignorePlteInGrey := true })) (hdr 0 8) (pal 2) == .drop
#guard plte .strict (hdr 4 16) (pal 1) == .reject
#guard plte .libpng (hdr 4 16) (pal 1) == .drop
#guard plte .strict (hdr 0 1) [] == .reject
#guard plte .libpng (hdr 0 1) [] == .drop
#guard plte .libpng (hdr 0 8) [1, 2] == .drop

-- an invalid PLTE in truecolour (`ignoreInvalidPlteInRgb`)
#guard plte .strict (hdr 2 8) [1, 2, 3, 4] == .reject
#guard plte (only ({ · with ignoreInvalidPlteInRgb := true })) (hdr 2 8) [1, 2, 3, 4] == .drop
#guard plte .strict (hdr 6 8) (pal 257) == .reject
#guard plte .libpng (hdr 6 8) (pal 257) == .drop
#guard plte .strict (hdr 6 16) (pal 256) == .keep ((List.range 256).map fun i =>
  (i.toUInt8, i.toUInt8, i.toUInt8))
#guard plte .libpng (hdr 2 16) (pal 3) == .keep [(0, 0, 0), (1, 1, 1), (2, 2, 2)]
-- a quirk that is not this one does not apply
#guard plte (only ({ · with ignorePlteInGrey := true })) (hdr 2 8) [1, 2, 3, 4] == .reject
#guard plte (only ({ · with ignoreInvalidPlteInRgb := true })) (hdr 0 8) [1, 2, 3] == .reject
#guard plte (only ({ · with ignoreInvalidPlteInRgb := true })) (hdr 3 8) [1, 2, 3, 4] == .reject
#guard plte (only ({ · with ignoreInvalidPlteInRgb := true })) (hdr 2 8) [] == .reject

-- trns, a wrong length (`ignoreInvalidTrns`)
#guard trns .strict (hdr 0 8) [] [0, 5, 0] == .reject
#guard trns (only ({ · with ignoreInvalidTrns := true })) (hdr 0 8) [] [0, 5, 0] == .drop
#guard trns .strict (hdr 0 8) [] [5] == .reject
#guard trns .libpng (hdr 0 8) [] [] == .drop
#guard trns .strict (hdr 2 8) [] [0, 1, 0, 2, 0] == .reject
#guard trns .libpng (hdr 2 8) [] [0, 1, 0, 2, 0] == .drop
#guard trns .strict (hdr 3 8) (entries (pal 2)) [1, 2, 3] == .reject
#guard trns .libpng (hdr 3 8) (entries (pal 2)) [1, 2, 3] == .drop
#guard trns .strict (hdr 3 8) (entries (pal 2)) [] == .reject
#guard trns .libpng (hdr 3 8) (entries (pal 2)) [] == .drop
#guard trns .strict (hdr 3 8) (entries (pal 2)) [7, 8] == .keep [7, 8]
#guard trns .libpng (hdr 3 8) (entries (pal 2)) [7] == .keep [7]
#guard trns .strict (hdr 4 8) [] [0, 5] == .reject
#guard trns .libpng (hdr 4 8) [] [0, 5] == .drop
#guard trns .strict (hdr 6 16) [] [0, 1, 0, 2, 0, 3] == .reject
#guard trns .libpng (hdr 6 16) [] [0, 1, 0, 2, 0, 3] == .drop
-- no PLTE: no alpha byte fits
#guard trns .strict (hdr 3 8) [] [7] == .reject
#guard trns .libpng (hdr 3 8) [] [7] == .drop

-- trns, masked and unmasked samples (`keepUnmaskedTrns`)
#guard trns .strict (hdr 0 8) [] [1, 5] == .keep [0, 5]
#guard trns (only ({ · with keepUnmaskedTrns := true })) (hdr 0 8) [] [1, 5] == .keep [1, 5]
#guard trns .strict (hdr 0 1) [] [0, 7] == .keep [0, 1]
#guard trns .libpng (hdr 0 1) [] [0, 7] == .keep [0, 7]
#guard trns .strict (hdr 0 4) [] [0xab, 0xcd] == .keep [0, 0xd]
#guard trns .strict (hdr 0 16) [] [1, 5] == .keep [1, 5]
#guard trns .strict (hdr 2 8) [] [1, 1, 2, 2, 3, 3] == .keep [0, 1, 0, 2, 0, 3]
#guard trns .libpng (hdr 2 8) [] [1, 1, 2, 2, 3, 3] == .keep [1, 1, 2, 2, 3, 3]
#guard trns .strict (hdr 2 16) [] [1, 1, 2, 2, 3, 3] == .keep [1, 1, 2, 2, 3, 3]
-- a masking quirk does not touch an in-range value
#guard trns .strict (hdr 0 8) [] [0, 200] == .keep [0, 200]
#guard trns .libpng (hdr 0 8) [] [0, 200] == .keep [0, 200]
-- alpha bytes of an indexed image are kept as they are
#guard trns .strict (hdr 3 2) (entries (pal 4)) [255, 0, 128, 3] == .keep [255, 0, 128, 3]

-- bkgd, the length (every mode)
#guard !bkgd .strict (hdr 3 8) []
#guard bkgd .strict (hdr 3 8) [200]
#guard !bkgd .strict (hdr 3 8) [0, 0]
#guard !bkgd .libpng (hdr 3 8) [0, 0]
#guard !bkgd .strict (hdr 0 8) [0]
#guard bkgd .strict (hdr 0 8) [0, 0]
#guard !bkgd .strict (hdr 4 8) [0, 0, 0]
#guard !bkgd .libpng (hdr 4 8) [0]
#guard !bkgd .strict (hdr 2 8) [0, 0, 0, 0, 0]
#guard bkgd .strict (hdr 2 8) [0, 0, 0, 0, 0, 0]
#guard !bkgd .libpng (hdr 6 16) [0, 0, 0, 0, 0, 0, 0]
#guard bkgd .libpng (hdr 6 16) [0, 0, 0, 0, 0, 0]

-- bkgd, masked and unmasked (`ignoreUnmaskedBkgd`)
#guard bkgd .strict (hdr 0 4) [0, 16]
#guard !bkgd (only ({ · with ignoreUnmaskedBkgd := true })) (hdr 0 4) [0, 16]
#guard bkgd .libpng (hdr 0 4) [0, 15]
#guard !bkgd .libpng (hdr 0 1) [0, 2]
#guard bkgd .libpng (hdr 0 1) [0, 1]
#guard !bkgd .libpng (hdr 4 8) [1, 0]
#guard bkgd .strict (hdr 4 8) [1, 0]
#guard bkgd .libpng (hdr 4 8) [0, 255]
#guard bkgd .libpng (hdr 0 16) [255, 255]
#guard bkgd .strict (hdr 2 8) [0, 1, 0, 2, 1, 3]
#guard !bkgd .libpng (hdr 2 8) [0, 1, 0, 2, 1, 3]
#guard !bkgd .libpng (hdr 6 8) [0, 1, 1, 2, 0, 3]
#guard !bkgd .libpng (hdr 6 8) [1, 1, 0, 2, 0, 3]
#guard bkgd .libpng (hdr 6 8) [0, 255, 0, 255, 0, 255]
#guard bkgd .libpng (hdr 2 16) [1, 1, 2, 2, 3, 3]
-- an index is not judged
#guard bkgd .libpng (hdr 3 1) [200]
