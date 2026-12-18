import Png.Spec.Sequence

/-! Unit tests of `Png.Spec.Sequence`: `effective`, each rule in both directions, for `strict`,
`libpng` and one quirk at a time. -/

open Png.Spec Png.Spec.Chunk Png.Spec.Sequence

/-- A chunk of type `t`, with data `d` and a CRC that is right or not. -/
private def mk (t : String) (d : List UInt8 := []) (ok : Bool := true) : Chunk :=
  { type := t.toUTF8.toList, data := d, crcOk := ok }

private def ihdr0 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0]
private def ihdr2 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0]
private def ihdr3 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0]
private def ihdr6 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 6, 0, 0, 0]
private def idat : Chunk := mk "IDAT" [1, 2, 3]
private def iend : Chunk := mk "IEND"
private def plte : Chunk := mk "PLTE" [1, 2, 3, 4, 5, 6]
/-- A PLTE chunk whose CRC is wrong. -/
private def badPlte : Chunk := { plte with crcOk := false }
private def gama : Chunk := mk "gAMA" [0, 0, 0, 1]

/-- A quirk set that is `strict` except for one field set by `f`. -/
private def only (f : Quirks → Quirks) : Quirks := f Quirks.strict

-- the minimum, and the requirements of the result
#guard effective .strict [ihdr0, idat, iend] == some [ihdr0, idat, iend]
#guard effective .strict [ihdr0, iend] == none
#guard effective .strict [ihdr0, idat] == none
#guard effective .strict [] == none
#guard effective .strict [ihdr0, idat, iend, iend] == none
#guard effective .strict [ihdr0, iend, idat] == none
#guard effective .strict [ihdr0, ihdr0, idat, iend] == none
#guard effective .libpng [ihdr0, ihdr0, idat, iend] == none
-- an IHDR that is not valid
#guard effective .libpng [mk "IHDR" [0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0], idat, iend] == none
#guard effective .libpng [mk "IHDR" [1, 2, 3], idat, iend] == none

-- IDAT: consecutive, empty chunks between others are part of the run
#guard effective .strict [ihdr0, idat, mk "IDAT", idat, iend] ==
  some [ihdr0, idat, mk "IDAT", idat, iend]
#guard effective .strict [ihdr0, idat, mk "tEXt", idat, iend] == none


#guard effective (only ({ · with ignoreLateIdat := true })) [ihdr0, idat, mk "tEXt", idat, iend] ==
  some [ihdr0, idat, mk "tEXt", iend]
#guard effective (only ({ · with ignoreLateIdat := true }))
    [ihdr0, idat, mk "tEXt", idat, idat, iend] == some [ihdr0, idat, mk "tEXt", iend]
-- a late IDAT with a wrong CRC is an error even when late IDATs are dropped
#guard effective .libpng [ihdr0, idat, mk "tEXt", { idat with crcOk := false }, iend] == none
-- a chunk dropped for its CRC still ends the run
#guard effective (only ({ · with ignoreAncillaryCrc := true }))
    [ihdr0, idat, mk "tEXt" [] false, idat, iend] == none
#guard effective .libpng [ihdr0, idat, mk "tEXt" [] false, idat, iend] == some [ihdr0, idat, iend]
-- an IDAT before the IHDR
#guard effective .libpng [idat, ihdr0, iend] == none

-- CRC, by chunk kind
#guard effective .strict [ihdr0, gama, idat, iend] == some [ihdr0, gama, idat, iend]
#guard effective .strict [ihdr0, mk "gAMA" [0, 0, 0, 1] false, idat, iend] == none
#guard effective (only ({ · with ignoreAncillaryCrc := true }))
    [ihdr0, mk "gAMA" [0, 0, 0, 1] false, idat, iend] == some [ihdr0, idat, iend]
#guard effective .libpng [ihdr0, mk "zzzz" [] false, idat, iend] == some [ihdr0, idat, iend]
#guard effective .strict [ihdr0, mk "zzzz" [] false, idat, iend] == none
#guard effective .strict [{ ihdr0 with crcOk := false }, idat, iend] == none
#guard effective .libpng [{ ihdr0 with crcOk := false }, idat, iend] == none
#guard effective .libpng [ihdr0, { idat with crcOk := false }, iend] == none
#guard effective .strict [ihdr0, idat, { iend with crcOk := false }] == none
#guard effective (only ({ · with ignoreIendCrc := true }))
    [ihdr0, idat, { iend with crcOk := false }] == some [ihdr0, idat, { iend with crcOk := false }]
#guard effective .libpng [ihdr3, badPlte, idat, iend] == none
#guard effective .libpng [ihdr3, plte, { idat with crcOk := false }, iend] == none
#guard effective .strict [ihdr2, badPlte, idat, iend] == none
#guard effective (only ({ · with ignoreAncillaryCrc := true }))
    [ihdr2, badPlte, idat, iend] == none
#guard effective (only ({ · with useBadCrcPlteInRgb := true }))
    [ihdr2, badPlte, idat, iend] == some [ihdr2, badPlte, idat, iend]
#guard effective .libpng [ihdr6, badPlte, idat, iend] == some [ihdr6, badPlte, idat, iend]
-- a bad-CRC PLTE in a grey image is ancillary-like: libpng ignores the chunk
#guard effective .strict [ihdr0, badPlte, idat, iend] == none
#guard effective .libpng [ihdr0, badPlte, idat, iend] == some [ihdr0, idat, iend]

-- IHDR first
#guard effective .strict [mk "teSt", ihdr0, idat, iend] == none
#guard effective (only ({ · with allowUnknownBeforeIhdr := true }))
    [mk "teSt", mk "fcTL", ihdr0, idat, iend] == some [mk "teSt", mk "fcTL", ihdr0, idat, iend]
#guard effective .libpng [mk "tEXt", ihdr0, idat, iend] == none
#guard effective .libpng [mk "teSt" [] false, ihdr0, idat, iend] == some [ihdr0, idat, iend]
#guard effective .libpng [mk "TeSt", ihdr0, idat, iend] == none
#guard effective .libpng [plte, ihdr0, idat, iend] == none
#guard effective .libpng [iend] == none

-- IEND with data
#guard effective .strict [ihdr0, idat, mk "IEND" [0]] == none
#guard effective (only ({ · with ignoreIendData := true })) [ihdr0, idat, mk "IEND" [0]] ==
  some [ihdr0, idat, mk "IEND" [0]]

-- unknown chunks
#guard effective .strict [mk "zzZz", ihdr0, idat, iend] == none
#guard effective .strict [ihdr0, idat, mk "zzZz", iend] == some [ihdr0, idat, mk "zzZz", iend]
#guard effective .strict [ihdr0, idat, mk "zzZz", mk "zzZz", iend] ==
  some [ihdr0, idat, mk "zzZz", mk "zzZz", iend]
#guard effective .libpng [ihdr0, idat, mk "ZzZz", iend] == none
#guard effective .strict [ihdr0, mk "acTL", idat, mk "fdAT", iend] ==
  some [ihdr0, mk "acTL", idat, mk "fdAT", iend]

-- multiplicity: once, many
#guard effective .strict [ihdr0, gama, gama, idat, iend] == none
#guard effective (only ({ · with allowDuplicateAncillary := true }))
    [ihdr0, gama, mk "gAMA" [0, 0, 0, 2], idat, iend] == some [ihdr0, gama, idat, iend]
#guard effective .strict [ihdr0, mk "tEXt", mk "tEXt", mk "sPLT", mk "sPLT", idat, iend] ==
  some [ihdr0, mk "tEXt", mk "tEXt", mk "sPLT", mk "sPLT", idat, iend]
#guard effective .strict [ihdr0, mk "tIME", idat, mk "tIME", iend] == none
#guard effective .libpng [ihdr0, mk "tIME", idat, mk "tIME", iend] ==
  some [ihdr0, mk "tIME", idat, iend]
-- a copy dropped for its CRC is no duplicate
#guard effective .libpng [ihdr0, mk "gAMA" [0, 0, 0, 1] false, gama, idat, iend] ==
  some [ihdr0, gama, idat, iend]

-- position
#guard effective .strict [ihdr0, idat, gama, iend] == none
#guard effective (only ({ · with allowMisplacedAncillary := true })) [ihdr0, idat, gama, iend] ==
  some [ihdr0, idat, iend]
#guard effective .strict [ihdr0, idat, mk "tEXt", mk "tIME", iend] ==
  some [ihdr0, idat, mk "tEXt", mk "tIME", iend]
#guard effective .strict [ihdr0, idat, mk "pHYs", iend] == none
#guard effective .strict [ihdr0, idat, mk "sPLT", iend] == none
#guard effective .strict [ihdr0, idat, mk "eXIf", iend] == none
#guard effective .libpng [ihdr0, idat, mk "eXIf", iend] == some [ihdr0, idat, mk "eXIf", iend]
-- before PLTE
#guard effective .strict [ihdr2, plte, gama, idat, iend] == none
#guard effective .libpng [ihdr2, plte, gama, idat, iend] == some [ihdr2, plte, idat, iend]
#guard effective .strict [ihdr2, gama, plte, idat, iend] == some [ihdr2, gama, plte, idat, iend]
-- after PLTE: hIST needs one
#guard effective .strict [ihdr3, plte, mk "hIST" [0, 1, 0, 2, 0, 3], idat, iend] ==
  some [ihdr3, plte, mk "hIST" [0, 1, 0, 2, 0, 3], idat, iend]
#guard effective .strict [ihdr3, mk "hIST", plte, idat, iend] == none
#guard effective .libpng [ihdr0, mk "hIST", idat, iend] == some [ihdr0, idat, iend]
-- the chunks of a missing PLTE
#guard effective .libpng [ihdr3, idat, iend] == none
#guard effective .libpng [ihdr3, mk "tRNS" [128], idat, iend] == none
#guard effective .strict [ihdr3, plte, mk "bKGD" [0], idat, iend] ==
  some [ihdr3, plte, mk "bKGD" [0], idat, iend]
#guard effective .strict [ihdr3, mk "bKGD" [0], plte, idat, iend] == none
#guard effective .libpng [ihdr3, mk "bKGD" [0], plte, idat, iend] == some [ihdr3, plte, idat, iend]
-- a PLTE of an indexed image: once, before the IDAT chunks, valid
#guard effective .libpng [ihdr3, plte, plte, idat, iend] == none
#guard effective .libpng [ihdr3, plte, idat, plte, iend] == none
#guard effective .libpng [ihdr3, mk "PLTE" [1, 2], idat, iend] == none
#guard effective .libpng [ihdr3, mk "PLTE" [], idat, iend] == none
-- a PLTE in other images: dropped, or kept for the decoder to judge
#guard effective .strict [ihdr2, plte, plte, idat, iend] == none
#guard effective .libpng [ihdr2, plte, plte, idat, iend] == some [ihdr2, plte, idat, iend]
#guard effective .libpng [ihdr2, plte, idat, plte, iend] == some [ihdr2, plte, idat, iend]
#guard effective .strict [ihdr2, plte, idat, plte, iend] == none
-- an invalid first PLTE is dropped (libpng) or rejects, and blocks no later one
#guard effective .libpng [ihdr2, mk "PLTE" [1, 2], plte, idat, iend] ==
  some [ihdr2, plte, idat, iend]
#guard effective .strict [ihdr2, mk "PLTE" [1, 2], idat, iend] == none
#guard effective .libpng [ihdr2, mk "PLTE" [1, 2], idat, iend] == some [ihdr2, idat, iend]
#guard effective (only ({ · with ignoreInvalidPlteInRgb := true }))
    [ihdr2, mk "PLTE" [1, 2], plte, idat, iend] == some [ihdr2, plte, idat, iend]
-- grey: a PLTE is dropped by libpng and rejected by the standard; never kept twice
#guard effective .libpng [ihdr0, plte, plte, idat, iend] == some [ihdr0, idat, iend]
#guard effective .strict [ihdr0, plte, idat, iend] == none
#guard effective .libpng [ihdr0, plte, idat, plte, iend] == some [ihdr0, idat, iend]
-- an unknown critical chunk with a wrong CRC rejects, an ancillary one is dropped (libpng)
#guard effective .libpng [ihdr0, mk "ZzZz" [] false, idat, iend] == none
#guard effective .libpng [ihdr0, mk "zzZz" [] false, idat, iend] == some [ihdr0, idat, iend]
#guard effective .strict [ihdr0, mk "zzZz" [] false, idat, iend] == none

-- tRNS in an indexed image is measured against the palette: an invalid one stays and blocks nothing
#guard effective .strict [ihdr3, plte, mk "tRNS" [128, 1], idat, iend] ==
  some [ihdr3, plte, mk "tRNS" [128, 1], idat, iend]
#guard effective .libpng [ihdr3, plte, mk "tRNS" [128, 1, 2, 3], mk "tRNS" [128], idat, iend] ==
  some [ihdr3, plte, mk "tRNS" [128, 1, 2, 3], mk "tRNS" [128], idat, iend]
#guard effective .libpng [ihdr3, plte, mk "tRNS" [128], mk "tRNS" [127], idat, iend] ==
  some [ihdr3, plte, mk "tRNS" [128], idat, iend]
#guard effective .strict [ihdr3, plte, mk "tRNS" [128, 1, 2, 3], mk "tRNS" [128], idat, iend] ==
  none
-- a bKGD that is not kept is dropped, and does not count as a duplicate in libpng
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend] ==
  some [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard effective .strict [ihdr2, mk "bKGD" [0, 5], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend] == none

-- PLTE after a tRNS or bKGD in a truecolour image: by name in `strict`, by libpng's handler
#guard effective .strict [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], plte, idat, iend] == none
#guard effective .libpng [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], plte, idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], idat, iend]
#guard effective .libpng [ihdr2, mk "tRNS" [0, 1], plte, idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1], plte, idat, iend]
#guard effective .libpng [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3] false, plte, idat, iend] ==
  some [ihdr2, plte, idat, iend]
#guard effective .libpng [ihdr0, mk "tRNS" [0, 1], plte, idat, iend] ==
  some [ihdr0, mk "tRNS" [0, 1], idat, iend]
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], plte, idat, iend] ==
  some [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5, 0], plte, idat, iend] ==
  some [ihdr2, plte, idat, iend]
