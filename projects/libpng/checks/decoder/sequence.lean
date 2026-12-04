import Png.Decoder.Sequence
import Png.Spec.Quirks

/-! What task `libpng/decoder/sequence` provides. -/

open Png.Spec Png.Decoder.Chunk Png.Decoder.Sequence

#check (effective : Quirks → List Chunk → Option (List Chunk))

def mk (t : String) (d : List UInt8 := []) (ok : Bool := true) : Chunk :=
  { type := t.toUTF8.toList, data := d, crcOk := ok }
def ihdr : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0]
def idat : Chunk := mk "IDAT" [1, 2, 3]
def iend : Chunk := mk "IEND"
def good : List Chunk := [ihdr, idat, iend]

#guard effective .strict good == some good
#guard effective .libpng good == some good
#guard effective .strict [ihdr, mk "gAMA" [0, 0, 0, 1], mk "tEXt" [97, 0, 98], idat, iend] ==
  some [ihdr, mk "gAMA" [0, 0, 0, 1], mk "tEXt" [97, 0, 98], idat, iend]
-- IDAT must be consecutive
#guard effective .strict [ihdr, idat, mk "tEXt", idat, iend] == none
#guard effective .libpng [ihdr, idat, mk "tEXt", idat, iend] == some [ihdr, idat, mk "tEXt", iend]
#guard effective .strict [ihdr, idat, idat, iend] == some [ihdr, idat, idat, iend]
-- repeated and misplaced ancillary chunks
#guard effective .strict [ihdr, mk "gAMA", mk "gAMA", idat, iend] == none
#guard effective .libpng [ihdr, mk "gAMA", mk "gAMA", idat, iend] == some [ihdr, mk "gAMA", idat, iend]
#guard effective .strict [ihdr, idat, mk "gAMA", iend] == none
#guard effective .libpng [ihdr, idat, mk "gAMA", iend] == some [ihdr, idat, iend]
-- CRC policy
#guard effective .strict [ihdr, mk "tEXt" [] false, idat, iend] == none
#guard effective .libpng [ihdr, mk "tEXt" [] false, idat, iend] == some [ihdr, idat, iend]
#guard effective .strict [ihdr, idat, mk "IEND" [] false] == none
#guard effective .libpng [ihdr, idat, mk "IEND" [] false] == some [ihdr, idat, mk "IEND" [] false]
#guard effective .libpng [{ ihdr with crcOk := false }, idat, iend] == none
#guard effective .libpng [ihdr, { idat with crcOk := false }, iend] == none
-- IHDR first
#guard effective .strict [mk "teSt", ihdr, idat, iend] == none
#guard effective .libpng [mk "teSt", ihdr, idat, iend] == some [mk "teSt", ihdr, idat, iend]
#guard effective .libpng [mk "gAMA", ihdr, idat, iend] == none
#guard effective .libpng [mk "TeSt", ihdr, idat, iend] == none
#guard effective .libpng [idat, iend] == none
-- IEND with data; no IDAT
#guard effective .strict [ihdr, idat, mk "IEND" [0]] == none
#guard effective .libpng [ihdr, idat, mk "IEND" [0]] == some [ihdr, idat, mk "IEND" [0]]
#guard effective .libpng [ihdr, iend] == none
-- unknown chunks
#guard effective .strict [ihdr, mk "teSt" [1], idat, mk "zzZz", iend] ==
  some [ihdr, mk "teSt" [1], idat, mk "zzZz", iend]
#guard effective .libpng [ihdr, mk "TeSt" [1], idat, iend] == none
-- a PLTE and its tRNS in an indexed image
def ihdr3 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0]
#guard effective .strict [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [128], idat, iend] ==
  some [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [128], idat, iend]
#guard effective .strict [ihdr3, mk "tRNS" [128], mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend] == none
#guard effective .libpng [ihdr3, mk "tRNS" [128], mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend] ==
  some [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend]
#guard effective .libpng [ihdr3, idat, iend] == none
#guard effective .libpng [ihdr3, mk "PLTE" [1, 2, 3], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard effective .libpng [ihdr3, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] == none
def ihdr2 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0]
#guard effective .strict [ihdr2, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] == none
#guard effective .libpng [ihdr2, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard effective .strict [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard effective .libpng [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], idat, iend]
-- a PLTE after a tRNS or bKGD of a truecolour image is dropped only when libpng's handler accepted that
-- chunk (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`); the cases were run through libpng 1.6.59
def ihdr6 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 6, 0, 0, 0]
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard effective .strict [ihdr2, mk "bKGD" [0, 5], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard effective .libpng [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard effective { Quirks.libpng with ignoreUnmaskedBkgd := false }
    [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], idat, iend]
#guard effective .libpng [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0] false, mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard effective .libpng [ihdr2, mk "tRNS" [0, 1], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1], mk "PLTE" [1, 2, 3], idat, iend]
#guard effective .libpng [ihdr2, mk "tRNS" [1, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [1, 1, 0, 2, 0, 3], idat, iend]
#guard effective .libpng [ihdr6, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr6, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend]
-- a bKGD in its place is kept; one that `bkgd` does not keep is dropped
#guard effective .strict [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard effective .strict [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
