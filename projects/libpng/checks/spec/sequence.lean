import Png.Spec.Sequence

/-! What task `libpng/spec/sequence` provides. -/

open Png.Spec Png.Spec.Chunk Png.Spec.Sequence

#check (effective : CheckOrder → Quirks → List Chunk → Option (List Chunk))
#check (CheckOrder.libpng : CheckOrder)

def mk (t : String) (d : List UInt8 := []) (ok : Bool := true) : Chunk :=
  { type := t.toUTF8.toList, data := d, crcOk := ok }
def ihdr : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0]
def idat : Chunk := mk "IDAT" [1, 2, 3]
def iend : Chunk := mk "IEND"
def good : List Chunk := [ihdr, idat, iend]

#guard CheckOrder.all.all fun o =>
  effective o .strict good == some good
#guard CheckOrder.all.all fun o =>
  effective o .libpng good == some good
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, mk "gAMA" [0, 0, 0, 1], mk "tEXt" [97, 0, 98], idat, iend] ==
  some [ihdr, mk "gAMA" [0, 0, 0, 1], mk "tEXt" [97, 0, 98], idat, iend]
-- IDAT must be consecutive
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, idat, mk "tEXt", idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, idat, mk "tEXt", idat, iend] == some [ihdr, idat, mk "tEXt", iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, idat, idat, iend] == some [ihdr, idat, idat, iend]
-- repeated and misplaced ancillary chunks
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, mk "gAMA", mk "gAMA", idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, mk "gAMA", mk "gAMA", idat, iend] == some [ihdr, mk "gAMA", idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, idat, mk "gAMA", iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, idat, mk "gAMA", iend] == some [ihdr, idat, iend]
-- CRC policy
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, mk "tEXt" [] false, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, mk "tEXt" [] false, idat, iend] == some [ihdr, idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, idat, mk "IEND" [] false] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, idat, mk "IEND" [] false] == some [ihdr, idat, mk "IEND" [] false]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [{ ihdr with crcOk := false }, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, { idat with crcOk := false }, iend] == none
-- IHDR first
#guard CheckOrder.all.all fun o =>
  effective o .strict [mk "teSt", ihdr, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [mk "teSt", ihdr, idat, iend] == some [mk "teSt", ihdr, idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [mk "gAMA", ihdr, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [mk "TeSt", ihdr, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [idat, iend] == none
-- IEND with data; no IDAT
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, idat, mk "IEND" [0]] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, idat, mk "IEND" [0]] == some [ihdr, idat, mk "IEND" [0]]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, iend] == none
-- unknown chunks
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr, mk "teSt" [1], idat, mk "zzZz", iend] ==
  some [ihdr, mk "teSt" [1], idat, mk "zzZz", iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr, mk "TeSt" [1], idat, iend] == none
-- a PLTE and its tRNS in an indexed image
def ihdr3 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [128], idat, iend] ==
  some [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [128], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr3, mk "tRNS" [128], mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr3, mk "tRNS" [128], mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend] ==
  some [ihdr3, mk "PLTE" [1, 2, 3, 4, 5, 6], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr3, idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr3, mk "PLTE" [1, 2, 3], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr3, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] == none
def ihdr2 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr2, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "PLTE" [1, 2, 3], idat, mk "PLTE" [1, 2, 3], iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1, 0, 2, 0, 3], idat, iend]
-- a PLTE after a tRNS or bKGD of a truecolour image is dropped only when libpng's handler accepted that
-- chunk (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`); the cases were run through libpng 1.6.59
def ihdr6 : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 6, 0, 0, 0]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "bKGD" [0, 5], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr2, mk "bKGD" [0, 5], mk "PLTE" [1, 2, 3], idat, iend] == none
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o { Quirks.libpng with ignoreUnmaskedBkgd := false }
    [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "bKGD" [1, 5, 0, 0, 0, 0], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "bKGD" [0, 5, 0, 0, 0, 0] false, mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "tRNS" [0, 1], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [0, 1], mk "PLTE" [1, 2, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr2, mk "tRNS" [1, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr2, mk "tRNS" [1, 1, 0, 2, 0, 3], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .libpng [ihdr6, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend] ==
  some [ihdr6, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [1, 2, 3], idat, iend]
-- a bKGD in its place is kept; one that `bkgd` does not keep is dropped
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5, 0, 0, 0, 0], idat, iend]
#guard CheckOrder.all.all fun o =>
  effective o .strict [ihdr2, mk "PLTE" [1, 2, 3], mk "bKGD" [0, 5], idat, iend] ==
  some [ihdr2, mk "PLTE" [1, 2, 3], idat, iend]
