import Png.Decoder.Chunk
import Png.Decoder.Sequence
import Png.Spec.Quirks

/-!
Unit tests of `Png.Decoder.Sequence` for Table 7 of `png-3.md §5.6`, the sequence quirks, APNG
chunks treated as unknown, and PLTE placement after a tRNS or bKGD.
-/

namespace Png.Test.DecoderSequence

open Png.Spec Png.Decoder.Chunk Png.Decoder.Sequence

/-- A chunk of type `t`, with data `d` and the CRC `ok`. -/
def mk (t : String) (d : List UInt8 := []) (ok : Bool := true) : Chunk :=
  { type := t.toUTF8.toList, data := d, crcOk := ok }

/-- A 2 by 2 greyscale header. -/
def grey : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 2, 8, 0, 0, 0, 0]
/-- A 2 by 1 truecolour header, 8 bits. -/
def rgb : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 2, 0, 0, 0]
/-- A 2 by 1 indexed header, 1 bit. -/
def pal : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 1, 3, 0, 0, 0]
/-- An IDAT chunk. -/
def dat : Chunk := mk "IDAT" [1, 2, 3]
/-- An IEND chunk. -/
def end_ : Chunk := mk "IEND"
/-- A PLTE chunk of one entry. -/
def plt : Chunk := mk "PLTE" [1, 2, 3]

/-- The datastream is rejected under `q`. -/
def rejects (q : Quirks) (cs : List Chunk) : Bool := (effective q cs).isNone

/-- Whether `effective` under `q` returns `cs` itself. -/
def accepts (q : Quirks) (cs : List Chunk) : Bool := effective q cs == some cs

-- the rows of Table 7 that come before PLTE and IDAT
#guard ["cHRM", "cICP", "gAMA", "iCCP", "mDCV", "cLLI", "sBIT", "sRGB"].all fun t =>
  accepts .strict [rgb, mk t, plt, dat, end_] &&
  rejects .strict [rgb, plt, mk t, dat, end_] &&
  accepts .strict [rgb, mk t, dat, end_] &&
  rejects .strict [rgb, dat, mk t, end_] &&
  rejects .strict [rgb, mk t, mk t, dat, end_] &&
  effective .libpng [rgb, mk t, mk t, dat, end_] == some [rgb, mk t, dat, end_] &&
  effective .libpng [rgb, dat, mk t, end_] == some [rgb, dat, end_]
-- the rows that come before IDAT only
#guard ["eXIf", "pHYs", "sPLT"].all fun t =>
  accepts .strict [rgb, mk t, dat, end_] && accepts .strict [rgb, plt, mk t, dat, end_] &&
  rejects .strict [rgb, dat, mk t, end_]
-- sPLT may be repeated, the others not
#guard accepts .strict [rgb, mk "sPLT", mk "sPLT", dat, end_]
#guard rejects .strict [rgb, mk "pHYs", mk "pHYs", dat, end_]
-- libpng allows eXIf after IDAT (`pngrutil.c:3066`) and checks that pHYs precedes IDAT
-- (`pngrutil.c:3075`, `pngrutil.c:3147-3152`). These guards isolate placement from payload checks.
#guard accepts .libpng [rgb, dat, mk "eXIf", end_]
#guard effective .libpng [rgb, dat, mk "pHYs", end_] == some [rgb, dat, end_]
#guard rejects .strict [rgb, dat, mk "eXIf", end_]
#guard effective .libpng [rgb, mk "eXIf", dat, mk "eXIf", end_] == some [rgb, mk "eXIf", dat, end_]
-- the rows without a place
#guard ["tIME", "iTXt", "tEXt", "zTXt"].all fun t =>
  accepts .strict [rgb, mk t, dat, mk t, end_] == (t != "tIME") &&
  accepts .strict [rgb, dat, mk t, end_] && accepts .strict [rgb, mk t, plt, dat, end_]
-- The APNG chunks are treated as unknown (`pngrutil.c:2980-2982`). After IHDR they may repeat
-- and appear on either side of PLTE and IDAT under both quirk sets.
#guard ["acTL", "fcTL", "fdAT"].all fun t =>
  [Quirks.strict, Quirks.libpng].all fun q =>
    accepts q [rgb, mk t, dat, end_] && accepts q [rgb, dat, mk t, end_] &&
    accepts q [rgb, mk t, mk t, dat, mk t, mk t, end_] && accepts q [rgb, mk t, plt, dat, end_] &&
    accepts q [rgb, plt, mk t, dat, end_] && accepts q [pal, mk t, plt, dat, end_]
#guard accepts .strict [rgb, mk "fcTL", dat, mk "fcTL", mk "fdAT", mk "fcTL", mk "fdAT", end_]
#guard effective .libpng [rgb, mk "fdAT", dat, mk "acTL", end_] ==
  some [rgb, mk "fdAT", dat, mk "acTL", end_]
#guard effective .libpng [mk "acTL" [] false, rgb, mk "fcTL" [] false, dat, end_] ==
  some [rgb, dat, end_]
#guard rejects .strict [rgb, mk "fcTL" [] false, dat, end_]
-- hIST needs a PLTE before it (`png-3.md §11.3.4.2`), and comes before the IDAT chunks
#guard accepts .strict [rgb, plt, mk "hIST" [0, 1], dat, end_]
#guard rejects .strict [rgb, mk "hIST" [0, 1], dat, end_]
#guard rejects .strict [rgb, mk "hIST" [0, 1], plt, dat, end_]
#guard rejects .strict [rgb, plt, dat, mk "hIST" [0, 1], end_]
#guard effective .libpng [rgb, mk "hIST" [0, 1], dat, end_] == some [rgb, dat, end_]
-- a tRNS or bKGD in an image that is not indexed need not follow a PLTE
#guard accepts .strict [grey, mk "tRNS" [0, 1], mk "bKGD" [0, 1], dat, end_]
#guard rejects .strict [grey, dat, mk "tRNS" [0, 1], end_]
#guard rejects .strict [grey, mk "tRNS" [0, 1], mk "tRNS" [0, 1], dat, end_]
#guard rejects .strict [grey, mk "bKGD" [0, 1], mk "bKGD" [0, 1], dat, end_]
-- but in an indexed image it comes after the PLTE
#guard accepts .strict [pal, plt, mk "bKGD" [0], dat, end_]
#guard rejects .strict [pal, mk "bKGD" [0], plt, dat, end_]
#guard effective .libpng [pal, mk "bKGD" [0], plt, dat, end_] == some [pal, plt, dat, end_]

-- unknown chunks: ancillary ones are kept, critical ones are an error
#guard accepts .strict [rgb, mk "teSt", dat, mk "teSt", end_]
#guard rejects .strict [rgb, mk "TeSt", dat, end_]
#guard rejects .libpng [rgb, dat, mk "TeSt", end_]
-- the APNG chunks are unknown to libpng before IHDR (`pngrutil.c:2980-2982`)
#guard accepts .libpng [mk "acTL", mk "fcTL", mk "fdAT", rgb, dat, end_]
#guard rejects .libpng [mk "cHRM", rgb, dat, end_]
#guard rejects .libpng [mk "PLTE", rgb, dat, end_]
#guard rejects .libpng [mk "IDAT", rgb, dat, end_]
#guard effective .libpng [mk "teSt" [] false, rgb, dat, end_] == some [rgb, dat, end_]
#guard rejects { Quirks.libpng with ignoreAncillaryCrc := false }
    [mk "teSt" [] false, rgb, dat, end_]
#guard rejects { Quirks.libpng with allowUnknownBeforeIhdr := false } [mk "teSt", rgb, dat, end_]

-- IHDR: first, once, valid, with a good CRC
#guard rejects .libpng [rgb, rgb, dat, end_]
#guard rejects .libpng [mk "IHDR" [0, 0, 0, 2], dat, end_]
#guard rejects .libpng [mk "IHDR" [0, 0, 0, 0, 0, 0, 0, 1, 8, 2, 0, 0, 0], dat, end_]
#guard rejects .libpng [{ rgb with crcOk := false }, dat, end_]
#guard rejects .strict [dat, rgb, end_]
#guard rejects .libpng []
-- IEND: last, once, after an IDAT, with its quirks one by one
#guard rejects .libpng [rgb, dat]
#guard rejects .libpng [rgb, dat, end_, end_]
#guard rejects .libpng [rgb, dat, end_, mk "teSt"]
#guard rejects .libpng [end_]
#guard rejects .libpng [rgb, end_]
#guard accepts .libpng [rgb, dat, mk "IEND" [1]]
#guard rejects { Quirks.libpng with ignoreIendData := false } [rgb, dat, mk "IEND" [1]]
#guard accepts .libpng [rgb, dat, mk "IEND" [] false]
#guard rejects { Quirks.libpng with ignoreIendCrc := false } [rgb, dat, mk "IEND" [] false]
#guard accepts { Quirks.strict with ignoreIendCrc := true } [rgb, dat, mk "IEND" [] false]
#guard accepts { Quirks.strict with ignoreIendData := true } [rgb, dat, mk "IEND" [1]]

-- IDAT: one run; a late one is dropped with ignoreLateIdat
#guard accepts .strict [rgb, dat, dat, dat, end_]
#guard rejects .strict [rgb, dat, mk "teSt", dat, end_]
#guard effective .libpng [rgb, dat, mk "teSt", dat, dat, end_] == some [rgb, dat, mk "teSt", end_]
#guard effective { Quirks.strict with ignoreLateIdat := true } [rgb, dat, mk "teSt", dat, end_] ==
  some [rgb, dat, mk "teSt", end_]
#guard rejects { Quirks.libpng with ignoreLateIdat := false } [rgb, dat, mk "teSt", dat, end_]
-- a chunk after a late IDAT is still after the IDAT chunks
#guard effective .libpng
    [rgb, dat, mk "teSt", dat, mk "gAMA", end_] == some [rgb, dat, mk "teSt", end_]
#guard rejects .libpng [rgb, dat, mk "teSt", { dat with crcOk := false }, end_]
#guard rejects .libpng [{ dat with crcOk := false }, end_]
-- an indexed image needs its PLTE before the IDAT chunks
#guard rejects .libpng [pal, dat, end_]
#guard accepts .libpng [pal, plt, dat, end_]
#guard rejects .libpng [pal, dat, plt, end_]
#guard rejects .libpng [pal, plt, plt, dat, end_]
#guard rejects .libpng [pal, { plt with crcOk := false }, dat, end_]
#guard rejects .libpng [pal, mk "PLTE", dat, end_]

-- PLTE in an image that is not indexed: after IDAT, twice, with a wrong CRC, in grey
#guard effective .libpng [rgb, dat, plt, end_] == some [rgb, dat, end_]
#guard rejects { Quirks.libpng with allowMisplacedAncillary := false } [rgb, dat, plt, end_]
#guard effective .libpng [rgb, plt, plt, dat, end_] == some [rgb, plt, dat, end_]
#guard rejects { Quirks.libpng with allowDuplicateAncillary := false } [rgb, plt, plt, dat, end_]
#guard accepts .libpng [rgb, { plt with crcOk := false }, dat, end_]
#guard rejects { Quirks.libpng with useBadCrcPlteInRgb := false }
    [rgb, { plt with crcOk := false }, dat, end_]
#guard rejects .strict [rgb, { plt with crcOk := false }, dat, end_]
#guard effective .libpng [grey, plt, dat, end_] == some [grey, dat, end_]
#guard rejects { Quirks.libpng with ignorePlteInGrey := false } [grey, plt, dat, end_]
#guard effective .libpng [rgb, mk "PLTE" [1, 2], dat, end_] == some [rgb, dat, end_]
#guard rejects { Quirks.libpng with ignoreInvalidPlteInRgb := false }
    [rgb, mk "PLTE" [1, 2], dat, end_]
#guard rejects .libpng [rgb, mk "PLTE", dat, end_]
-- a wrong CRC on an ancillary chunk: dropped, so no repeat
#guard effective .libpng [rgb, mk "gAMA" [] false, mk "gAMA", dat, end_] ==
  some [rgb, mk "gAMA", dat, end_]
#guard rejects { Quirks.strict with ignoreAncillaryCrc := true }
    [rgb, mk "gAMA", mk "gAMA" [] false, mk "gAMA", dat, end_]
#guard rejects { Quirks.libpng with ignoreAncillaryCrc := false }
    [rgb, mk "gAMA" [] false, dat, end_]
#guard effective { Quirks.strict with ignoreAncillaryCrc := true }
    [rgb, mk "gAMA" [] false, dat, end_] ==
  some [rgb, dat, end_]

-- a PLTE after a tRNS or bKGD of a truecolour image
/-- The six data bytes of a truecolour tRNS or bKGD chunk. -/
def t6 : List UInt8 := [0, 1, 0, 2, 0, 3]
#guard rejects .strict [rgb, mk "tRNS" t6, plt, dat, end_]
#guard rejects .strict [rgb, mk "bKGD" t6, plt, dat, end_]
#guard rejects { Quirks.libpng with allowMisplacedAncillary := false }
    [rgb, mk "bKGD" t6, plt, dat, end_]
#guard effective .libpng [rgb, mk "bKGD" t6, plt, dat, end_] == some [rgb, mk "bKGD" t6, dat, end_]
#guard effective .libpng [rgb, mk "tRNS" t6, plt, dat, end_] == some [rgb, mk "tRNS" t6, dat, end_]
-- a tRNS that libpng does not accept: kept in the result, and the PLTE stays
#guard accepts .libpng [rgb, mk "tRNS" [0, 1], plt, dat, end_]
-- ... and with ignoreInvalidTrns off the result is the same: the module that decodes rejects the
-- tRNS (`Png.Decoder.Palette.trns`), and the PLTE is no misplaced one
#guard accepts { Quirks.libpng with ignoreInvalidTrns := false }
    [rgb, mk "tRNS" [0, 1], plt, dat, end_]
-- the second tRNS is no repeat when the first is not one libpng accepted
#guard accepts .libpng [rgb, mk "tRNS" [0, 1], mk "tRNS" t6, dat, end_]
#guard rejects .strict [rgb, mk "tRNS" [0, 1], mk "tRNS" t6, dat, end_]
#guard rejects .strict [rgb, mk "tRNS" t6, mk "tRNS" t6, dat, end_]
#guard effective .libpng [rgb, mk "tRNS" t6, mk "tRNS" t6, dat, end_] ==
  some [rgb, mk "tRNS" t6, dat, end_]
-- keepUnmaskedTrns: a sample above the bit depth
#guard effective .libpng [rgb, mk "tRNS" [1, 1, 0, 2, 0, 3], plt, dat, end_] ==
  some [rgb, mk "tRNS" [1, 1, 0, 2, 0, 3], dat, end_]
-- bKGD: kept or dropped by `bkgd`, and a dropped one leaves the PLTE and repeats alone
#guard effective .libpng [rgb, mk "bKGD" [0, 5], plt, dat, end_] == some [rgb, plt, dat, end_]
#guard effective .libpng
    [rgb, mk "bKGD" [1, 5, 0, 0, 0, 0], plt, dat, end_] == some [rgb, plt, dat, end_]
#guard effective { Quirks.libpng with ignoreUnmaskedBkgd := false }
    [rgb, mk "bKGD" [1, 5, 0, 0, 0, 0], plt, dat, end_]
    == some [rgb, mk "bKGD" [1, 5, 0, 0, 0, 0], dat, end_]
#guard effective .libpng [rgb, mk "bKGD" [0, 5], mk "bKGD" t6, plt, dat, end_] ==
  some [rgb, mk "bKGD" t6, dat, end_]
#guard rejects .strict [rgb, plt, mk "bKGD" [0, 5], mk "bKGD" t6, dat, end_]
#guard effective .strict [rgb, plt, mk "bKGD" [0, 5], dat, end_] == some [rgb, plt, dat, end_]
#guard effective .libpng [rgb, mk "bKGD" t6 false, plt, dat, end_] == some [rgb, plt, dat, end_]
-- an empty PLTE after an accepted bKGD is the misplaced chunk, not an invalid palette
#guard effective .libpng
    [rgb, mk "bKGD" t6, mk "PLTE", dat, end_] == some [rgb, mk "bKGD" t6, dat, end_]
-- a colour type 6 tRNS is invalid, so it does not displace the PLTE
/-- A 2 by 1 truecolour-with-alpha header, 8 bits. -/
def rgba : Chunk := mk "IHDR" [0, 0, 0, 2, 0, 0, 0, 1, 8, 6, 0, 0, 0]
#guard accepts .libpng [rgba, mk "tRNS" t6, plt, dat, end_]
-- an indexed image's tRNS is judged against the palette
#guard accepts .strict [pal, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [1, 2], dat, end_]
#guard rejects .strict
    [pal, mk "PLTE" [1, 2, 3, 4, 5, 6], mk "tRNS" [1, 2], mk "tRNS" [1], dat, end_]

-- a long run of chunks is one pass
#guard (effective .libpng ([rgb] ++ List.replicate 2000 (mk "teSt" [1]) ++ [dat, end_])).map
  List.length == some 2003

-- A chunk that fails two checks: the outcome of libpng's order
-- (`Png.Spec.Sequence.CheckOrder.libpng`, the cases of `Png.Test.SpecSequence`). The CRC of an
-- ancillary chunk is looked at last.
#guard rejects { Quirks.strict with ignoreAncillaryCrc := true }
    [grey, dat, mk "sRGB" [0] false, end_]
#guard rejects { Quirks.strict with ignoreAncillaryCrc := true }
    [grey, mk "gAMA" [0, 0, 0, 1], mk "gAMA" [0, 0, 0, 1] false, dat, end_]
#guard rejects { Quirks.strict with ignoreAncillaryCrc := true }
    [grey, { plt with crcOk := false }, dat, end_]
#guard rejects { Quirks.strict with useBadCrcPlteInRgb := true, allowDuplicateAncillary := true }
    [rgb, plt, { plt with crcOk := false }, dat, end_]
-- The length of a PLTE is looked at before "after tRNS or bKGD".
#guard rejects { Quirks.strict with allowMisplacedAncillary := true }
    [rgb, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE" [0, 0, 0, 0], dat, end_]
#guard effective { Quirks.strict with ignoreInvalidPlteInRgb := true }
    [rgb, mk "bKGD", mk "PLTE" [0], dat, end_] == some [rgb, dat, end_]
-- An empty PLTE after an accepted bKGD: dropped in a truecolour image, an error in a greyscale one
-- (`pngrutil.c:1005-1006` comes first).
#guard effective { Quirks.strict with allowMisplacedAncillary := true }
    [rgb, mk "tRNS" [0, 1, 0, 2, 0, 3], mk "PLTE", dat, end_] ==
  some [rgb, mk "tRNS" [0, 1, 0, 2, 0, 3], dat, end_]
#guard rejects { Quirks.strict with allowMisplacedAncillary := true }
    [mk "IHDR" [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], mk "bKGD" [1, 0], mk "PLTE", dat, end_]

end Png.Test.DecoderSequence
