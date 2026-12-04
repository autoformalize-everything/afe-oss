import Png.Spec.Quirks
import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Palette

/-!
# PNG decoder: chunk ordering, multiplicity and the CRC policy

Which chunks of a framed datastream take part in decoding, as a decoder applies the ordering rules
of `png-3.md §5.6` (Table 7), `png-3.md §11.2` and `png-3.md §13.1`: one pass over the chunk list
with a small state. `effective` has the name and type of `Png.Spec.Sequence.effective`, and
`libpng/proofs/sequence` proves them equal for every `Quirks`; nothing is proved here.

`effective q cs` is `none` when the datastream is rejected, and otherwise the chunks that are
used, in order: the chunks of `cs` less those that libpng drops "as if they were absent" under a
quirk of `q`. What a kept chunk says (its fields, its length) is for the modules that read it;
`Png.Decoder.Palette` has the PLTE, tRNS and bKGD.

## The rules

* **IHDR** (`png-3.md §11.2.1`) comes first and once, and its 13 bytes are a valid header
  (`Png.Decoder.Header.parse`). With `q.allowUnknownBeforeIhdr` unknown ancillary chunks may come
  before it (`png_handle_chunk`, `pngrutil.c:3132-3144`: the APNG chunks acTL, fcTL and fdAT
  count as unknown there); any other chunk before it is an error.
* **PLTE** (`png-3.md §11.2.2`) comes before the first IDAT, once, and whether it may be there at
  all and what it holds is `Png.Decoder.Palette.plte`'s. An indexed image needs one before its
  first IDAT, and a PLTE that is out of place, repeated or invalid is an error there. In an
  image that is not indexed it is misplaced after the IDAT chunks (`q.allowMisplacedAncillary`
  drops it), repeated (`q.allowDuplicateAncillary` drops it) and, when the image is a
  truecolour one, misplaced after a tRNS or bKGD chunk (Table 7: those come after PLTE). libpng
  drops the PLTE only after a tRNS or bKGD that it accepted, judged here by
  `Png.Decoder.Palette.trns` (`keep`) and `Png.Decoder.Palette.bkgd`
  (`png_handle_PLTE`, `pngrutil.c:1022-1024`; a chunk that failed is not recorded as seen,
  `pngrutil.c:3219-3222`); without `q.allowMisplacedAncillary` any tRNS or bKGD that survived
  before it is an error.
* **IDAT** (`png-3.md §11.2.3`) comes after IHDR, and after a PLTE in an indexed image, in one
  consecutive run of at least one chunk. A chunk of another type ends the run, and an IDAT after
  that is an error, or with `q.ignoreLateIdat` is dropped (`png_push_read_chunk`,
  `pngpread.c:228-229`). A wrong CRC in an IDAT is an error.
* **IEND** (`png-3.md §11.2.4`) comes last and once, after an IDAT, with no data, or with
  `q.ignoreIendData` with data (`png_handle_IEND`, `pngrutil.c:1091-1105`). A wrong CRC is an
  error, or with `q.ignoreIendCrc` it is not (`pngrutil.c:1101`).
* **Ancillary chunks** other than the APNG ones are placed by Table 7 of `png-3.md §5.6`,
  `placement` below. A chunk
  against its row is an error, or with `q.allowMisplacedAncillary` dropped (`png_handle_chunk`,
  `pngrutil.c:3147-3152`, `pngrutil.c:3207-3216`), but for an eXIf after the IDAT chunks, which
  libpng reads (`pngrutil.c:3066`: its row has no `pos_before`). A repeat of one that may occur
  once is an error, or with `q.allowDuplicateAncillary` dropped (`pngrutil.c:3157-3161`). The
  tRNS, bKGD and hIST chunks come after the PLTE chunk: `png-3.md §11.3.4.2` has an hIST only
  where a PLTE appears, and an indexed image has a PLTE, so for it a tRNS or bKGD before the PLTE
  is misplaced too (`pngrutil.c:1738-1743`, `pngrutil.c:1791-1796`); in the other colour types
  they have no PLTE to follow unless one comes later.
* **Unknown chunks.** An unknown ancillary chunk is never an error (`png-3.md §13.1`), and is
  kept, at any place and any number of times; an unknown critical one is an error
  (`png-3.md §13.1`). The APNG chunks acTL, fcTL and fdAT are unknown chunks to libpng, which has
  no reader for them (`pngrutil.c:2980-2982`), and `png_handle_chunk` sends a chunk without one to
  `png_handle_unknown` before any placement or repeat check (`pngrutil.c:3132-3136`): so they are
  kept anywhere, as `Png.Spec.Sequence.effective` keeps them, and their rows of Table 7 are not
  consulted.
* **The CRC** of an ancillary chunk: a wrong one is an error, or with `q.ignoreAncillaryCrc` the
  chunk is dropped as if absent (`png_crc_finish_critical`, `pngrutil.c:311-357`), and then a
  later copy is no repeat and a PLTE after it is in place. The PLTE of a truecolour image with a
  wrong CRC is used with `q.useBadCrcPlteInRgb` (`pngrutil.c:1048-1051`) and an error without;
  the PLTE of an indexed image, IHDR and IDAT are an error (`png-3.md §13.1`: a CRC mismatch may
  be regarded as fatal).

## Choices

* A chunk is judged in libpng's order: the position, then the repeat (`pngrutil.c:3147-3161`),
  then what the chunk holds, and its CRC (which libpng checks on every path, even a chunk that it
  drops) is an error when `q.ignoreAncillaryCrc` is off whatever else is wrong with it.
* The tRNS chunk is kept whenever its place is right, whether or not `Png.Decoder.Palette.trns`
  accepts its data: what to do with it is `trns`'s `Disposition`, which the module that decodes
  applies to every tRNS chunk of the result in order (`reject` fails, `drop` skips it, `keep`
  uses it). It counts as seen, for a repeat and for a later PLTE, only when `trns` keeps it, as
  in libpng. A bKGD that `Png.Decoder.Palette.bkgd` does not keep is dropped here, its content
  being no part of the outcome.
* Table 7 is data: `placement`, an `Array` of one `Placement` per chunk of the table, found by
  its type bytes. The chunks of the table seen so far are a bit set, `UInt64`, by row index.
* The loop is tail recursive, with the kept chunks in an accumulator in reverse.
-/

namespace Png.Decoder.Sequence

open Png.Spec (Quirks)
open Png.Decoder.Chunk (Chunk iendType idatType)
open Png.Decoder.Header (Header)
open Png.Decoder.Palette (Rgb Disposition)

/-- How often a chunk may occur (`png-3.md §5.6`, Table 7, "Multiple allowed"). -/
inductive Multiple where
  /-- At most once. -/
  | no
  /-- Any number of times. -/
  | yes
  /-- One before the first IDAT and any number after it (fcTL). -/
  | afterIdat
  deriving DecidableEq, Repr

/-- A row of Table 7 of `png-3.md §5.6`: where an ancillary chunk may be and how often. -/
structure Placement where
  /-- The four type bytes. -/
  type : List UInt8
  /-- How often the chunk may occur. -/
  multiple : Multiple
  /-- The chunk comes before the PLTE chunk ("Before PLTE and IDAT"). -/
  beforePlte : Bool
  /-- The chunk comes before the first IDAT chunk. -/
  beforeIdat : Bool
  /-- The chunk comes after the PLTE chunk ("After PLTE; before IDAT"). -/
  afterPlte : Bool
  /-- The chunk appears only when there is a PLTE chunk, as `png-3.md §11.3.4.2` says of hIST. -/
  needsPlte : Bool
  /-- The chunk comes after the first IDAT chunk ("After IDAT"). -/
  afterIdat : Bool

/-- The row of Table 7 for the chunk type `s` (`png-3.md §5.6`), its columns as the fields. -/
private def row (s : String) (multiple : Multiple := .no)
    (beforePlte beforeIdat afterPlte needsPlte afterIdat : Bool := false) : Placement :=
  { type := s.toUTF8.toList, multiple, beforePlte, beforeIdat, afterPlte, needsPlte, afterIdat }

/-- Table 7 of `png-3.md §5.6`, the ancillary chunks (`id="table53"` in `standard/png-3.html`),
in the order of the table. The rows of the APNG chunks acTL, fcTL and fdAT are there for fidelity
to the table, but `step` never consults them: libpng treats those chunks as unknown (`isApng`). -/
def placement : Array Placement := #[
  row "acTL" (beforeIdat := true),
  row "cHRM" (beforePlte := true) (beforeIdat := true),
  row "cICP" (beforePlte := true) (beforeIdat := true),
  row "gAMA" (beforePlte := true) (beforeIdat := true),
  row "iCCP" (beforePlte := true) (beforeIdat := true),
  row "mDCV" (beforePlte := true) (beforeIdat := true),
  row "cLLI" (beforePlte := true) (beforeIdat := true),
  row "sBIT" (beforePlte := true) (beforeIdat := true),
  row "sRGB" (beforePlte := true) (beforeIdat := true),
  row "bKGD" (beforeIdat := true) (afterPlte := true),
  row "hIST" (beforeIdat := true) (afterPlte := true) (needsPlte := true),
  row "tRNS" (beforeIdat := true) (afterPlte := true),
  row "eXIf" (beforeIdat := true),
  row "fcTL" .afterIdat,
  row "pHYs" (beforeIdat := true),
  row "sPLT" .yes (beforeIdat := true),
  row "fdAT" .yes (afterIdat := true),
  row "tIME",
  row "iTXt" .yes,
  row "tEXt" .yes,
  row "zTXt" .yes]

/-- The index in `placement` and the row of a chunk type, or `none` for a type that is not in
the table. -/
def placementRow (type : List UInt8) : Option (Nat × Placement) :=
  match placement.findIdx? fun p => p.type == type with
  | some i => placement[i]?.map (i, ·)
  | none => none

/-- Whether libpng has no reader for the type, so that it is an unknown chunk to it, with no
placement or multiplicity check: acTL, fcTL and fdAT, the APNG chunks (`pngrutil.c:2980-2982`,
`pngrutil.c:3132-3136`). They are not placed by `placement` in `step`. -/
def isApng (type : List UInt8) : Bool :=
  type == [97, 99, 84, 76] || type == [102, 99, 84, 76] || type == [102, 100, 65, 84]

/-- The type of a header chunk: `IHDR` (`png-3.md §11.2.1`). -/
def ihdrType : List UInt8 := [73, 72, 68, 82]

/-- The type of the palette chunk: `PLTE` (`png-3.md §11.2.2`). -/
def plteType : List UInt8 := [80, 76, 84, 69]

/-- The type of the transparency chunk: `tRNS` (`png-3.md §11.3.1.1`). -/
def trnsType : List UInt8 := [116, 82, 78, 83]

/-- The type of the background chunk: `bKGD` (`png-3.md §11.3.4.1`). -/
def bkgdType : List UInt8 := [98, 75, 71, 68]

/-- The type of the Exif chunk: `eXIf` (`png-3.md §5.6`, Table 7). -/
def exifType : List UInt8 := [101, 88, 73, 102]

/-- Whether the type is a critical chunk's: bit 5 of its first byte is 0 (`png-3.md §5.4`). -/
def isCritical : List UInt8 → Bool
  | b :: _ => b &&& 32 == 0
  | [] => true

/-- What has been read so far: the header and the palette of the datastream, whether an IDAT run
has begun and ended, which chunks of Table 7 were seen, and the tRNS and bKGD chunks so far. -/
structure State where
  /-- The header, once the IHDR chunk is read. -/
  header : Option Header := none
  /-- The palette of the PLTE chunk that is used, if any. -/
  palette : Option (List Rgb) := none
  /-- The first IDAT chunk is read. -/
  hasIdat : Bool := false
  /-- A chunk other than IDAT followed the IDAT run: the run is over. -/
  afterIdat : Bool := false
  /-- The rows of `placement`, by index, of the chunks kept (and, for tRNS, accepted). -/
  seen : UInt64 := 0
  /-- A tRNS or bKGD chunk is in the result. -/
  hasTrnsBkgd : Bool := false
  /-- A tRNS or bKGD chunk is in the result that `Png.Decoder.Palette.trns` or
  `Png.Decoder.Palette.bkgd` accepted. -/
  acceptedTrnsBkgd : Bool := false

/-- What reading one chunk does: the state after it and whether the chunk is in the result, or
`none` when the datastream is rejected. -/
abbrev Step := Option (State × Bool)

/-- The chunk is dropped, with the state unchanged, as if it were absent; with a wrong CRC and
`q.ignoreAncillaryCrc` off it is an error (`pngrutil.c:311-357`). -/
def dropChunk (q : Quirks) (st : State) (c : Chunk) : Step :=
  if !c.crcOk && !q.ignoreAncillaryCrc then none else some (st, false)

/-- A chunk of a table row, read in place: kept, with its row's bit set when `counts` says it
counts as seen. -/
def keepRow (st : State) (i : Nat) (counts : Bool) : State :=
  if counts then { st with seen := st.seen ||| (1 <<< i.toUInt64) } else st

/-- The ancillary chunk `c` of row `i` of `placement`, read in the state `st` under `q`: the
position, the repeat, the CRC, and, for the tRNS and bKGD chunks, what they hold
(`png-3.md §5.6`, `png-3.md §13.1`). -/
def readAncillary (q : Quirks) (st : State) (h : Header) (c : Chunk) (i : Nat)
    (p : Placement) : Step :=
  if !c.crcOk && !q.ignoreAncillaryCrc then none
  else
    let needPlte := p.afterPlte && (p.needsPlte || h.colorType == 3) && st.palette.isNone
    let misplaced := (p.beforePlte && st.palette.isSome) || (p.beforeIdat && st.hasIdat) ||
      needPlte || (p.afterIdat && !st.hasIdat)
    let repeated := (st.seen >>> i.toUInt64) &&& 1 == 1 &&
      (match p.multiple with | .no => true | .yes => false | .afterIdat => !st.hasIdat)
    if misplaced && !(q.allowMisplacedAncillary && c.type == exifType) then
      if q.allowMisplacedAncillary then dropChunk q st c else none
    else if repeated then
      if q.allowDuplicateAncillary then dropChunk q st c else none
    else if !c.crcOk then some (st, false)
    else if c.type == trnsType then
      let ok := match Png.Decoder.Palette.trns q h (st.palette.getD []) c.data with
        | .keep _ => true
        | _ => false
      some ({ keepRow st i ok with hasTrnsBkgd := true,
                                   acceptedTrnsBkgd := st.acceptedTrnsBkgd || ok }, true)
    else if c.type == bkgdType then
      if Png.Decoder.Palette.bkgd q h c.data then
        some ({ keepRow st i true with hasTrnsBkgd := true, acceptedTrnsBkgd := true }, true)
      else some ({ st with hasTrnsBkgd := true }, false)
    else some (keepRow st i true, true)

/-- A chunk that is not in Table 7 and not critical: an unknown ancillary chunk, kept unless its
CRC is wrong and ignored (`png-3.md §13.1`). -/
def readUnknown (q : Quirks) (st : State) (c : Chunk) : Step :=
  if c.crcOk then some (st, true) else dropChunk q st c

/-- The PLTE chunk `c` in the state `st` and the header `h`, under `q`: in an indexed image a
PLTE out of place, repeated, invalid or with a wrong CRC is an error (`png-3.md §11.2.2`,
`png-3.md §13.1`); in another colour type it is dropped, under the quirk for what is wrong
with it, or used (`png_handle_PLTE`, `pngrutil.c:999-1024`). -/
def readPlte (q : Quirks) (st : State) (h : Header) (c : Chunk) : Step :=
  let indexed := h.colorType == 3
  let soft (allow : Bool) : Step := if !indexed && allow then dropChunk q st c else none
  -- the PLTE after a tRNS or bKGD of a truecolour image (`pngrutil.c:1022-1024`)
  let late := if q.allowMisplacedAncillary then st.acceptedTrnsBkgd else st.hasTrnsBkgd
  if st.palette.isSome then soft q.allowDuplicateAncillary
  else if st.hasIdat then soft q.allowMisplacedAncillary
  else
    match Png.Decoder.Palette.plte q h c.data with
    | .drop => dropChunk q st c
    | .reject =>
      if c.data.isEmpty && late && !indexed && q.allowMisplacedAncillary then dropChunk q st c
      else none
    | .keep palette =>
      if late then soft q.allowMisplacedAncillary
      else if !c.crcOk && (indexed || !q.useBadCrcPlteInRgb) then none
      else some ({ st with palette := some palette }, true)

/-- The IDAT chunk `c` in the state `st`: the first of a consecutive run is in place after IHDR,
and after the PLTE of an indexed image; one after the run is an error, or dropped with
`q.ignoreLateIdat` (`pngpread.c:228-229`); a wrong CRC is an error (`png-3.md §11.2.3`,
`png-3.md §13.1`). -/
def readIdat (q : Quirks) (st : State) (c : Chunk) : Step :=
  match st.header with
  | none => none
  | some h =>
    if !c.crcOk then none
    else if st.afterIdat then (if q.ignoreLateIdat then some (st, false) else none)
    else if h.colorType == 3 && st.palette.isNone then none
    else some ({ st with hasIdat := true }, true)

/-- One chunk other than IEND, read in the state `st` under `q`. -/
def step (q : Quirks) (st : State) (c : Chunk) : Step :=
  let r : Step :=
    if c.type == ihdrType then
      match st.header with
      | some _ => none
      | none =>
        if !c.crcOk then none
        else match Png.Decoder.Header.parse c.data with
          | none => none
          | some h => some ({ st with header := some h }, true)
    else match st.header with
      | none =>
        -- before IHDR (`pngrutil.c:3132-3144`)
        if q.allowUnknownBeforeIhdr && !isCritical c.type &&
            (isApng c.type || (placementRow c.type).isNone) then
          readUnknown q st c
        else none
      | some h =>
        if c.type == idatType then readIdat q st c
        else if c.type == plteType then readPlte q st h c
        -- acTL, fcTL and fdAT have no reader in libpng: unknown, kept at any place
        -- (`pngrutil.c:2980-2982`, `pngrutil.c:3132-3136`)
        else if isApng c.type then readUnknown q st c
        else match placementRow c.type with
          | some (i, p) => readAncillary q st h c i p
          | none => if isCritical c.type then none else readUnknown q st c
  -- every chunk but an IDAT after the IDAT run has begun ends the run
  match r with
  | some (st', k) =>
    some (if c.type != idatType && st'.hasIdat then { st' with afterIdat := true } else st', k)
  | none => none

/-- The chunks that take part in decoding the datastream `cs` under `q` (`png-3.md §5.6`,
`png-3.md §11.2`, `png-3.md §13.1`), `none` when it is rejected: the loop of `effective`, with
the chunks kept so far in `acc`, last first. -/
def effectiveAux (q : Quirks) (st : State) (acc : List Chunk) : List Chunk → Option (List Chunk)
  | [] => none
  | c :: rest =>
    if c.type == iendType then
      if rest.isEmpty && st.header.isSome && st.hasIdat &&
          (c.crcOk || q.ignoreIendCrc) && (c.data.isEmpty || q.ignoreIendData) then
        some (c :: acc).reverse
      else none
    else
      match step q st c with
      | none => none
      | some (st', k) => effectiveAux q st' (if k then c :: acc else acc) rest

/-- The chunks that take part in decoding the datastream `cs` under `q`, or `none` when it is
rejected. -/
def effective (q : Quirks) (cs : List Chunk) : Option (List Chunk) :=
  effectiveAux q {} [] cs

end Png.Decoder.Sequence
