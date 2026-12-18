import Png.Spec.Quirks
import Png.Decoder.Chunk
import Png.Decoder.Header
import Png.Decoder.Palette

/-!
# PNG decoder: chunk ordering, multiplicity and the CRC policy

Which chunks of a framed datastream take part in decoding, as a decoder applies the ordering rules
of `png-3.md §5.6` (Table 7), `png-3.md §11.2` and `png-3.md §13.1`: one pass over the chunk list
with a small state. The decoder's `effective` corresponds to the one specified by
`libpng/spec/sequence`.

`effective q cs` is `none` when the datastream is rejected, and otherwise returns the retained
chunks of `cs` in order. `Png.Decoder.Palette` reads the PLTE, tRNS and bKGD payloads. The quirks
model libpng 1.6.59's progressive reader with the default `pnglibconf.h` configuration, which
enables progressive reading, benign read errors and unknown chunk handling. Benign errors warn
by default (`pngread.c:61-62`).

## The rules

* **IHDR** (`png-3.md §11.2.1`) comes first and once, and its 13 bytes are a valid header
  (`Png.Decoder.Header.parse`). With `q.allowUnknownBeforeIhdr` unknown ancillary chunks may come
  before it; any other chunk before it is an error. This is the task's model of Table 7: a type
  that is not a row of `placement` is unknown, and the APNG chunks acTL, fcTL and fdAT are unknown
  to a decoder of static images (`png-3.md §13.1`). libpng's dispatcher (`png_handle_chunk`,
  `pngrutil.c:3132-3144`) sends a type without a handler to `png_handle_unknown`, and any type with
  a handler to the "missing IHDR" error. In the default build that includes oFFs, pCAL and sCAL
  (handlers `pngrutil.c:2120-2123`, `pngrutil.c:2146-2150`, `pngrutil.c:2270-2274`; dispatch rows
  `pngrutil.c:3082-3090`, `pngpriv.h:985-989`), which this model, having no row for them, keeps
  before IHDR under the quirk although libpng rejects them.
* **PLTE** (`png-3.md §11.2.2`) comes before the first IDAT, once, and whether it may be there at
  all and what it holds is `Png.Decoder.Palette.plte`'s. An indexed image needs one before its
  first IDAT, and a PLTE that is out of place, repeated or invalid is an error there. In an
  image that is not indexed it is misplaced after the IDAT chunks (`q.allowMisplacedAncillary`
  drops it), repeated (`q.allowDuplicateAncillary` drops it) and, when the image is a
  truecolour one, misplaced after a tRNS or bKGD chunk (Table 7: those come after PLTE). libpng
  drops the PLTE only after a tRNS or bKGD that it accepted, judged here by
  `Png.Decoder.Palette.trns` (`keep`) and `Png.Decoder.Palette.bkgd`
  (`png_handle_PLTE`, `pngrutil.c:1022-1024`; a chunk that failed is not recorded as seen,
  `pngrutil.c:3219-3222`). With `q.allowMisplacedAncillary` off, the order is checked by chunk
  type even when the earlier tRNS or bKGD payload is invalid.
* **IDAT** (`png-3.md §11.2.3`) comes after IHDR, and after a PLTE in an indexed image, in one
  consecutive run of at least one chunk. A chunk of another type ends the run, and an IDAT after
  that is an error, or with `q.ignoreLateIdat` is dropped. The progressive reader reports a benign
  error (`png_push_read_chunk`, `pngpread.c:228-229`) and requires the compressed stream to have
  ended before handling an intervening chunk (`pngpread.c:420-427`); the payload of the late IDAT
  is then skipped, as the loop of `png_process_IDAT_data` runs only while the stream has not ended
  (`pngpread.c:508-516`), and its CRC is still checked (`pngpread.c:486-493`). A wrong CRC in an
  IDAT is an error.
* **IEND** (`png-3.md §11.2.4`) comes last and once, after an IDAT, with no data, or with
  `q.ignoreIendData` with data (`png_handle_IEND`, `pngrutil.c:1091-1105`). A wrong CRC is an
  error, or with `q.ignoreIendCrc` it is not (`pngrutil.c:1101`).
* **Known ancillary chunks** are placed by `placement`, from Table 7 of `png-3.md §5.6`.
  A misplaced chunk is an error, or with `q.allowMisplacedAncillary` dropped (`png_handle_chunk`,
  `pngrutil.c:3147-3152`, `pngrutil.c:3207-3216`). That quirk also permits eXIf after IDAT, where
  libpng allows it (`pngrutil.c:3066`: its row has no `pos_before`). A repeat of one that may occur
  once is an error, or with `q.allowDuplicateAncillary` dropped (`pngrutil.c:3157-3161`). The
  tRNS, bKGD and hIST chunks come after the PLTE chunk: `png-3.md §11.3.4.2` has an hIST only
  where a PLTE appears, and an indexed image has a PLTE, so for it a tRNS or bKGD before the PLTE
  is misplaced too (`pngrutil.c:1738-1743`, `pngrutil.c:1791-1796`); in the other colour types
  tRNS and bKGD may appear without a PLTE.
* **Unknown chunks.** `png-3.md §13.1` permits treating features the decoder leaves unsupported as
  unknown and requires rejection of unknown critical chunks. `effective` retains unknown ancillary
  chunks subject to the IHDR, IEND and CRC rules above. This includes APNG chunks acTL, fcTL and
  fdAT. Libpng has no handlers for them (`pngrutil.c:2980-2982`) and dispatches them through
  `png_handle_unknown` before checking placement or multiplicity (`pngrutil.c:3132-3136`).
* **The CRC** of an ancillary chunk: a wrong one is an error, or with `q.ignoreAncillaryCrc` the
  chunk is dropped as if absent (`png-3.md §13.1`: a CRC mismatch in an ancillary chunk may be
  ignored). libpng's CRC check returns the mismatch after a warning for an ancillary chunk with the
  default flags (`png_crc_finish`, `pngrutil.c:342-354`) and the handler then drops the chunk (for
  example, `png_handle_bKGD`, `pngrutil.c:1816-1817`). A later copy is
  no repeat and a PLTE after it is in place. The PLTE of a truecolour image with a wrong CRC is
  used with `q.useBadCrcPlteInRgb` (`pngrutil.c:1048-1051`) and an error without;
  the PLTE of an indexed image, IHDR and IDAT are an error (`png-3.md §13.1`: a CRC mismatch may
  be regarded as fatal).

## Choices

* For a known ancillary chunk, an unignored CRC mismatch is fatal. The sequence checks placement
  before duplicates, as libpng does (`pngrutil.c:3147-3161`), and uses the payload only after
  those checks and CRC validation.
* The sequence retains tRNS chunks that pass the sequence and CRC checks. The image decoder
  applies `Png.Decoder.Palette.trns` to their payloads. The sequence drops a bKGD when
  `Png.Decoder.Palette.bkgd` returns `false`. With duplicate recovery enabled, only accepted
  tRNS and bKGD payloads occupy a slot, following libpng's seen set, which records only chunks that
  were handled (`pngrutil.c:3204-3222`). The seen set is a model of that for these two rows only:
  for the other ancillary rows a slot is taken by any chunk that passes placement and CRC, whereas
  libpng checks the minimum length first (`pngrutil.c:3060`, `pngrutil.c:3163-3164`), so an empty
  gAMA occupies the slot here and not there. For an indexed bKGD, `Png.Decoder.Palette.bkgd` tests
  only the length, as its contract requires, whereas libpng's handler rejects an index beyond the
  palette before recording the chunk (`pngrutil.c:1824-1834`, `pngrutil.c:3219-3222`); with a
  one-entry palette this model keeps index 1 and drops a later index 0 as a duplicate.
  With duplicate recovery disabled, the single-chunk limit counts occurrences by type.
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
to the table, but `step` never consults them: this decoder reads static images, so those chunks are
unknown to it and `png-3.md §13.1` has it keep an unknown ancillary chunk (`isApng`). -/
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

/-- Whether the type is one of the APNG chunks acTL, fcTL and fdAT, which a decoder of static
images treats as unknown, with no placement or multiplicity check (`png-3.md §13.1`; libpng does
the same, `pngrutil.c:2980-2982`, `pngrutil.c:3132-3136`). They are not placed by `placement` in
`step`. -/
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
  /-- The rows of `placement`, by index, that count toward the multiplicity limit. -/
  seen : UInt64 := 0
  /-- An earlier tRNS or bKGD passed the placement, multiplicity and CRC checks. -/
  sawTrnsBkgd : Bool := false
  /-- A tRNS or bKGD chunk is in the result that `Png.Decoder.Palette.trns` or
  `Png.Decoder.Palette.bkgd` accepted. -/
  acceptedTrnsBkgd : Bool := false

/-- What reading one chunk does: the state after it and whether the chunk is in the result, or
`none` when the datastream is rejected. -/
abbrev Step := Option (State × Bool)

/-- The chunk is dropped, with the state unchanged, as if it were absent; with a wrong CRC and
`q.ignoreAncillaryCrc` off it is an error (`png-3.md §13.1`). With the quirk, libpng warns and
returns the mismatch (`pngrutil.c:342-354`). -/
def dropChunk (q : Quirks) (st : State) (c : Chunk) : Step :=
  if !c.crcOk && !q.ignoreAncillaryCrc then none else some (st, false)

/-- The state with row `i` marked as seen when the chunk counts toward the multiplicity limit. -/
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
      some ({ keepRow st i (ok || !q.allowDuplicateAncillary) with
        sawTrnsBkgd := true, acceptedTrnsBkgd := st.acceptedTrnsBkgd || ok }, true)
    else if c.type == bkgdType then
      let ok := Png.Decoder.Palette.bkgd q h c.data
      some ({ keepRow st i (ok || !q.allowDuplicateAncillary) with
        sawTrnsBkgd := true, acceptedTrnsBkgd := st.acceptedTrnsBkgd || ok }, ok)
    else some (keepRow st i true, true)

/-- The result of reading an unknown ancillary chunk, subject to the CRC policy
(`png-3.md §13.1`). -/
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
  let late := if q.allowMisplacedAncillary then st.acceptedTrnsBkgd else st.sawTrnsBkgd
  if st.palette.isSome then soft q.allowDuplicateAncillary
  else if st.hasIdat then soft q.allowMisplacedAncillary
  else
    match Png.Decoder.Palette.plte q h c.data with
    | .drop => dropChunk q st c
    | .reject =>
      -- The placement check can discard an empty optional palette of a truecolour image before
      -- `png_set_PLTE` sees it (`pngrutil.c:1022-1024`, `pngrutil.c:1060-1077`,
      -- `pngset.c:777-785`); in a greyscale image the test of `pngrutil.c:1005-1006` comes first.
      if c.data.isEmpty && late && (h.colorType == 2 || h.colorType == 6) &&
          q.allowMisplacedAncillary then dropChunk q st c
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
        -- before IHDR: only unknown ancillary chunks, a type outside Table 7 or an APNG chunk
        -- (`q.allowUnknownBeforeIhdr`; libpng, `pngrutil.c:3132-3144`, also rejects oFFs, pCAL
        -- and sCAL here, which this model treats as unknown)
        if q.allowUnknownBeforeIhdr && !isCritical c.type &&
            (isApng c.type || (placementRow c.type).isNone) then
          readUnknown q st c
        else none
      | some h =>
        if c.type == idatType then readIdat q st c
        else if c.type == plteType then readPlte q st h c
        -- acTL, fcTL and fdAT are unknown to a decoder of static images: kept at any place
        -- (`png-3.md §13.1`)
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
