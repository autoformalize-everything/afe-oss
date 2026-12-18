import Mathlib.Data.List.Basic
import Png.Spec.Chunk
import Png.Spec.Header
import Png.Spec.Palette
import Png.Spec.Quirks

/-!
# PNG: chunk ordering, multiplicity and the CRC policy

The rules that apply to the *list* of chunks `Png.Spec.Chunk.parse` returns, as one function:
`effective q cs` is the chunks that take part in decoding, in order, or `none` when the
datastream is rejected. It follows `png-3.md §5.6` (Table 7, the `placements` below),
`png-3.md §11.2.1`-`png-3.md §11.2.4` and `png-3.md §13.1` (a wrong CRC, a repeated gAMA and a
missing PLTE before the first IDAT of an indexed image are errors), and, for every departure of
libpng from them, the progressive reader's `png_push_read_chunk` (`pngpread.c:181-288`) and
`png_handle_chunk` (`pngrutil.c:3116-3228`), `Png.Spec.Quirks` saying which one is on.

## The result

The result ends with IEND and has an IHDR, the first chunk that is not an unknown ancillary one
(under `Quirks.strict` there is none before it, so it starts with IHDR; under
`allowUnknownBeforeIhdr` such chunks stay where they were, in front of it, and a consumer finds
the IHDR by its type). Its IDAT chunks are consecutive and there is at least one. A chunk the
rules drop is absent. Every other chunk stays, even one the decoder will later drop or reject
for its content (an invalid PLTE or tRNS): only the position, multiplicity and CRC rules, and
the two chunks whose acceptance libpng's rules depend on (tRNS and bKGD, below), look at content.

## The rules, in the order each chunk meets them

1. **Name.** An unknown chunk (a name the table does not list: also the APNG chunks acTL, fcTL
   and fdAT, which v1 treats as unknown, `docs/PLAN.md`; libpng too, `pngrutil.c:2980-2982`) is
   kept at any position if ancillary and rejects the datastream if critical, the first letter
   upper case (`png-3.md §13.5`; libpng: `png_handle_unknown`, `pngrutil.c:2964-2965`). Before
   IHDR it is kept only with `allowUnknownBeforeIhdr` (`pngrutil.c:3132-3144`).
2. **IHDR first.** Any known chunk but IHDR before it rejects (`png-3.md §11.2.1`, "missing IHDR",
   `pngrutil.c:3142-3144`; for IDAT "Missing IHDR before IDAT", `pngpread.c:212-213`). A second
   IHDR rejects, and so does one `Header.parse` refuses.
3. **CRC** (`png-3.md §13.1`; where it stands among the checks of a chunk is the `CheckOrder`'s,
   below): a chunk with `crcOk = false` is rejected, except that an ancillary
   chunk is dropped with `ignoreAncillaryCrc`, an IEND kept with `ignoreIendCrc`, and a PLTE in
   a colour type 2 or 6 image kept with `useBadCrcPlteInRgb` (`png_crc_finish_critical`,
   `pngrutil.c:311-357`; the PLTE and IEND handlers ask for ancillary handling,
   `pngrutil.c:1048-1051`, `pngrutil.c:1101`). IHDR, IDAT and the PLTE of an indexed image are
   always rejected. A PLTE in a colour type 0 or 4 image is ignored by libpng whatever its
   CRC (`pngrutil.c:1005-1006`), so it is handled like an ancillary chunk.
4. **Position and multiplicity** (`png-3.md §5.6`, Table 7): out of place or repeated rejects,
   or, with `allowMisplacedAncillary` / `allowDuplicateAncillary`, the later chunk is dropped
   (`pngrutil.c:3147-3161`, `pngrutil.c:3207-3216`; an ancillary chunk only, and the PLTE of
   an image that is not indexed, which libpng treats as one, `pngrutil.c:999-1003`,
   `pngrutil.c:1068-1077`). IDAT and PLTE misplaced or repeated in an indexed image reject in
   every mode.
5. **IDAT** is a run of consecutive chunks; an IDAT after any other chunk that followed the run
   rejects, or is dropped with `ignoreLateIdat` (`pngpread.c:205-229`). The chunk that ends the run
   counts even when it is itself dropped, as libpng marks every non-IDAT chunk after an IDAT
   before it handles it (`pngpread.c:232-238`).
6. **IEND** with data rejects, unless `ignoreIendData` (`pngrutil.c:1091-1105`). It is the last
   chunk of the list, and an IDAT chunk must precede it (`png-3.md §11.2.3`, `png-3.md §11.2.4`).

## The order of the checks of one chunk

A chunk can fail two checks at once, and the standard does not say which one decides: a wrong
CRC and a place, a repeat or a content that is wrong too, or a PLTE of a truecolour image that is
invalid and after a tRNS or bKGD. The outcome can differ (the chunk is dropped under one quirk and
rejected without the other), so `effective` takes a `CheckOrder`, the decoder's choice, and
allows each one:

* `crcFirst`: the CRC rule before the position, the multiplicity and the content of an ancillary
  chunk and of a PLTE. Off, the CRC is looked at last, and a chunk dropped for its place, repeat or
  content (`dropChunk`) is still an error when its CRC is wrong and `ignoreAncillaryCrc` is off.
  IHDR, IDAT, IEND and unknown chunks have nothing else to fail first, so their CRC is checked
  first in every order.
* `plteContentFirst`: for the PLTE of a colour type 2 or 6 image, whether `Palette.plte`
  judges what it holds before the rule "after tRNS or bKGD". In either order an empty PLTE is
  judged last: libpng's length check accepts 0 bytes, and only `png_set_PLTE` rejects it
  (`pngset.c:777-785`), after the placement check.

`CheckOrder.libpng` is libpng's order: the position and the repeat first (`png_handle_chunk`,
`pngrutil.c:3147-3161`), then the handler, which checks the length of a PLTE
(`pngrutil.c:1008-1009`) before the tRNS and bKGD test (`pngrutil.c:1022-1024`) and the CRC last
(`png_crc_finish`, `pngrutil.c:3214`, and `pngrutil.c:1049-1051`, `pngrutil.c:1076` for PLTE).
`docs/DEVIATIONS.md` records it. Every other pair of checks is in the same order in the standard's
reading here and in libpng, so it is not a parameter.

## Choices

* **By name and as accepted.** The standard judges positions by chunk name, whatever the
  chunk holds, and so does every rule here under `Quirks.strict`. libpng records a chunk as seen
  only when its handler accepted it, `handled >= handled_saved` (`pngrutil.c:3219-3222`;
  `pngpriv.h:1788-1791`), so a first chunk it dropped as invalid blocks neither a later copy nor
  a PLTE after it. The state keeps both sets (`State.seen` by name, `State.accepted` as
  libpng's handlers do) and a rule looks at the one that its quirk says, `allowMisplacedAncillary`
  and `allowDuplicateAncillary` meaning libpng's, accepted.
* **What "accepted" is.** Only PLTE, tRNS and bKGD are judged by content, by the functions of
  `Png.Spec.Palette` (`plte`, `trns` with the accepted palette, `bkgd`); any other chunk is
  accepted when its CRC passes: v1 does not interpret it, so the length checks of its handler
  are the decoder's. A tRNS that is not accepted stays in the list (`libpng/spec/decode` drops
  or rejects it), and a bKGD that is not accepted is dropped, wherever it is, as its colour is
  not in the outcome.
* **PLTE after tRNS or bKGD** (colour type 2 and 6 only): rejected by name; with
  `allowMisplacedAncillary` dropped when libpng accepted the tRNS or bKGD, kept otherwise
  (`png_has_chunk`, `pngrutil.c:1022-1024`).
* **PLTE of an indexed image** that `Palette.plte` rejects rejects the datastream here, since
  the image cannot be decoded without it and libpng stops at once (`pngrutil.c:1068-1071`): the
  palette is what tRNS is measured against.
* **eXIf** has no `pos_before` in libpng (`pngrutil.c:3066`), so under `allowMisplacedAncillary`
  it is read after the IDAT chunks too; Table 7 says before IDAT.
* **Not Table 7.** libpng also reads oFFs, pCAL and sCAL, with a position rule of their own
  (`pngrutil.c:3083-3086`); the standard does not list them, so here they are unknown chunks
  and kept anywhere.
* **Representation.** A single pass over the list with a `State`, structural recursion on the
  list. The placement table is data (`placements`); the handful of rules that are about
  PLTE, tRNS and bKGD are in `step`.
-/

namespace Png.Spec.Sequence

open Png.Spec Png.Spec.Chunk Png.Spec.Palette

/-- The order of the checks of one chunk where the standard leaves it open (the module doc,
"The order of the checks of one chunk"). -/
structure CheckOrder where
  /-- The CRC rule before the position, the multiplicity and the content of an ancillary chunk
  and of a PLTE. -/
  crcFirst : Bool
  /-- For the PLTE of a colour type 2 or 6 image: what it holds before "after tRNS or bKGD". -/
  plteContentFirst : Bool
  deriving DecidableEq, Repr

/-- libpng's order: the CRC last, and the length of a PLTE before "after tRNS or bKGD"
(`pngrutil.c:3147-3161`, `pngrutil.c:1008-1024`, `pngrutil.c:3214`). -/
def CheckOrder.libpng : CheckOrder := { crcFirst := false, plteContentFirst := true }

/-- Every `CheckOrder`. -/
def CheckOrder.all : List CheckOrder :=
  [ { crcFirst := true, plteContentFirst := true }, { crcFirst := true, plteContentFirst := false },
    { crcFirst := false, plteContentFirst := true },
    { crcFirst := false, plteContentFirst := false } ]

/-- Where a chunk type may stand (`png-3.md §5.6`, Table 7). -/
inductive Place where
  /-- Shall be first: IHDR. -/
  | first
  /-- Shall be last: IEND. -/
  | last
  /-- Consecutive with the others of its type, at least one: IDAT. -/
  | idat
  /-- Before the first IDAT. -/
  | beforeIdat
  /-- Before PLTE and IDAT. -/
  | beforePlte
  /-- After PLTE, before IDAT. -/
  | afterPlte
  /-- No constraint. -/
  | anywhere
  deriving DecidableEq, Repr

/-- One row of Table 7: a chunk type, where the standard describes it, whether several may occur
and where they may stand. -/
structure Row where
  /-- The chunk type: four bytes. -/
  type : List UInt8
  /-- The section of `png-3.md` that gives the chunk. -/
  ref : String
  /-- Whether the chunk may occur more than once (the "Multiple allowed" column). -/
  multiple : Bool
  /-- The ordering constraint. -/
  place : Place
  /-- Whether libpng reads the chunk after the IDAT chunks too, under
  `Quirks.allowMisplacedAncillary` (eXIf, `pngrutil.c:3066`). -/
  lateInLibpng : Bool := false

/-- The four bytes of a chunk type written as text. -/
def name (s : String) : List UInt8 := s.toUTF8.toList

/-- The placement table (`png-3.md §5.6`, Table 7), one row per chunk type, with the section of
the standard that defines the chunk. The APNG chunks acTL, fcTL and fdAT, which the table also
lists, are absent: v1 treats them as unknown chunks (`docs/PLAN.md`). -/
def placements : List Row :=
  [ { type := name "IHDR", ref := "png-3.md §11.2.1", multiple := false, place := .first },
    { type := name "PLTE", ref := "png-3.md §11.2.2", multiple := false, place := .beforeIdat },
    { type := name "IDAT", ref := "png-3.md §11.2.3", multiple := true, place := .idat },
    { type := name "IEND", ref := "png-3.md §11.2.4", multiple := false, place := .last },
    { type := name "cHRM", ref := "png-3.md §11.3.2.1", multiple := false, place := .beforePlte },
    { type := name "cICP", ref := "png-3.md §11.3.2.6", multiple := false, place := .beforePlte },
    { type := name "gAMA", ref := "png-3.md §11.3.2.2", multiple := false, place := .beforePlte },
    { type := name "iCCP", ref := "png-3.md §11.3.2.3", multiple := false, place := .beforePlte },
    { type := name "mDCV", ref := "png-3.md §11.3.2.7", multiple := false, place := .beforePlte },
    { type := name "cLLI", ref := "png-3.md §11.3.2.8", multiple := false, place := .beforePlte },
    { type := name "sBIT", ref := "png-3.md §11.3.2.4", multiple := false, place := .beforePlte },
    { type := name "sRGB", ref := "png-3.md §11.3.2.5", multiple := false, place := .beforePlte },
    { type := name "bKGD", ref := "png-3.md §11.3.4.1", multiple := false, place := .afterPlte },
    { type := name "hIST", ref := "png-3.md §11.3.4.2", multiple := false, place := .afterPlte },
    { type := name "tRNS", ref := "png-3.md §11.3.1.1", multiple := false, place := .afterPlte },
    { type := name "eXIf", ref := "png-3.md §11.3.4.5", multiple := false, place := .beforeIdat,
      lateInLibpng := true },
    { type := name "pHYs", ref := "png-3.md §11.3.4.3", multiple := false, place := .beforeIdat },
    { type := name "sPLT", ref := "png-3.md §11.3.4.4", multiple := true, place := .beforeIdat },
    { type := name "tIME", ref := "png-3.md §11.3.5.1", multiple := false, place := .anywhere },
    { type := name "iTXt", ref := "png-3.md §11.3.3.4", multiple := true, place := .anywhere },
    { type := name "tEXt", ref := "png-3.md §11.3.3.2", multiple := true, place := .anywhere },
    { type := name "zTXt", ref := "png-3.md §11.3.3.3", multiple := true, place := .anywhere } ]

/-- The row of a chunk type, or `none` for an unknown chunk. -/
def row? (type : List UInt8) : Option Row :=
  placements.find? fun r => r.type == type

/-- Whether a chunk type is ancillary: bit 5 of its first byte is 1, a lower-case first letter
(`png-3.md §5.4`, `png-3.md §13.5`). -/
def isAncillary (type : List UInt8) : Bool :=
  match type with
  | b :: _ => b &&& 0x20 != 0
  | [] => false

/-- How far the IDAT chunks of the datastream have got. -/
inductive Phase where
  /-- No IDAT chunk yet. -/
  | before
  /-- The IDAT chunks, in a run: nothing but IDAT since the first. -/
  | run
  /-- Another chunk has followed the IDAT chunks. -/
  | after
  deriving DecidableEq, Repr

/-- What the rules remember of the chunks so far. -/
structure State where
  /-- The header, once the IHDR chunk is read. -/
  header : Option Header
  /-- The types of the chunks that were not dropped, by name (the standard's view). -/
  seen : List (List UInt8)
  /-- The types of the chunks libpng's handlers accepted: those of `seen` that PLTE, tRNS and
  bKGD judge by content (`pngrutil.c:3219-3222`). -/
  accepted : List (List UInt8)
  /-- The entries of the accepted PLTE, if there is one. -/
  palette : Option (List Rgb)
  /-- The IDAT run. -/
  phase : Phase

/-- The state before the first chunk. -/
def State.init : State :=
  { header := none, seen := [], accepted := [], palette := none, phase := .before }

/-- Whether a PLTE came before: by name, or, with `allowMisplacedAncillary`, one that libpng
accepted (`PNG_HAVE_PLTE`, set only by a valid PLTE, `pngrutil.c:1061`). -/
def State.hasPlte (q : Quirks) (s : State) : Bool :=
  if q.allowMisplacedAncillary then s.accepted.contains (name "PLTE")
  else s.seen.contains (name "PLTE")

/-- The outcome of a chunk: the datastream is rejected (`none`), or the chunk is dropped
(`some (s, none)`) or kept (`some (s, some c)`), with the state after it. -/
abbrev Step := Option (State × Option Chunk)

/-- The chunk `c` is dropped for its place, repeat or content: the state is unchanged, unless its
CRC is wrong and `ignoreAncillaryCrc` is off, which rejects (`png-3.md §13.1`; libpng's handler
calls `png_crc_finish` on that path too, `pngrutil.c:3214`). -/
def dropChunk (q : Quirks) (s : State) (c : Chunk) : Step :=
  if !c.crcOk && !q.ignoreAncillaryCrc then none else some (s, none)

/-- The CRC rule of a chunk (`png-3.md §13.1`): `none` when the datastream is rejected, `some
true` when the chunk goes on, `some false` when it is dropped. `colorType` is the colour type of
the image, known once the IHDR is read. An unknown critical chunk with a wrong CRC rejects: in
the default configuration (`PNG_READ_UNKNOWN_CHUNKS_SUPPORTED`,
`scripts/pnglibconf.h.prebuilt:86`) `png_handle_unknown` does not cache it and calls
`png_crc_finish` (`pngrutil.c:2886-2887`), which handles the CRC as critical
(`pngrutil.c:359-362`), so the error is `png_chunk_error` (`pngrutil.c:345-351`). -/
def crcRule (q : Quirks) (colorType : Option Nat) (c : Chunk) : Option Bool :=
  if c.crcOk then some true
  else if c.type = name "IHDR" ∨ c.type = IDAT then none
  else if c.type = IEND then (if q.ignoreIendCrc then some true else none)
  else if c.type = name "PLTE" then
    match colorType with
    | some 2 | some 6 => if q.useBadCrcPlteInRgb then some true else none
    | some 3 => none
    | _ => if q.ignoreAncillaryCrc then some false else none
  else if isAncillary c.type && q.ignoreAncillaryCrc then some false else none

/-- Whether a chunk of row `r` is out of place in state `s`, with the header `h` of the image. -/
def misplaced (q : Quirks) (s : State) (h : Header) (r : Row) : Bool :=
  let place := if q.allowMisplacedAncillary && r.lateInLibpng then Place.anywhere else r.place
  match place with
  | .first | .last | .idat => false
  | .beforeIdat => s.phase != .before
  | .beforePlte => s.phase != .before || s.hasPlte q
  | .afterPlte =>
    s.phase != .before ||
      ((r.type == name "hIST" || h.colorType == 3) && !s.hasPlte q)
  | .anywhere => false

/-- The PLTE chunk `c` in an image of header `h` (`png-3.md §11.2.2`; libpng:
`png_handle_PLTE`, `pngrutil.c:988-1082`), in the order `o`. With `o.crcFirst` the CRC rule has
passed; otherwise a wrong CRC is looked at last: a PLTE dropped for its place, repeat or content
goes by `dropChunk`, and one that would be kept is rejected unless `useBadCrcPlteInRgb` lets it
through in a colour type 2 or 6 image (`pngrutil.c:1049-1051`, `pngrutil.c:1076`). -/
def plteStep (o : CheckOrder) (q : Quirks) (s : State) (h : Header) (c : Chunk) : Step :=
  let nm := name "PLTE"
  let disp := Palette.plte q h c.data
  let indexed := h.colorType == 3
  let keep (pal : List Rgb) : Step :=
    if !c.crcOk && (indexed || !q.useBadCrcPlteInRgb) then none
    else some ({ s with seen := nm :: s.seen, accepted := nm :: s.accepted,
                        palette := some pal }, some c)
  -- an indexed image: every error is fatal
  if indexed then
    if s.seen.contains nm || s.phase != .before then none
    else match disp with
      | .keep pal => keep pal
      | _ => none
  else
    -- with `o.crcFirst` the CRC rule has let the chunk through, so it is dropped as it is
    let dropped : Step := if o.crcFirst then some (s, none) else dropChunk q s c
    -- after a tRNS or bKGD, by name; libpng only notices one it accepted
    let late : Bool := (h.colorType == 2 || h.colorType == 6) &&
      (if q.allowMisplacedAncillary then
        s.accepted.contains (name "tRNS") || s.accepted.contains (name "bKGD")
      else s.seen.contains (name "tRNS") || s.seen.contains (name "bKGD"))
    let afterLate : Step := if q.allowMisplacedAncillary then dropped else none
    -- a repeat: only a PLTE that was kept is in `seen`, so this is libpng's "duplicate"
    if s.seen.contains nm then
      if q.allowDuplicateAncillary then dropped else none
    else if s.phase != .before then
      if q.allowMisplacedAncillary then dropped else none
    else if late && (!o.plteContentFirst || c.data.isEmpty) then afterLate
    else
      -- the content: a PLTE `Palette.plte` does not keep is dropped or rejected
      match disp with
      | .keep pal => if late then afterLate else keep pal
      | .drop => dropped
      | .reject => none

/-- The known chunk `c` of an image of header `h` that is not IHDR, IDAT, IEND or PLTE: its
position and multiplicity (`png-3.md §5.6`), its CRC (`png-3.md §13.1`) if the CRC rule has not
already passed it (`CheckOrder.crcFirst`), and for tRNS and bKGD whether libpng accepts it. -/
def ancillaryStep (q : Quirks) (s : State) (h : Header) (c : Chunk) : Step :=
  match row? c.type with
  | none => some (s, some c)
  | some r =>
    let counts : Bool :=
      if r.type == name "tRNS" then
        match Palette.trns q h (s.palette.getD []) c.data with
        | .keep _ => true
        | _ => false
      else if r.type == name "bKGD" then Palette.bkgd q h c.data
      else true
    let kept : Step :=
      some ({ s with seen := r.type :: s.seen,
                     accepted := if counts then r.type :: s.accepted else s.accepted },
        if r.type == name "bKGD" && !counts then none else some c)
    let crcThenKept : Step :=
      if c.crcOk then kept else if q.ignoreAncillaryCrc then some (s, none) else none
    if misplaced q s h r then (if q.allowMisplacedAncillary then dropChunk q s c else none)
    else if !r.multiple && s.seen.contains r.type then
      if !q.allowDuplicateAncillary then none
      else if s.accepted.contains r.type then dropChunk q s c
      else crcThenKept
    else crcThenKept

/-- One chunk of the list, in state `s` with the IHDR read, in the order `o`: what the rules do with
it. The IDAT run is updated first, for every chunk, as libpng does (`pngpread.c:232-238`). The
CRC rule comes first for IHDR, IDAT, IEND and unknown chunks, and for the others with
`o.crcFirst`; otherwise `plteStep` and `ancillaryStep` look at the CRC last. -/
def stepWithHeader (o : CheckOrder) (q : Quirks) (s : State) (h : Header) (c : Chunk) : Step :=
  let s := if c.type != IDAT && s.phase == .run then { s with phase := .after } else s
  let crcFirst : Bool := o.crcFirst || c.type == IDAT || c.type == IEND ||
    c.type == name "IHDR" || (row? c.type).isNone
  match (if crcFirst then crcRule q (some h.colorType) c else some true) with
  | none => none
  | some false => some (s, none)
  | some true =>
    if c.type = IDAT then
      match s.phase with
      | .before =>
        if h.colorType == 3 && s.palette.isNone then none
        else some ({ s with phase := .run }, some c)
      | .run => some (s, some c)
      | .after => if q.ignoreLateIdat then some (s, none) else none
    else if c.type = IEND then
      if s.phase == .before || (!c.data.isEmpty && !q.ignoreIendData) then none
      else some (s, some c)
    else if c.type = name "IHDR" then none
    else if c.type = name "PLTE" then plteStep o q s h c
    else if (row? c.type).isNone && !isAncillary c.type then none
    else ancillaryStep q s h c

/-- One chunk of the list, in state `s`, in the order `o`: before the IHDR only an unknown
ancillary chunk may come (`allowUnknownBeforeIhdr`), and the IHDR itself must have a valid
header. -/
def step (o : CheckOrder) (q : Quirks) (s : State) (c : Chunk) : Step :=
  match s.header with
  | some h => stepWithHeader o q s h c
  | none =>
    if c.type = name "IHDR" then
      if !c.crcOk then none
      else match Header.parse c.data with
        | some h => some ({ s with header := some h }, some c)
        | none => none
    else if (row? c.type).isNone && isAncillary c.type && q.allowUnknownBeforeIhdr then
      match crcRule q none c with
      | none => none
      | some false => some (s, none)
      | some true => some (s, some c)
    else none

/-- The chunks of `cs` from state `s` on that take part in decoding, in the order `o`; the
datastream is rejected (`none`) unless the list ends with its IEND chunk. -/
def go (o : CheckOrder) (q : Quirks) (s : State) : List Chunk → Option (List Chunk)
  | [] => none
  | c :: rest =>
    match step o q s c with
    | none => none
    | some (s', out) =>
      if c.type = IEND then
        (if rest.isEmpty then some out.toList else none)
      else (go o q s' rest).map (out.toList ++ ·)

/-- The chunks that take part in decoding, in order, of the chunks `cs` of a datastream
(`Png.Spec.Chunk.parse`), or `none` when the datastream is rejected: the rules of the module
doc, for the quirks `q`, with the checks of one chunk in the order `o`. The result ends with IEND
and has an IHDR, the first chunk that is not an unknown ancillary one; its IDAT chunks are
consecutive, at least one; at most one PLTE is kept, before them, and one for every indexed
image. -/
def effective (o : CheckOrder) (q : Quirks) (cs : List Chunk) : Option (List Chunk) :=
  go o q State.init cs

end Png.Spec.Sequence
