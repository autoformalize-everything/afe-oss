import Png.Oracle.PlteTrns

/-!
# The chunk dispatcher: `png_handle_chunk`, the table of chunks, IEND and the unknown chunks

How libpng 1.6.59 (default `pnglibconf.h`, `scripts/pnglibconf.h.prebuilt`) hands a chunk to its
handler. The progressive reader (`png_process_data`, `pngpread.c`) calls `png_handle_chunk` from
`png_push_read_chunk` for every chunk but the IDAT chunks (the first one, whose header it reads
itself, and the ones after it): IHDR (`pngpread.c:245-246`), IEND (`pngpread.c:251-252`) and every
other chunk (`pngpread.c:283-284`). The sequential reader (`png_read_info`) calls the same
function.

It mirrors:

* the table `read_chunks` (`pngrutil.c:2995-3092`), with the values of the `CD...` macros, as
  `chunkTable` (in the order of `PNG_KNOWN_CHUNKS`, `pngpriv.h:965-990`, so that an index is a
  `PNG_INDEX_...`), and the record of one entry as `ChunkInfo`;
* `png_chunk_index_from_name` (`pngrutil.c:3095-3113`) as `chunkIndexFromName`, `none` for
  `PNG_INDEX_unknown`, and `chunkInfo`, the entry of a name;
* the macro `png_chunk_max` (`pngpriv.h:1126-1135`) as `chunkMax`;
* `png_handle_chunk` (`pngrutil.c:3115-3226`) as `handleChunk`;
* `png_handle_IEND` (`pngrutil.c:1091-1105`) as `handleIEND`;
* `png_handle_unknown` (`pngrutil.c:2769-2969`) as `handleUnknown`, for the configuration the
  reference application runs in (below);
* what the handlers of the other known ancillary chunks do to the state the oracle keeps, as
  `handleSkipped` (below).

`handleIHDR` (`libpng/oracle/ihdr`) and `handlePLTE`, `handletRNS` and `handlebKGD`
(`libpng/oracle/plte-trns`) are in their own modules and `handleChunk` calls them.

## The handlers that are `handleSkipped`

Every supported chunk but IHDR, PLTE, tRNS, bKGD and IEND: gAMA, sBIT, cHRM, sRGB, iCCP, sPLT,
cICP, cLLI, mDCV, eXIf, hIST, pHYs, oFFs, pCAL, sCAL, tIME, tEXt, zTXt and iTXt (the 19 chunks of
`PNG_KNOWN_CHUNKS` that have a handler in this build and no effect on the decoded image:
`docs/PLAN.md` "Scope of v1" leaves the content of ancillary chunks out). The table marks as
unsupported IDAT (`pngrutil.c:1089`, which `png_push_read_chunk` handles itself) and the three
APNG chunks acTL, fcTL and fdAT (`pngrutil.c:2980-2982`); those go to `handleUnknown`. Every
other `png_handle_...` is the real handler, because the prebuilt `pnglibconf.h` defines every
`PNG_READ_..._SUPPORTED` (`scripts/pnglibconf.h.prebuilt:89-109`).

What `handleSkipped` does is what all of those handlers have in common when the chunk is good:
the chunk's data and its CRC are read through the CRC (`png_crc_read` and `png_crc_finish`; here
`crcFinish length`, which reads the whole chunk), and a CRC error (`png_crc_finish` returned
non-zero) is the result `HandleResult.error`, as in every one of those handlers, for instance
`pngrutil.c:1118-1119` (gAMA); otherwise it is `HandleResult.ok`, which counts the chunk as seen.

What libpng's handlers do beyond that, and the oracle does not:

* They read the content and check it: a wrong length (`bad length`, `pngrutil.c:1170-1172` for
  sBIT), a value out of range (`invalid`, `pngrutil.c:1125` for gAMA, `pngrutil.c:1307` for
  sRGB, `pngrutil.c:2072` for hIST), a keyword or an equation that is not valid. Each is a benign
  error: a warning with the default flags, which the fuzzers do not compare
  (`libpng/fuzz/push-vm`), and the handler returns `handled_error`, so that the chunk is **not**
  counted as seen and a second chunk of the same name is not a duplicate. The oracle counts it as
  seen. With `png_set_benign_errors(0)` (`Config.benignErrors`) such a chunk is a hard error in
  libpng and not in the oracle.
* They store the content in the info struct (`png_set_gAMA_fixed`, `png_set_pHYs`, `png_set_text_2`
  and the like) and for gAMA, sRGB, cHRM, iCCP, sBIT, cICP and mDCV they set the colour space the
  gamma and background transforms use. The oracle models a reader that sets no transform and keeps
  none of it.
* tEXt, zTXt, iTXt and sPLT count against `png_struct::user_chunk_cache_max` when it is not 0
  (`pngrutil.c:2394-2410` for tEXt, `pngrutil.c:2465-2478` for zTXt, `pngrutil.c:2581-2594` for
  iTXt, `pngrutil.c:1575-1591` for sPLT). With a count of 1 the chunk is skipped (`png_crc_finish`,
  `handled_error`) without a message. Otherwise the count is decremented, and if that makes it 1
  the chunk is skipped as well, with a message: a benign error `no space in chunk cache` for tEXt,
  zTXt and iTXt, but for sPLT a plain `png_warning` ("No space in chunk cache for sPLT"), which
  stays a warning with `png_set_benign_errors(0)`. `PngStruct.userChunkCacheMax` is kept and not
  changed here, and the oracle never skips a chunk for it. The default is
  `PNG_USER_CHUNK_CACHE_MAX` 1000 (`scripts/pnglibconf.h.prebuilt:221`, `Config.chunkCacheMax`), so
  a file with enough of these chunks would be skipped by libpng and not by the oracle.
* iCCP, zTXt and iTXt inflate their data on the stream `zstream` (`png_inflate_claim`,
  `pngrutil.c:426`; `png_decompress_chunk`, `pngrutil.c:687`), which changes `zowner` and the
  state of the stream; `png_inflate_claim` resets it again for the IDAT data.
* tIME sets `PNG_AFTER_IDAT` if the image data has begun (`pngrutil.c:2358-2359`); the push
  reader has set it for every chunk after the image data before it calls the handler
  (`pngpread.c:232-238`), so nothing changes.
* tEXt, zTXt, iTXt, iCCP, sPLT, eXIf, pCAL and sCAL allocate a buffer (`png_read_buffer`) and
  warn `out of memory` if it fails; the oracle's memory does not fail.

## Unknown chunks (`handleUnknown`)

The reference application calls neither `png_set_read_user_chunk_fn` nor
`png_set_keep_unknown_chunks`, so `png_struct::read_user_chunk_fn` is `NULL`, the chunk list is
empty and `unknown_default` is 0 (`PNG_HANDLE_CHUNK_AS_DEFAULT`, `png.h:2583`), and
`png_push_read_chunk` finds no keep setting (`png_chunk_unknown_handling`, `png.c:966-973`,
`pngpread.c:259`). `png_handle_unknown` then takes the branch of `PNG_SAVE_UNKNOWN_CHUNKS_SUPPORTED`
without a keep setting: `png_crc_finish(png_ptr, length)` (`pngrutil.c:2886-2887`) and
`handled_discarded`; an unknown chunk that is critical then is `unhandled critical chunk`
(`pngrutil.c:2964-2966`). The paths for a user chunk callback (`pngrutil.c:2799-2865`) and for a
keep setting (`pngrutil.c:2868-2884`, the cache of `png_cache_unknown_chunk`, the storing at
`pngrutil.c:2908-2944`) are **not mirrored**: they need the application to call a function that
the reference application does not. `handled_saved` is never returned.

## Choices

* `ChunkInfo` holds the four numbers as `UInt32`, the `PNG_HAVE_...` masks and the lengths, with
  `NoCheck` (`0x801`) and `Limit` (`0x802`) as the sentinels of `max_length`
  (`pngrutil.c:3031-3032`). `supported` is false where the `handler` is `NULL`. The C stores the
  function pointer too: `callHandler` is the switch on the index that stands for it.
* A chunk index is a `Nat`; `PNG_INDEX_unknown` is `none`.
* `errmsg` is an `Option String`, as in the C code; the C `goto MeetsLimit` is a branch.

## Edge cases

* `handleChunk` makes no position or length check for an unknown or unsupported chunk; that is
  `handleUnknown`'s, and it makes none (`pngrutil.c:3132-3137`).
* The chunk is marked as seen (`png_file_add_chunk`, `pngrutil.c:3219-3223`) only when there was
  no error message and the handler returned `saved` or `ok`; a chunk whose handler returned
  `error` (a bad CRC) is not seen, and a following chunk of the same name is not a duplicate.
* A chunk that fails a check of the table: for a critical chunk it is a chunk error at once
  (`pngrutil.c:3209-3210`), for an ancillary one the data is skipped (`png_crc_finish`) and
  then a benign error is raised (`pngrutil.c:3211-3216`); the result is `error` either way (the
  initial value of `handled`).
* IEND's length is not checked by the table (`NoCheck`) and its data is a benign error
  (`pngrutil.c:1098-1099`); its CRC is checked as an ancillary chunk's, whose result is
  ignored (`pngrutil.c:1101`).
-/

namespace Png.Oracle.Dispatch

open Png.Oracle Png.Oracle.State Png.Oracle.Chunk Png.Oracle.Ihdr Png.Oracle.PlteTrns

/-- One entry of `read_chunks` (`pngrutil.c:2995-3092`), as the `CD...` macros give it. -/
structure ChunkInfo where
  /-- Whether the build has a handler: false where `png_handle_cHNK` is defined as `NULL`. -/
  supported : Bool
  /-- `max_length`: the most bytes the chunk may have, `noCheck` or `limit`. -/
  maxLength : UInt32
  /-- `min_length`: the fewest bytes. -/
  minLength : UInt32
  /-- `pos_before`: the `PNG_HAVE_...` bits that must not be set in `mode` yet. -/
  posBefore : UInt32
  /-- `pos_after`: the `PNG_HAVE_...` bits that must all be set in `mode`. -/
  posAfter : UInt32
  /-- `multiple`: whether the chunk may occur more than once. -/
  multiple : Bool
  deriving BEq, Repr

/-- `NoCheck` (`pngrutil.c:3030`): do not check the maximum length. -/
def noCheck : UInt32 := 0x801

/-- `Limit` (`pngrutil.c:3031`): limit to `png_chunk_max` bytes. -/
def limit : UInt32 := 0x802

/-- `LZ77Min` (`pngrutil.c:23`): the shortest zlib stream, 2 bytes of header, 5 of deflate, 4 of
checksum. -/
def lz77Min : UInt32 := 2 + 5 + 4

/-- `LKMin` (`pngrutil.c:3033`): the shortest keyword (1 byte), its separator and compression
method (2 bytes) and zlib stream. -/
def lkMin : UInt32 := 3 + lz77Min

/-- `hCOL` (`pngrutil.c:3044`): the position a chunk before `PLTE` and `IDAT` has. -/
def hCol : UInt32 := Mode.havePlte ||| Mode.haveIdat

/-- An entry of the table, in the order of the `CD...` macros (`pngrutil.c:3050-3086`):
`max_len`, `min`, `before`, `after`, `multiple`; `supported` is true unless said. -/
def cd (maxLength minLength posBefore posAfter : UInt32) (multiple : Bool)
    (supported : Bool := true) : ChunkInfo :=
  { supported, maxLength, minLength, posBefore, posAfter, multiple }

/-- `PNG_U32` (`pngpriv.h:844-845`): the four bytes of a chunk name as a 32-bit integer. -/
def pngU32 (b1 b2 b3 b4 : UInt32) : UInt32 :=
  (b1 <<< 24) ||| (b2 <<< 16) ||| (b3 <<< 8) ||| b4

/-- `read_chunks` (`pngrutil.c:2995-3092`) with the chunk names of `pngpriv.h:886-918`, in the
order of `PNG_KNOWN_CHUNKS` (`pngpriv.h:965-990`): the index of an entry is its `PNG_INDEX_...`.
IDAT, acTL, fcTL and fdAT are unsupported (`pngrutil.c:1089`, `pngrutil.c:2980-2982`), and the
default build defines every other handler (`scripts/pnglibconf.h.prebuilt:89-109`). -/
def chunkTable : Array (UInt32 × ChunkInfo) := #[
  (pngU32 73 72 68 82, cd 13 13 Mode.haveIhdr 0 false),                        -- IHDR
  (pngU32 80 76 84 69, cd noCheck 0 0 Mode.haveIhdr true),                     -- PLTE
  (pngU32 73 68 65 84, cd noCheck 0 Mode.afterIdat Mode.haveIhdr true false),  -- IDAT
  (pngU32 73 69 78 68, cd noCheck 0 0 Mode.afterIdat false),                   -- IEND
  (pngU32 97 99 84 76, cd 8 8 Mode.haveIdat Mode.haveIhdr false false),        -- acTL
  (pngU32 98 75 71 68, cd 6 1 Mode.haveIdat Mode.haveIhdr false),              -- bKGD
  (pngU32 99 72 82 77, cd 32 32 hCol Mode.haveIhdr false),                     -- cHRM
  (pngU32 99 73 67 80, cd 4 4 hCol Mode.haveIhdr false),                       -- cICP
  (pngU32 99 76 76 73, cd 8 8 hCol Mode.haveIhdr false),                       -- cLLI
  (pngU32 101 88 73 102, cd limit 4 0 Mode.haveIhdr false),                    -- eXIf
  (pngU32 102 99 84 76, cd 25 26 0 Mode.haveIhdr true false),                  -- fcTL
  (pngU32 102 100 65 84, cd limit 4 Mode.haveIdat Mode.haveIhdr true false),   -- fdAT
  (pngU32 103 65 77 65, cd 4 4 hCol Mode.haveIhdr false),                      -- gAMA
  (pngU32 104 73 83 84, cd 1024 0 Mode.haveIdat Mode.havePlte false),          -- hIST
  (pngU32 105 67 67 80, cd noCheck lkMin hCol Mode.haveIhdr false),            -- iCCP
  (pngU32 105 84 88 116, cd noCheck 6 0 Mode.haveIhdr true),                   -- iTXt
  (pngU32 109 68 67 86, cd 24 24 hCol Mode.haveIhdr false),                    -- mDCV
  (pngU32 111 70 70 115, cd 9 9 Mode.haveIdat Mode.haveIhdr false),            -- oFFs
  (pngU32 112 67 65 76, cd noCheck 14 Mode.haveIdat Mode.haveIhdr false),      -- pCAL
  (pngU32 112 72 89 115, cd 9 9 Mode.haveIdat Mode.haveIhdr false),            -- pHYs
  (pngU32 115 66 73 84, cd 4 1 hCol Mode.haveIhdr false),                      -- sBIT
  (pngU32 115 67 65 76, cd limit 4 Mode.haveIdat Mode.haveIhdr false),         -- sCAL
  (pngU32 115 80 76 84, cd noCheck 3 Mode.haveIdat Mode.haveIhdr true),        -- sPLT
  (pngU32 115 82 71 66, cd 1 1 hCol Mode.haveIhdr false),                      -- sRGB
  (pngU32 116 69 88 116, cd noCheck 2 0 Mode.haveIhdr true),                   -- tEXt
  (pngU32 116 73 77 69, cd 7 7 0 Mode.haveIhdr false),                         -- tIME
  (pngU32 116 82 78 83, cd 256 0 Mode.haveIdat Mode.haveIhdr false),           -- tRNS
  (pngU32 122 84 88 116, cd limit lkMin 0 Mode.haveIhdr true)]                 -- zTXt

/-- `png_chunk_index_from_name` (`pngrutil.c:3095-3113`): the `PNG_INDEX_...` of a chunk name,
`none` for `PNG_INDEX_unknown`. -/
def chunkIndexFromName (chunkName : UInt32) : Option Nat :=
  chunkTable.findIdx? (·.1 == chunkName)

/-- The entry of `read_chunks` for a chunk name: `none` for a name that is not in
`PNG_KNOWN_CHUNKS`. -/
def chunkInfo (chunkName : UInt32) : Option ChunkInfo :=
  (chunkTable.find? (·.1 == chunkName)).map (·.2)

/-- `png_chunk_max` (`pngpriv.h:1126`): the largest chunk the memory limit lets the reader
allocate; with `PNG_SET_USER_LIMITS_SUPPORTED` that is `user_chunk_malloc_max`. -/
def chunkMax {I : Zlib.Impl} (s : PngStruct I) : UInt64 :=
  s.userChunkMallocMax

/-- `png_handle_IEND` (`pngrutil.c:1091-1105`): `PNG_AFTER_IDAT` and `PNG_HAVE_IEND`, a benign
error if the chunk has data, and the CRC finished as an ancillary chunk's, whose result is not
used. -/
def handleIEND {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  modify fun s => { s with mode := s.mode ||| Mode.afterIdat ||| Mode.haveIend }
  if length != 0 then
    chunkBenignError "invalid"
  let _ ← crcFinishCritical length true
  return HandleResult.ok

/-- `png_handle_unknown` (`pngrutil.c:2769-2969`) with no user chunk callback and no keep setting
(the module doc says why only that path is mirrored): the chunk is skipped with `crcFinish`
(`pngrutil.c:2886-2887`), and `handled_discarded` is an error for a critical chunk
(`pngrutil.c:2964-2966`). -/
def handleUnknown {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  let handled := HandleResult.discarded
  let _ ← crcFinish length
  if handled.toNat < HandleResult.saved.toNat && !chunkAncillary (← get).chunkName then
    chunkError "unhandled critical chunk"
  return handled

/-- What the handler of every other known ancillary chunk does to the state the oracle keeps
(the module doc says which chunks and what libpng's handlers do beyond it): `crcFinish length`,
and `error` if that reported a CRC error, else `ok`. -/
def handleSkipped {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  if (← crcFinish length) then
    return HandleResult.error
  return HandleResult.ok

/-- The `handler` of the entry with this index in `read_chunks` (`pngrutil.c:3089-3091`): IHDR,
PLTE, tRNS, bKGD and IEND have their own, `handleSkipped` stands for every other supported chunk. -/
def callHandler {I : Zlib.Impl} (index : Nat) (length : UInt32) : M I HandleResult :=
  if index == 0 then handleIHDR length
  else if index == 1 then handlePLTE length
  else if index == 3 then handleIEND length
  else if index == indexBKGD then handlebKGD length
  else if index == indexTRNS then handletRNS length
  else handleSkipped length

/-- `png_handle_chunk` (`pngrutil.c:3115-3226`): for the chunk `chunkName` of `length` bytes, whose
header `readChunkHeader` has read. A chunk that is not known or has no handler is unknown. Else,
in this order: IHDR must come first (`missing IHDR`), the position (`out of place`), a duplicate,
too short, too long (or over the memory limit), then the handler runs. An error message is a
chunk error for a critical chunk and, for an ancillary chunk, the data skipped and a benign
error. Without one a chunk whose handler gave `saved` or `ok` is marked as seen. -/
def handleChunk {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  let s ← get
  let chunkName := s.chunkName
  let chunkIndex := chunkIndexFromName chunkName
  let mut handled := HandleResult.error
  let mut errmsg : Option String := none
  match chunkIndex, chunkInfo chunkName with
  | some index, some info =>
    if !info.supported then
      handled ← handleUnknown length
    else if index != 0 && s.mode &&& Mode.haveIhdr == 0 then
      chunkError "missing IHDR"
    else if s.mode &&& info.posBefore != 0 || s.mode &&& info.posAfter != info.posAfter then
      errmsg := some "out of place"
    else if !info.multiple && hasChunk s.chunks index then
      errmsg := some "duplicate"
    else if length < info.minLength then
      errmsg := some "too short"
    else if info.maxLength == limit then
      if length.toUInt64 <= chunkMax s then
        handled ← callHandler index length
      else
        errmsg := some "length exceeds libpng limit"
    else if info.maxLength == noCheck || length <= info.maxLength then
      handled ← callHandler index length
    else
      errmsg := some "too long"
  | _, _ =>
    handled ← handleUnknown length
  match errmsg with
  | some msg =>
    if !chunkAncillary chunkName then
      chunkError msg
    else
      let _ ← crcFinish length
      chunkBenignError msg
  | none =>
    if handled.toNat >= HandleResult.saved.toNat then
      if let some index := chunkIndex then
        modify fun s => { s with chunks := s.chunks ||| chunkFlagFromIndex index }
  return handled

end Png.Oracle.Dispatch
