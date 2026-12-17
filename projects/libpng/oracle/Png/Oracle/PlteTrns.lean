import Png.Oracle.Ihdr

/-!
# PLTE, tRNS and bKGD: `png_handle_PLTE`, `png_handle_tRNS`, `png_handle_bKGD`, `png_set_PLTE`,
`png_set_tRNS`

The three chunks whose handlers look at the palette and at each other, with the info-struct
setters they call, as the reader of libpng 1.6.59 runs them (default `pnglibconf.h`:
`PNG_READ_tRNS_SUPPORTED`, `PNG_READ_bKGD_SUPPORTED`, `PNG_WARNINGS_SUPPORTED` and
`PNG_MNG_FEATURES_SUPPORTED` are defined). The progressive reader (`png_process_data`,
`pngpread.c`) reaches them through `png_handle_chunk` (`pngrutil.c:3116-3226`), the same as the
sequential reader.

It mirrors:

* `png_handle_PLTE` (`pngrutil.c:987-1084`) as `handlePLTE`;
* `png_handle_tRNS` (`pngrutil.c:1695-1774`) as `handletRNS`;
* `png_handle_bKGD` (`pngrutil.c:1780-1885`) as `handlebKGD`;
* `png_set_PLTE` (`pngset.c:749-831`) as `setPLTE`;
* `png_set_tRNS` (`pngset.c:1181-1271`) as `settRNS`;
* the macro `PNG_get_uint_16` (`png.h:2831-2833`), which `png_get_uint_16` is, as
  `getUint16`;
* the macro `png_chunk_flag_from_index` (`pngstruct.h:108`) as `chunkFlagFromIndex` and the macro
  `png_has_chunk` (`pngstruct.h:193-194`) as `hasChunk`.

All three handlers give a `HandleResult`. They do not mark the chunk as seen: `png_handle_chunk`
does that after the handler returns, for a result of `saved` or above (`pngrutil.c:3219-3223`;
`libpng/oracle/dispatch`). `handlePLTE` consults the chunks seen: a `tRNS` or `bKGD` before the
`PLTE` of an image that is not colour-mapped drops the palette (`pngrutil.c:1022-1024`), through
`hasChunk` on `PngStruct.chunks`.

## Choices

* The handlers read the header from the read struct (`bit_depth` and `color_type`, set at
  `pngrutil.c:935` and `pngrutil.c:937` by `handleIHDR`); the setters read it from the info struct
  (`info_ptr->bit_depth`, `info_ptr->color_type`, set by `png_set_IHDR`). They do not call
  `handleIHDR`; this module imports `Png.Oracle.Ihdr` for the colour type constants only.
* `png_set_PLTE` and `png_set_tRNS` take C pointers that the handlers never pass as `NULL`, so
  `setPLTE` takes the palette as an `Array` of `(red, green, blue)` and `settRNS` takes the
  `trans_alpha` bytes as a `ByteArray` and `num_trans` as the `int` of C (a `UInt32`): the tests
  of `NULL` are left out. `settRNS` always has a `trans_color` (the read struct's), as
  `png_handle_tRNS` passes `&png_ptr->trans_color` (`pngrutil.c:1771-1772`). Hence `num_trans` is
  never 0 at the end of `png_set_tRNS` (`pngset.c:1260-1261`), and its `valid` bit is always set.
* The buffers are what `png_set_PLTE` and `png_set_tRNS` allocate: `palette` and `infoPalette` are
  256 entries (`png_calloc`, zero after the `num_palette` palette entries, `pngset.c:815-818`);
  `transAlpha` and `infoTransAlpha` are 256 bytes, `0xff` after the first `num_trans`
  (`pngset.c:1211-1214`, `pngset.c:1228-1231`), or empty when `trans_alpha` is not kept
  (`NULL`). `numPalette` and `numTrans` say how many are in use.
* `png_free_data` (`png.c:519-526`, `png.c:654-660`) only frees what `info_ptr->free_me` says the
  info struct allocated, and `free_me` is not kept: it is set by the first call of each setter
  that stores anything (`pngset.c:829`, `pngset.c:1215`, `pngset.c:1268`), and before that
  the buffers are empty, so `setPLTE` and `settRNS` clear what they replace without asking.
* `png_handle_tRNS`'s `readbuf` is a local array of 256 bytes, uninitialised for a grey or RGB
  image, whose first byte `png_set_tRNS` then copies as `trans_alpha[0]` (`num_trans` is 1).
  Here it is the bytes read for a palette image and nothing (zero bytes) otherwise. Nothing
  can see the difference: `png_get_tRNS` gives `trans_alpha` only for a palette image
  (`pngget.c:1212-1254`).
* `png_set_bKGD` stores the colour and sets `PNG_INFO_bKGD` in `info_ptr->valid`
  (`pngset.c:24-35`). The oracle keeps neither: no transform uses the background colour
  (`libpng/oracle/state`), and `Info` has no bit for it. `handlebKGD` has the checks of the C
  function, in its order, and its result.
* A benign error (`png_chunk_benign_error`) is a warning or, if `PNG_FLAG_BENIGN_ERRORS_WARN` is
  clear, an error that ends the run, as in `Png.Oracle.State`; every handler here returns
  `HandleResult.error` after one.

## Edge cases

* `png_handle_PLTE` ignores the CRC result of the palette it keeps (`png_crc_finish_critical`,
  `pngrutil.c:1049-1051`): for an image that is not colour-mapped the CRC is finished as an
  ancillary chunk's (a warning, `crc_finish_critical`'s last argument), and the palette is
  kept anyway; for a colour-mapped one a CRC error is a chunk error.
* A palette chunk longer than the bit depth allows (up to 256 entries) is cut to `1 << bit_depth`
  entries without a message (`pngrutil.c:1028-1041`); the rest of the chunk is read through the CRC.
* `png_handle_tRNS` sets `png_struct::num_trans` and `trans_color` before it finishes the CRC and
  undoes only `num_trans` when the CRC is wrong (`pngrutil.c:1765-1768`).
* `png_set_tRNS` warns, and keeps the colour, for a sample that the bit depth cannot hold
  (`pngset.c:1240-1258`).
-/

namespace Png.Oracle.PlteTrns

open Png.Oracle Png.Oracle.State Png.Oracle.Chunk Png.Oracle.Ihdr

/-- `PNG_COLOR_TYPE_GRAY` (`png.h:666`). -/
def colorTypeGray : UInt8 := 0

/-- `PNG_MAX_PALETTE_LENGTH` (`png.h:723`). -/
def maxPaletteLength : UInt32 := 256

/-- `PNG_INDEX_bKGD` (`pngpriv.h:973`). -/
def indexBKGD : Nat := 5

/-- `PNG_INDEX_tRNS` (`pngpriv.h:994`). -/
def indexTRNS : Nat := 26

/-- `png_chunk_flag_from_index` (`pngstruct.h:108`): the bit of `png_struct::chunks` of the chunk
with this index. -/
def chunkFlagFromIndex (i : Nat) : UInt32 :=
  (0x80000000 : UInt32) >>> (31 - i).toUInt32

/-- `png_has_chunk` (`pngstruct.h:193-194`, `png_file_has_chunk`, `pngstruct.h:114-115`): whether
the chunk with this index has been seen. -/
def hasChunk (chunks : UInt32) (i : Nat) : Bool :=
  chunks &&& chunkFlagFromIndex i != 0

/-- `PNG_get_uint_16` (`png.h:2831-2833`), the macro `png_get_uint_16` stands for: the
big-endian 16-bit integer at offset `off` of `buf`. -/
def getUint16 (buf : ByteArray) (off : Nat) : UInt16 :=
  ((byteAt buf off).toUInt32 <<< 8 + (byteAt buf (off + 1)).toUInt32).toUInt16

/-- `png_set_PLTE` (`pngset.c:749-831`): the palette is stored in the info struct and in the read
struct, each as its own 256-entry copy, and `PNG_INFO_PLTE` is set. More entries than the bit
depth allows (the colour type of the info struct is a palette image's) is an error, for another
colour type a warning and the palette is dropped; an empty palette is an error
(`png_ptr->mng_features_permitted` is 0, `pngset.c:777-785`). -/
def setPLTE {I : Zlib.Impl} (palette : Array (UInt8 × UInt8 × UInt8)) : M I Unit := do
  let s ← get
  let numPalette := palette.size
  let maxLength : UInt32 :=
    if s.infoColorType == colorTypePalette then 1 <<< s.infoBitDepth.toUInt32
    else maxPaletteLength
  if numPalette > maxLength.toNat then
    if s.infoColorType == colorTypePalette then
      error "Invalid palette length"
    else
      warning "Invalid palette length"
      return
  if numPalette == 0 then
    error "Invalid palette"
  -- The buffers of `png_calloc` (`pngset.c:815-818`): zero after the palette.
  let entries : Array Color := Array.ofFn (n := maxPaletteLength.toNat) fun i =>
    match palette[i.val]? with
    | some (red, green, blue) => { red := red, green := green, blue := blue }
    | none => { red := 0, green := 0, blue := 0 }
  modify fun s => { s with
    palette := entries, infoPalette := entries,
    numPalette := numPalette.toUInt16, infoNumPalette := numPalette.toUInt16,
    valid := s.valid ||| Info.plte }

/-- `png_set_tRNS` (`pngset.c:1181-1271`), called with a `trans_alpha` and the read struct's
`trans_color`: the `trans_alpha` bytes are stored in the info struct and in the read struct, 256
bytes each, if `num_trans` is from 1 to 256, and dropped otherwise; the colour is stored in the
info struct, with a warning if the bit depth of the info struct cannot hold a sample of it; the
number of values is `num_trans`, or 1 if that is 0; `PNG_INFO_tRNS` is set. -/
def settRNS {I : Zlib.Impl} (transAlpha : ByteArray) (numTrans : UInt32) : M I Unit := do
  let numTrans : Int32 := numTrans.toInt32
  -- `png_free_data (PNG_FREE_TRNS)`, `pngset.c:1203` (`png.c:519-526`).
  modify fun s => { s with
    infoTransAlpha := #[], infoNumTrans := 0, valid := s.valid &&& ~~~Info.trns }
  if numTrans > 0 && numTrans ≤ 256 then
    -- `0xff`, then the first `num_trans` bytes (`pngset.c:1211-1214`, `pngset.c:1228-1231`).
    let stored : Array UInt8 := Array.ofFn (n := maxPaletteLength.toNat) fun i =>
      if i.val < numTrans.toNatClampNeg then byteAt transAlpha i.val else 0xff
    modify fun s => { s with
      infoTransAlpha := stored, transAlpha := stored, valid := s.valid ||| Info.trns }
  else
    modify fun s => { s with transAlpha := #[] }
  let s ← get
  let trans_color := s.transColor
  -- `PNG_WARNINGS_SUPPORTED` (`pngset.c:1241-1256`).
  if s.infoBitDepth < 16 then
    let sampleMax : Nat := (1 <<< s.infoBitDepth.toNat) - 1
    if (s.infoColorType == colorTypeGray && trans_color.gray.toNat > sampleMax) ||
        (s.infoColorType == colorTypeRgb &&
          (trans_color.red.toNat > sampleMax || trans_color.green.toNat > sampleMax ||
            trans_color.blue.toNat > sampleMax)) then
      warning "tRNS chunk has out-of-range samples for bit_depth"
  let numTrans : Int32 := if numTrans == 0 then 1 else numTrans
  modify fun s => { s with
    infoTransColor := trans_color,
    infoNumTrans := numTrans.toUInt32.toUInt16,
    valid := if numTrans != 0 then s.valid ||| Info.trns else s.valid }

/-- The `num` entries of `palette[]` that `png_handle_PLTE` fills from `buf`
(`pngrutil.c:1052-1058`). -/
def entriesOf (buf : ByteArray) (num : Nat) : Array (UInt8 × UInt8 × UInt8) :=
  Array.ofFn (n := num) fun i =>
    (byteAt buf (3 * i.val), byteAt buf (3 * i.val + 1), byteAt buf (3 * i.val + 2))

/-- `png_handle_PLTE` (`pngrutil.c:987-1084`): the chain of tests that picks the message of the
error (`duplicate`, `out of place`, `ignored in grayscale PNG`, `invalid`, and `out of place`
for an image that is not colour-mapped after a `tRNS` or `bKGD`, `pngrutil.c:1000-1024`);
without one, the palette cut to the bit depth, the CRC finished (as an ancillary chunk's if the
image is not colour-mapped), `PNG_HAVE_PLTE` and `setPLTE`. With one, a chunk error for a
colour-mapped image and a benign error for the others (`pngrutil.c:1067-1078`). -/
def handlePLTE {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  let s ← get
  -- `PNG_COLOR_MASK_COLOR` is 2 (`png.h:662`).
  let errmsg : Option String :=
    if s.mode &&& Mode.havePlte != 0 then some "duplicate"
    else if s.mode &&& Mode.haveIdat != 0 then some "out of place"
    else if s.colorType &&& 2 == 0 then some "ignored in grayscale PNG"
    else if length > 3 * maxPaletteLength || length % 3 != 0 then some "invalid"
    else if s.colorType != colorTypePalette &&
        (hasChunk s.chunks indexTRNS || hasChunk s.chunks indexBKGD) then some "out of place"
    else none
  match errmsg with
  | none =>
    -- Truncated silently to the bit depth, `pngrutil.c:1028-1041`.
    let maxLength : UInt32 :=
      if s.colorType == colorTypePalette then 1 <<< s.bitDepth.toUInt32 else maxPaletteLength
    let num : UInt32 := if length > 3 * maxLength then maxLength else length / 3
    let buf ← crcRead (num * 3)
    let _ ← crcFinishCritical (length - 3 * num) (s.colorType != colorTypePalette)
    let palette := entriesOf buf num.toNat
    -- A valid PLTE chunk has been read (`pngrutil.c:1060-1061`).
    modify fun s => { s with mode := s.mode ||| Mode.havePlte }
    setPLTE palette
    return HandleResult.ok
  | some errmsg =>
    if s.colorType == colorTypePalette then
      let _ ← crcFinish length
      chunkError (α := HandleResult) errmsg
    else
      let _ ← crcFinishCritical length true
      chunkBenignError errmsg
      return HandleResult.error

/-- `png_handle_tRNS` (`pngrutil.c:1695-1774`): a grey image has 2 bytes (one sample), an RGB
image 6 (three), a palette image after its `PLTE` from 1 byte to `num_palette` (up to 256: one
alpha value for each entry); every other colour type is invalid. A wrong length is a benign
error, `out of place` for a palette image without a `PLTE`. A wrong CRC drops the chunk
(`num_trans` back to 0), else the data is stored with `settRNS`. -/
def handletRNS {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  let s ← get
  -- `readbuf` (`pngrutil.c:1698`), the bytes read of a palette image's chunk.
  let mut readbuf : ByteArray := ByteArray.empty
  if s.colorType == colorTypeGray then
    if length != 2 then
      let _ ← crcFinish length
      chunkBenignError "invalid"
      return HandleResult.error
    let buf ← crcRead 2
    modify fun s => { s with
      numTrans := 1, transColor := { s.transColor with gray := getUint16 buf 0 } }
  else if s.colorType == colorTypeRgb then
    if length != 6 then
      let _ ← crcFinish length
      chunkBenignError "invalid"
      return HandleResult.error
    let buf ← crcRead length
    modify fun s => { s with
      numTrans := 1
      transColor := { s.transColor with
        red := getUint16 buf 0, green := getUint16 buf 2, blue := getUint16 buf 4 } }
  else if s.colorType == colorTypePalette then
    if s.mode &&& Mode.havePlte == 0 then
      let _ ← crcFinish length
      chunkBenignError "out of place"
      return HandleResult.error
    if length > s.numPalette.toUInt32 || length > maxPaletteLength || length == 0 then
      let _ ← crcFinish length
      chunkBenignError "invalid"
      return HandleResult.error
    readbuf ← crcRead length
    modify fun s => { s with numTrans := length.toUInt16 }
  else
    let _ ← crcFinish length
    chunkBenignError "invalid with alpha channel"
    return HandleResult.error
  if (← crcFinish 0) then
    modify fun s => { s with numTrans := 0 }
    return HandleResult.error
  let s ← get
  settRNS readbuf s.numTrans.toUInt32
  return HandleResult.ok

/-- `png_handle_bKGD` (`pngrutil.c:1780-1885`): the checks of the chunk and its result; the
background colour is not kept (the module doc says why). A palette image needs its `PLTE` first,
the length is 1, 6 or 2 bytes for a palette, colour or grey image, the CRC must be right, a
palette index must be one of the `num_palette` entries (if there are any), and, up to a bit depth
of 8, a grey level must be below `1 << bit_depth` and the samples of a colour must be below 256. -/
def handlebKGD {I : Zlib.Impl} (length : UInt32) : M I HandleResult := do
  let s ← get
  let truelen : UInt32 ←
    if s.colorType == colorTypePalette then
      if s.mode &&& Mode.havePlte == 0 then
        let _ ← crcFinish length
        chunkBenignError "out of place"
        return HandleResult.error
      pure 1
    -- `PNG_COLOR_MASK_COLOR` is 2 (`png.h:662`).
    else if s.colorType &&& 2 != 0 then pure 6
    else pure 2
  if length != truelen then
    let _ ← crcFinish length
    chunkBenignError "invalid"
    return HandleResult.error
  let buf ← crcRead truelen
  if (← crcFinish 0) then
    return HandleResult.error
  if s.colorType == colorTypePalette then
    if s.infoNumPalette != 0 then
      if (byteAt buf 0).toUInt16 >= s.infoNumPalette then
        chunkBenignError "invalid index"
        return HandleResult.error
  else if s.colorType &&& 2 == 0 then
    if s.bitDepth ≤ 8 then
      if byteAt buf 0 != 0 || (byteAt buf 1).toNat >= 1 <<< s.bitDepth.toNat then
        chunkBenignError "invalid gray level"
        return HandleResult.error
  else
    if s.bitDepth ≤ 8 then
      if byteAt buf 0 != 0 || byteAt buf 2 != 0 || byteAt buf 4 != 0 then
        chunkBenignError "invalid color"
        return HandleResult.error
  return HandleResult.ok

end Png.Oracle.PlteTrns
