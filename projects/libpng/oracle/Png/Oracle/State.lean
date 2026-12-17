import Png.Oracle.Zlib

/-!
# The oracle's state: `png_struct`, the events of a run and the error mechanism

What every other oracle module works on: the state struct of libpng, `png_struct_def`
(`pngstruct.h:122-463`), as far as the progressive reader (`png_process_data`, `pngpread.c`) of the
default `pnglibconf.h` configuration touches it, the events of a run (what the application's
callbacks and its warning and error functions see), and the error mechanism: `png_error` ends in a
`longjmp`, so here it is an exception that leaves the state as it was at that moment.

## The fields kept

The fields are `png_struct`'s, named as in C in `lowerCamelCase` and typed as in C: the oracle
mirrors a 64-bit build, so `png_byte` is `UInt8`, `png_uint_16` is `UInt16`, `png_uint_32` is
`UInt32`, `int` is `Int32` and `size_t` is `UInt64`, and the arithmetic wraps as C's does (for
instance `num_to_check - 4` in `pngpread.c:165`). Pointers into a buffer are an offset
(`UInt64`) and the buffer is a `ByteArray` beside it.

* the state machine: `mode`, `flags`, `processMode` (`process_mode`), `transformations`;
* the push buffers: `bufferSize` (`buffer_size`), `saveBufferSize`, `currentBufferSize` with their
  contents `saveBuffer`, `saveBufferPtr`, `currentBuffer`, `currentBufferPtr`, and `saveBufferMax`
  (`save_buffer_max`, read and written by `png_push_save_buffer`, `pngpread.c:353-380`);
* the chunk being read: `chunkName`, `pushLength`, `idatSize`, `crc`, and `chunks` (the chunks
  seen: a comment at `pngrutil.c:3130` calls it `chunks_seen`, but the field of
  `pngstruct.h:192` is `chunks`);
* the signature: `sigBytes`;
* the header, as `png_handle_IHDR` stores it (`pngrutil.c:933-967`): `width`, `height`,
  `bitDepth`, `colorType`, `interlaced`, `compressionType`, `filterType`, `channels`,
  `pixelDepth`, `rowbytes`;
* the rows: `iwidth`, `numRows`, `rowNumber`, `pass`, `rowBuf`, `prevRow`, `maximumPixelDepth`,
  `transformedPixelDepth`;
* the zlib stream: `zstream` (a `Zlib.Impl.State`: `z_stream` and `inflate_state` of zlib, opaque
  here), `zowner`, `zstreamStart`, and the window `availIn` and `availOut` (`z_stream.avail_in`
  and `avail_out`, `uInt`, so `UInt32`);
* the palette and transparency, which `png_struct` has itself (`palette`, `numPalette`,
  `transAlpha`, `transColor`, `numTrans`: `png_handle_tRNS` writes `trans_color` and `num_trans`
  there, `pngrutil.c:1714-1772`) and, as `png_set_PLTE` and `png_set_tRNS` make independent
  copies in libpng 1.6.59 (`pngset.c:813-825`, `pngset.c:1218-1232`), the info struct has its own
  (`infoPalette`, `infoNumPalette`, `infoTransAlpha`, `infoTransColor`, `infoNumTrans`);
* the info struct's `valid` bits (`png.h:733-734`) and the header fields `png_set_IHDR` writes
  (`pngset.c:445-471`) and `png_get_IHDR` reads (`pngget.c:948-968`): `infoWidth`, `infoHeight`,
  `infoBitDepth`, `infoColorType`, `infoInterlaceType`, `infoCompressionType`, `infoFilterType`,
  `infoChannels`, `infoPixelDepth`, `infoRowbytes`;
* the limits: `userWidthMax`, `userHeightMax`, `userChunkCacheMax`, `userChunkMallocMax`
  (`png_create_png_struct`, `png.c:275-293`).

Added: `events`, the trace of the run (not C's: the C application writes it).

## The fields left out, and why

* the `longjmp` machinery, the error and warning function pointers, the I/O function pointers and
  `io_ptr`, the progressive callbacks `info_fn`, `row_fn` and `end_fn`: control transfer and
  callbacks are `ExceptT` and `Event` here (the callbacks' arguments are the events);
* memory management (`malloc_fn`, `free_fn`, `mem_ptr`, `free_me`, `big_row_buf`,
  `big_prev_row`, `old_big_row_buf_size`, `read_buffer`, `read_buffer_size`): `rowBuf` and
  `prevRow` hold the row as `row_buf` and `prev_row` point at it, indexed as in C (the filter byte
  at 0, the row from 1);
* the write side (`write_*`, `zbuffer_*`, `zlib_*`, `usr_*`, `do_filter`, `try_row`, `tst_row`);
* the sequential reader (`IDAT_read_size`) and the push fields nothing reads (`skip_length`,
  `cur_palette`); `compression` and `filter` (`pngstruct.h:232-233`), which nothing reads;
* the transformations beyond `PNG_INTERLACE` and `PNG_PACKSWAP`: the oracle models a reader that
  sets none of the others (gamma, background, expand, strip, shift, RGB to gray, quantize, user
  transforms, filler), so their state (`gamma_*`, `background*`, `sig_bit`, `shift`,
  `rgb_to_gray_*`, `filler`, `palette_lookup`, `quantize_index`, `user_transform_*`,
  `num_palette_max`, `info_rowbytes`, `options`, `read_row_fn`) is never read;
* the chunk machinery of other chunks: `chromaticities`, `unknown_chunk`, `chunk_list`,
  `unknown_default`, `read_user_chunk_fn`, `user_chunk_ptr`, `mng_features_permitted`,
  `io_state`, `time_buffer`.

## What is mirrored

* `png_create_read_struct_2` (`pngread.c:40-80`): `mode = PNG_IS_READ_STRUCT`, the benign-error
  flags (`pngread.c:61-69`), and `png_create_png_struct` (`png.c:258-362`): everything zero, the
  limits (`PNG_USER_WIDTH_MAX` and the others of the prebuilt `pnglibconf.h`,
  `scripts/pnglibconf.h.prebuilt`), then
  `png_set_progressive_read_fn` (`pngpread.c:922-935`), which changes nothing the oracle keeps:
  `process_mode` is `PNG_READ_SIG_MODE`, 0, from the zeroing. `PngStruct.init` does the creation
  and the calls the application makes before the first `png_process_data` call, which `Config`
  holds (`png_set_crc_action`, `pngrtran.c:41-100`; `png_set_benign_errors`,
  `pngset.c:1925-1943`; `png_set_user_limits`, `pngset.c:1869-1883`;
  `png_set_chunk_cache_max`, `pngset.c:1887`; `png_set_chunk_malloc_max`, `pngset.c:1897`). The
  `png_set_interlace_handling` call is made in the info callback (`pngtrans.c:126-138`), so it is
  not a field of `PngStruct` but of `Config`, for `libpng/oracle/vm` to carry out.
* `png_error`, `png_warning`, `png_chunk_error`, `png_chunk_warning`, `png_benign_error`,
  `png_chunk_benign_error`, `png_app_error` and `png_app_warning` (`pngerror.c`), as `error`,
  `warning`, `chunkError`, `chunkWarning`, `benignError`, `chunkBenignError`, `appError` and
  `appWarning`, and `png_format_buffer` (`pngerror.c:379-420`) as `chunkNameString` and
  `formatBuffer`. Each message goes to the events as the application's function would see it,
  and an error then throws.

## Choices

* `M I` is `ExceptT Failure (StateM (PngStruct I))`: the state survives a throw, as the C struct
  does after the `longjmp`. `error` returns any type, as `png_error` does not return.
* The application's error function records the error and jumps, its warning function records the
  warning and returns. Both are `Event`s; an error is also the thrown `Failure`, whose message is
  the same text.
* A message is a Lean `String`; the cut at `PNG_MAX_ERROR_TEXT - 1` (195) characters of
  `png_format_buffer` (`pngerror.c:364`, `pngerror.c:415`) counts characters, which are bytes
  for the ASCII texts libpng has.
* The `inflate` stream starts as `Zlib.Impl.init`, not initialized: `PNG_FLAG_ZSTREAM_INITIALIZED`
  is clear and `png_inflate_claim` creates it (`pngrutil.c:482-501`).
-/

namespace Png.Oracle.State

open Png.Oracle

/-- `png_color`: one palette entry (`png.h`). -/
structure Color where
  /-- The red sample. -/
  red : UInt8
  /-- The green sample. -/
  green : UInt8
  /-- The blue sample. -/
  blue : UInt8
  deriving BEq, Repr

/-- `png_color_16`: a transparent colour (`png.h:486-493`). -/
structure Color16 where
  /-- The palette index; unused for files without a palette. -/
  index : UInt8 := 0
  /-- The red sample. -/
  red : UInt16 := 0
  /-- The green sample. -/
  green : UInt16 := 0
  /-- The blue sample. -/
  blue : UInt16 := 0
  /-- The grey sample. -/
  gray : UInt16 := 0
  deriving BEq, Repr

/-- What the C code's `png_error` ends in: the message that was given to the error function. -/
structure Failure where
  /-- The error message, with its chunk-name prefix if it had one. -/
  msg : String
  deriving BEq, Repr

/-- What the application sees of a run, in order: its warning and error functions and the three
progressive callbacks. -/
inductive Event where
  /-- The warning function got this message. -/
  | warning (msg : String)
  /-- The error function got this message; it does not return. -/
  | error (msg : String)
  /-- The info callback, with what `png_get_IHDR` gives: width, height, bit depth, colour type
  and interlace type. -/
  | info (width height : UInt32) (bitDepth colorType interlaced : UInt8)
  /-- The row callback, with the row number, the pass and the row; `none` is the `NULL` row
  of `pngpread.c:678`. -/
  | row (rowNumber : UInt32) (pass : UInt8) (data : Option (Array UInt8))
  /-- The end callback, with `png_get_PLTE`'s palette and `png_get_tRNS`'s data: `none` when it
  returns 0, else the `trans_alpha` bytes for colour type 3 and the big-endian `trans_color` words
  for the other colour types. -/
  | finish (palette : Array Color) (trns : Option (Array UInt8))
  deriving BEq, Repr

/-- What the application chose before the first call (`libpng/oracle/vm` sets it from its
program); the defaults are the library's and a new read struct's. -/
structure Config where
  /-- Whether the info callback calls `png_set_interlace_handling` (`pngtrans.c:126-138`). -/
  interlaceHandling : Bool := false
  /-- `png_set_crc_action` for critical chunks: the `PNG_FLAG_CRC_CRITICAL_*` bits of `flags`. -/
  crcCritical : UInt32 := 0
  /-- `png_set_crc_action` for ancillary chunks: the `PNG_FLAG_CRC_ANCILLARY_*` bits of `flags`. -/
  crcAncillary : UInt32 := 0
  /-- `png_set_benign_errors` (`pngset.c:1925-1943`): `some true` sets the three flags `some
  false` clears them, `none` is no call. -/
  benignErrors : Option Bool := none
  /-- `png_set_user_limits`, the width limit (`PNG_USER_WIDTH_MAX`, 1,000,000). -/
  maxWidth : UInt32 := 1000000
  /-- `png_set_user_limits`, the height limit (`PNG_USER_HEIGHT_MAX`, 1,000,000). -/
  maxHeight : UInt32 := 1000000
  /-- `png_set_chunk_cache_max` (`PNG_USER_CHUNK_CACHE_MAX`, 1000). -/
  chunkCacheMax : UInt32 := 1000
  /-- `png_set_chunk_malloc_max` (`PNG_USER_CHUNK_MALLOC_MAX`, 8,000,000). -/
  chunkMallocMax : UInt64 := 8000000

-- The chunk names the reader handles itself, as `png_IHDR` and the others (`pngpriv.h`).
namespace Name

/-- `png_IHDR`. -/
def IHDR : UInt32 := 0x49484452
/-- `png_PLTE`. -/
def PLTE : UInt32 := 0x504C5445
/-- `png_IDAT`. -/
def IDAT : UInt32 := 0x49444154
/-- `png_IEND`. -/
def IEND : UInt32 := 0x49454E44
/-- `png_tRNS`. -/
def tRNS : UInt32 := 0x74524E53

end Name

-- The bits of `png_struct::mode` (`pngpriv.h:640-655`, `png.h:642-644`).
namespace Mode

/-- `PNG_HAVE_IHDR`. -/
def haveIhdr : UInt32 := 0x01
/-- `PNG_HAVE_PLTE`. -/
def havePlte : UInt32 := 0x02
/-- `PNG_HAVE_IDAT`. -/
def haveIdat : UInt32 := 0x04
/-- `PNG_AFTER_IDAT`. -/
def afterIdat : UInt32 := 0x08
/-- `PNG_HAVE_IEND`. -/
def haveIend : UInt32 := 0x10
/-- `PNG_HAVE_CHUNK_HEADER`. -/
def haveChunkHeader : UInt32 := 0x100
/-- `PNG_HAVE_PNG_SIGNATURE`. -/
def havePngSignature : UInt32 := 0x1000
/-- `PNG_HAVE_CHUNK_AFTER_IDAT`. -/
def haveChunkAfterIdat : UInt32 := 0x2000
/-- `PNG_IS_READ_STRUCT`. -/
def isReadStruct : UInt32 := 0x8000

end Mode

-- The bits of `png_struct::flags` that the reader uses (`pngpriv.h:695-731`).
namespace Flag

/-- `PNG_FLAG_ZSTREAM_INITIALIZED`. -/
def zstreamInitialized : UInt32 := 0x2
/-- `PNG_FLAG_ZSTREAM_ENDED`. -/
def zstreamEnded : UInt32 := 0x8
/-- `PNG_FLAG_ROW_INIT`. -/
def rowInit : UInt32 := 0x40
/-- `PNG_FLAG_CRC_ANCILLARY_USE`. -/
def crcAncillaryUse : UInt32 := 0x100
/-- `PNG_FLAG_CRC_ANCILLARY_NOWARN`. -/
def crcAncillaryNowarn : UInt32 := 0x200
/-- `PNG_FLAG_CRC_CRITICAL_USE`. -/
def crcCriticalUse : UInt32 := 0x400
/-- `PNG_FLAG_CRC_CRITICAL_IGNORE`. -/
def crcCriticalIgnore : UInt32 := 0x800
/-- `PNG_FLAG_BENIGN_ERRORS_WARN`. -/
def benignErrorsWarn : UInt32 := 0x100000
/-- `PNG_FLAG_APP_WARNINGS_WARN`. -/
def appWarningsWarn : UInt32 := 0x200000
/-- `PNG_FLAG_APP_ERRORS_WARN`. -/
def appErrorsWarn : UInt32 := 0x400000
/-- `PNG_FLAG_CRC_ANCILLARY_MASK` (`pngpriv.h:726-727`). -/
def crcAncillaryMask : UInt32 := crcAncillaryUse ||| crcAncillaryNowarn
/-- `PNG_FLAG_CRC_CRITICAL_MASK` (`pngpriv.h:729-730`). -/
def crcCriticalMask : UInt32 := crcCriticalUse ||| crcCriticalIgnore

end Flag

-- The transformation flags the oracle knows (`pngpriv.h:657-684`): it models a reader that sets
-- no others.
namespace Transformation

/-- `PNG_INTERLACE`. -/
def interlace : UInt32 := 0x2
/-- `PNG_PACKSWAP`. -/
def packswap : UInt32 := 0x10000

end Transformation

-- The values of `png_struct::process_mode` (`pngpread.c:17-25`).
namespace ProcessMode

/-- `PNG_READ_SIG_MODE`. -/
def sig : Int32 := 0
/-- `PNG_READ_CHUNK_MODE`. -/
def chunk : Int32 := 1
/-- `PNG_READ_IDAT_MODE`. -/
def idat : Int32 := 2
/-- `PNG_READ_DONE_MODE`. -/
def done : Int32 := 6

end ProcessMode

-- The bits of `png_info::valid` that the reader sets (`png.h:733-734`).
namespace Info

/-- `PNG_INFO_PLTE`. -/
def plte : UInt32 := 0x08
/-- `PNG_INFO_tRNS`. -/
def trns : UInt32 := 0x10

end Info

/-- libpng's `png_struct` as the progressive reader uses it (`pngstruct.h:122-463`), with the
info struct's palette, transparency and header fields; the module doc says what is kept and what
is left out. `I` is the zlib the stream runs on. -/
structure PngStruct (I : Zlib.Impl) where
  /-- Where the reader is in the file: `PNG_HAVE_*` and the like (`Mode`). -/
  mode : UInt32
  /-- `PNG_FLAG_*` (`Flag`). -/
  flags : UInt32
  /-- `PNG_INTERLACE`, `PNG_PACKSWAP` (`Transformation`). -/
  transformations : UInt32
  /-- What the push reader is doing (`ProcessMode`). -/
  processMode : Int32
  /-- Total amount of available input data: the unread bytes of `currentBuffer` and `saveBuffer`. -/
  bufferSize : UInt64
  /-- Amount of data now in `saveBuffer`. -/
  saveBufferSize : UInt64
  /-- Total size of `saveBuffer`. -/
  saveBufferMax : UInt64
  /-- Amount of data now in `currentBuffer`. -/
  currentBufferSize : UInt64
  /-- `save_buffer`: the data saved from earlier calls. -/
  saveBuffer : ByteArray
  /-- `save_buffer_ptr` as an offset into `saveBuffer`. -/
  saveBufferPtr : UInt64
  /-- `current_buffer`: the data of the latest `png_process_data` call. -/
  currentBuffer : ByteArray
  /-- `current_buffer_ptr` as an offset into `currentBuffer`. -/
  currentBufferPtr : UInt64
  /-- `PNG_CHUNK()` id of the current chunk. -/
  chunkName : UInt32
  /-- Size of the current input chunk. -/
  pushLength : UInt32
  /-- Current IDAT size for read. -/
  idatSize : UInt32
  /-- Current chunk CRC value. -/
  crc : UInt32
  /-- `PNG_CF_` for every chunk read. -/
  chunks : UInt32
  /-- Magic bytes read from the start of the file. -/
  sigBytes : UInt8
  /-- Width of the image in pixels. -/
  width : UInt32
  /-- Height of the image in pixels. -/
  height : UInt32
  /-- Bit depth of the file. -/
  bitDepth : UInt8
  /-- Colour type of the file. -/
  colorType : UInt8
  /-- `PNG_INTERLACE_NONE` or `PNG_INTERLACE_ADAM7`. -/
  interlaced : UInt8
  /-- The file's compression type (`png_handle_IHDR` stores it). -/
  compressionType : UInt8
  /-- The file's filter type (`png_handle_IHDR` stores it). -/
  filterType : UInt8
  /-- Channels in the file. -/
  channels : UInt8
  /-- Bits per pixel. -/
  pixelDepth : UInt8
  /-- Size of a row in bytes. -/
  rowbytes : UInt64
  /-- Width of the current interlaced row in pixels. -/
  iwidth : UInt32
  /-- Number of rows in the current pass. -/
  numRows : UInt32
  /-- Current row in the interlace pass. -/
  rowNumber : UInt32
  /-- Current interlace pass, 0 to 6. -/
  pass : UInt8
  /-- The buffer for the current (unfiltered) row, `row_buf`: its filter byte, then the row. -/
  rowBuf : ByteArray
  /-- The buffer for the previous (unfiltered) row, `prev_row`. -/
  prevRow : ByteArray
  /-- Pixel depth used for the row buffers. -/
  maximumPixelDepth : UInt8
  /-- Pixel depth after the read transforms. -/
  transformedPixelDepth : UInt8
  /-- The decompression stream of IDAT (and of the chunks that have compressed data). -/
  zstream : I.State
  /-- ID (chunk type) of the owner of `zstream`, 0 if none. -/
  zowner : UInt32
  /-- At the start of an input zlib stream. -/
  zstreamStart : UInt8
  /-- `zstream.avail_in`: the bytes of input room in the window. -/
  availIn : UInt32
  /-- `zstream.avail_out`: the bytes of output room in the window. -/
  availOut : UInt32
  /-- The palette from the input file (`png_struct`'s copy). -/
  palette : Array Color
  /-- Number of colour entries in the palette. -/
  numPalette : UInt16
  /-- Alpha values for palette files (`png_struct`'s copy). -/
  transAlpha : Array UInt8
  /-- The transparent colour for files without a palette. -/
  transColor : Color16
  /-- Number of transparency values. -/
  numTrans : UInt16
  /-- `png_info::valid`: which chunks the info struct holds (`Info`). -/
  valid : UInt32
  /-- `png_info::width`, what `png_set_IHDR` stored. -/
  infoWidth : UInt32
  /-- `png_info::height`. -/
  infoHeight : UInt32
  /-- `png_info::bit_depth`. -/
  infoBitDepth : UInt8
  /-- `png_info::color_type`. -/
  infoColorType : UInt8
  /-- `png_info::interlace_type`. -/
  infoInterlaceType : UInt8
  /-- `png_info::compression_type`. -/
  infoCompressionType : UInt8
  /-- `png_info::filter_type`. -/
  infoFilterType : UInt8
  /-- `png_info::channels`. -/
  infoChannels : UInt8
  /-- `png_info::pixel_depth`. -/
  infoPixelDepth : UInt8
  /-- `png_info::rowbytes`. -/
  infoRowbytes : UInt64
  /-- `png_info::palette`, as `png_set_PLTE` copied it. -/
  infoPalette : Array Color
  /-- `png_info::num_palette`. -/
  infoNumPalette : UInt16
  /-- `png_info::trans_alpha`, as `png_set_tRNS` copied it. -/
  infoTransAlpha : Array UInt8
  /-- `png_info::trans_color`. -/
  infoTransColor : Color16
  /-- `png_info::num_trans`. -/
  infoNumTrans : UInt16
  /-- The limit of the width of an image (`png_set_user_limits`). -/
  userWidthMax : UInt32
  /-- The limit of the height of an image. -/
  userHeightMax : UInt32
  /-- The limit of the number of stored chunks (0 means unlimited). -/
  userChunkCacheMax : UInt32
  /-- The limit of the memory of a decompressed chunk (0 means unlimited). -/
  userChunkMallocMax : UInt64
  /-- What the application saw so far, in order. -/
  events : Array Event

/-- A new read struct, ready for the first `png_process_data` call: `png_create_read_struct_2`
(`pngread.c:40-80`) on a zeroed `png_struct` with the library's limits (`png.c:275-293`), then
`png_set_progressive_read_fn` (`pngpread.c:922-935`) and the calls `cfg` stands for. -/
def PngStruct.init (I : Zlib.Impl) (cfg : Config) : PngStruct I :=
  let benign := Flag.benignErrorsWarn ||| Flag.appWarningsWarn ||| Flag.appErrorsWarn
  let flags : UInt32 := Flag.benignErrorsWarn ||| Flag.appWarningsWarn |||
    (cfg.crcCritical &&& Flag.crcCriticalMask) ||| (cfg.crcAncillary &&& Flag.crcAncillaryMask)
  { mode := Mode.isReadStruct
    flags := match cfg.benignErrors with
      | none => flags
      | some true => flags ||| benign
      | some false => flags &&& ~~~benign
    transformations := 0
    processMode := ProcessMode.sig
    bufferSize := 0
    saveBufferSize := 0
    saveBufferMax := 0
    currentBufferSize := 0
    saveBuffer := ByteArray.empty
    saveBufferPtr := 0
    currentBuffer := ByteArray.empty
    currentBufferPtr := 0
    chunkName := 0
    pushLength := 0
    idatSize := 0
    crc := 0
    chunks := 0
    sigBytes := 0
    width := 0
    height := 0
    bitDepth := 0
    colorType := 0
    interlaced := 0
    compressionType := 0
    filterType := 0
    channels := 0
    pixelDepth := 0
    rowbytes := 0
    iwidth := 0
    numRows := 0
    rowNumber := 0
    pass := 0
    rowBuf := ByteArray.empty
    prevRow := ByteArray.empty
    maximumPixelDepth := 0
    transformedPixelDepth := 0
    zstream := I.init
    zowner := 0
    zstreamStart := 0
    availIn := 0
    availOut := 0
    palette := #[]
    numPalette := 0
    transAlpha := #[]
    transColor := {}
    numTrans := 0
    valid := 0
    infoWidth := 0
    infoHeight := 0
    infoBitDepth := 0
    infoColorType := 0
    infoInterlaceType := 0
    infoCompressionType := 0
    infoFilterType := 0
    infoChannels := 0
    infoPixelDepth := 0
    infoRowbytes := 0
    infoPalette := #[]
    infoNumPalette := 0
    infoTransAlpha := #[]
    infoTransColor := {}
    infoNumTrans := 0
    userWidthMax := cfg.maxWidth
    userHeightMax := cfg.maxHeight
    userChunkCacheMax := cfg.chunkCacheMax
    userChunkMallocMax := cfg.chunkMallocMax
    events := #[] }

/-- `png_row_info` (`png.h:767-775`): the row that a row routine works on. -/
structure RowInfo where
  /-- Width of the row in pixels. -/
  width : UInt32
  /-- Number of bytes in the row. -/
  rowbytes : UInt64
  /-- Colour type of the row. -/
  colorType : UInt8
  /-- Bit depth of the row. -/
  bitDepth : UInt8
  /-- Number of channels, 1 to 4. -/
  channels : UInt8
  /-- Bits per pixel, the depth times the channels. -/
  pixelDepth : UInt8

/-- `png_handle_result_code` (`pngpriv.h:1779-1792`): what a chunk handler tells
`png_handle_chunk`. -/
inductive HandleResult where
  /-- `handled_error`: a bad CRC, or a known chunk that is bad, or too long. -/
  | error
  /-- `handled_discarded`: not saved in the unknown chunk list. -/
  | discarded
  /-- `handled_saved`: saved in the unknown chunk list. -/
  | saved
  /-- `handled_ok`: known, supported and handled without an error. -/
  | ok
  deriving DecidableEq, Repr

/-- The value of the C enumerator: 0 to 3 in the order of the constructors. -/
def HandleResult.toNat : HandleResult → Nat
  | .error => 0
  | .discarded => 1
  | .saved => 2
  | .ok => 3

/-- The reader's monad: the state survives an error, as the C struct does after a `longjmp`. -/
abbrev M (I : Zlib.Impl) := ExceptT Failure (StateM (PngStruct I))

/-- Runs `m` on a state, giving the outcome and the state at the end (or at the error). -/
def run {I : Zlib.Impl} {α : Type} (m : M I α) (s : PngStruct I) :
    Except Failure α × PngStruct I :=
  (m.run).run s

/-- Appends an event to the application's trace. -/
def emit {I : Zlib.Impl} (e : Event) : M I Unit :=
  modify fun s => { s with events := s.events.push e }

/-- `png_error` (`pngerror.c:39-49`): the error function gets the message and does not return. -/
def error {I : Zlib.Impl} {α : Type} (msg : String) : M I α := do
  emit (Event.error msg)
  throw ⟨msg⟩

/-- `png_warning` (`pngerror.c:177-186`): the warning function gets the message. -/
def warning {I : Zlib.Impl} (msg : String) : M I Unit :=
  emit (Event.warning msg)

/-- The hex digit that `png_digit` (`pngerror.c:374-377`) gives for `n < 16`. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- `png_format_buffer`'s name part (`pngerror.c:379-420`): the four bytes of the chunk name,
a byte that is not a letter (`isnonalpha`, `pngerror.c:373`) as its hex value in brackets. -/
def chunkNameString (name : UInt32) : String := Id.run do
  let mut out := ""
  for ishift in [24, 16, 8, 0] do
    let c := ((name >>> ishift.toUInt32) &&& 0xff).toNat
    if c < 65 || c > 122 || (c > 90 && c < 97) then
      out := out.push '[' |>.push (hexDigit (c / 16)) |>.push (hexDigit (c % 16)) |>.push ']'
    else
      out := out.push (Char.ofNat c)
  return out

/-- `png_format_buffer` (`pngerror.c:379-420`): the chunk's name, `": "`, and the message cut at
`PNG_MAX_ERROR_TEXT - 1` (195) characters. -/
def formatBuffer (name : UInt32) (msg : String) : String :=
  chunkNameString name ++ ": " ++ msg.take 195

/-- `png_chunk_error` (`pngerror.c:425-437`): an error with the chunk's name in front. -/
def chunkError {I : Zlib.Impl} {α : Type} (msg : String) : M I α := do
  error (formatBuffer (← get).chunkName msg)

/-- `png_chunk_warning` (`pngerror.c:442-453`): a warning with the chunk's name in front. -/
def chunkWarning {I : Zlib.Impl} (msg : String) : M I Unit := do
  warning (formatBuffer (← get).chunkName msg)

/-- `png_benign_error` (`pngerror.c:307-335`): a warning if `PNG_FLAG_BENIGN_ERRORS_WARN` is set,
else an error; the message has the chunk's name in front in a read struct that has one. -/
def benignError {I : Zlib.Impl} (msg : String) : M I Unit := do
  let s ← get
  let named := s.mode &&& Mode.isReadStruct != 0 && s.chunkName != 0
  if s.flags &&& Flag.benignErrorsWarn != 0 then
    if named then chunkWarning msg else warning msg
  else
    if named then chunkError msg else error msg

/-- `png_chunk_benign_error` (`pngerror.c:459-470`): as `benignError`, always with the chunk's
name. -/
def chunkBenignError {I : Zlib.Impl} (msg : String) : M I Unit := do
  if (← get).flags &&& Flag.benignErrorsWarn != 0 then chunkWarning msg else chunkError msg

/-- `png_app_warning` (`pngerror.c:337-348`): a warning if `PNG_FLAG_APP_WARNINGS_WARN` is set,
else an error. -/
def appWarning {I : Zlib.Impl} (msg : String) : M I Unit := do
  if (← get).flags &&& Flag.appWarningsWarn != 0 then warning msg else error msg

/-- `png_app_error` (`pngerror.c:350-361`): a warning if `PNG_FLAG_APP_ERRORS_WARN` is set, else
an error. -/
def appError {I : Zlib.Impl} (msg : String) : M I Unit := do
  if (← get).flags &&& Flag.appErrorsWarn != 0 then warning msg else error msg

end Png.Oracle.State
