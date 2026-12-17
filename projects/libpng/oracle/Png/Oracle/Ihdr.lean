import Png.Oracle.Chunk

/-!
# The IHDR chunk: `png_handle_IHDR`, `png_set_IHDR` and `png_check_IHDR`

How libpng 1.6.59 (default `pnglibconf.h`) reads the image header and decides whether it is
valid. The progressive reader (`png_process_data`, `pngpread.c`) calls `png_handle_IHDR` from
`png_handle_chunk` once `png_push_read_chunk` has checked the length (13, `pngpread.c:240-243`),
and the sequential reader (`png_read_info`) calls the same function.

It mirrors:

* `png_check_IHDR` (`png.c:1960-2122`) as `checkIHDR`: every test that fails is a `png_warning`
  with its text, in the C's order, then `png_error` `Invalid IHDR data` if any failed;
* `png_set_IHDR` (`pngset.c:434-472`) as `setIHDR`: the header fields of the info struct, then
  `png_check_IHDR`, then the channels, the pixel depth and the row bytes of the info struct;
* `png_handle_IHDR` (`pngrutil.c:907-980`) as `handleIHDR`: `PNG_HAVE_IHDR`, the 13 bytes read
  through the CRC (`png_crc_read`, `png_crc_finish`), the header fields of the `png_struct` and
  the call of `png_set_IHDR`.

## Choices

* The arguments of `png_check_IHDR` and `png_set_IHDR` are `int`s in C. Here they are `UInt8`,
  as `handleIHDR` takes them from the bytes of the chunk and as `png_set_IHDR` stores them
  (`png_byte`), so the test `color_type < 0` (`png.c:2051`) cannot hold and is left to the other
  tests of the colour type, which are kept as the C has them.
* `PNG_MNG_FEATURES_SUPPORTED` is on in the default configuration and the application never
  calls `png_permit_mng_features`, so `mng_features_permitted` is 0 (`png.c:2089-2108` tests it).
  `PngStruct` does not keep it (`State.lean`), `mngFeaturesPermitted` is that constant. The
  progressive reader never sets `PNG_HAVE_PNG_SIGNATURE`: `png_push_read_sig`
  (`pngpread.c:148-176`) only counts `sig_bytes`, and the flag is set by `png_read_sig_bytes`
  (`pngrutil.c:144`) of the sequential reader. So `mode` never has it; the tests read `mode`
  all the same. Thus the first test about MNG
  features never fires, and a filter method other than 0 gives one warning,
  `Unknown filter method in IHDR` (the sequential reader sets the flag and gives
  `Invalid filter method in IHDR` as well).
* The row-size test (`png.c:1989-2009`) is on `size_t` (`UInt64`), as in the C on a 64-bit
  machine. `width + 7` is computed in `png_uint_32` first and wraps for a width above
  `2^32 - 8`, as in C; then the limit is above any `UInt32`, so the test never fires there.
* `png_get_uint_31` (`pngrutil.c:924-925`) errors on a width or a height above `2^31 - 1`
  before `png_check_IHDR` runs, so the tests `width > PNG_UINT_31_MAX` of `png_check_IHDR` fire
  only for a caller of `checkIHDR` or `setIHDR` itself.
* The CRC error of `png_crc_finish` (`pngrutil.c:922`) ends the handler before any field is
  read, so a chunk with a bad CRC leaves `width` and the rest as they were.
-/

namespace Png.Oracle.Ihdr

open Png.Oracle Png.Oracle.State Png.Oracle.Buffer Png.Oracle.Chunk

/-- `png_struct::mng_features_permitted`: 0, as `png_permit_mng_features` is never called. -/
def mngFeaturesPermitted : UInt32 := 0

/-- `PNG_FLAG_MNG_FILTER_64` (`png.h:876`): the MNG feature that allows filter method 64. -/
def flagMngFilter64 : UInt32 := 0x04

/-- `PNG_INTRAPIXEL_DIFFERENCING` (`png.h:681`): the MNG filter method 64. -/
def intrapixelDifferencing : UInt8 := 64

/-- `PNG_COLOR_TYPE_PALETTE` (`png.h:667`). -/
def colorTypePalette : UInt8 := 3

/-- `PNG_COLOR_TYPE_RGB` (`png.h:668`). -/
def colorTypeRgb : UInt8 := 2

/-- `PNG_COLOR_TYPE_GRAY_ALPHA` (`png.h:670`). -/
def colorTypeGrayAlpha : UInt8 := 4

/-- `PNG_COLOR_TYPE_RGB_ALPHA` (`png.h:669`). -/
def colorTypeRgbAlpha : UInt8 := 6

/-- `PNG_ROWBYTES(pixel_bits, width)` (`pngpriv.h:754-757`): the bytes of a row of `width` pixels
of `pixel_bits` bits, in `size_t`. -/
def rowBytes (pixelBits : UInt8) (width : UInt32) : UInt64 :=
  if pixelBits ≥ 8 then
    width.toUInt64 * (pixelBits.toUInt64 >>> 3)
  else
    ((width.toUInt64 * pixelBits.toUInt64) + 7) >>> 3

/-- `png_check_IHDR` (`png.c:1960-2122`): the tests on the header's fields, each failure a
warning, then one error if any failed. The user limits are `png_struct`'s
(`png.c:2012`, `png.c:2034`). -/
def checkIHDR {I : Zlib.Impl} (width height : UInt32) (bitDepth colorType interlaceType
    compressionType filterType : UInt8) : M I Unit := do
  let mut error := false
  -- Check for width and height valid values (`png.c:1968-2070`).
  if width == 0 then
    warning "Image width is zero in IHDR"
    error := true
  if width > uint31Max then
    warning "Invalid image width in IHDR"
    error := true
  -- `PNG_SIZE_MAX - 48 - 1` over 8, less 1 (`png.c:1989-1995`).
  if ((width + 7).toUInt64 &&& ~~~(7 : UInt64)) > (((0xffffffffffffffff - 48 - 1) / 8) - 1) then
    warning "Image width is too large for this architecture"
    error := true
  if width > (← get).userWidthMax then
    warning "Image width exceeds user limit in IHDR"
    error := true
  if height == 0 then
    warning "Image height is zero in IHDR"
    error := true
  if height > uint31Max then
    warning "Invalid image height in IHDR"
    error := true
  if height > (← get).userHeightMax then
    warning "Image height exceeds user limit in IHDR"
    error := true
  -- Check other values (`png.c:2068-2122`).
  if bitDepth != 1 && bitDepth != 2 && bitDepth != 4 && bitDepth != 8 && bitDepth != 16 then
    warning "Invalid bit depth in IHDR"
    error := true
  if colorType == 1 || colorType == 5 || colorType > 6 then
    warning "Invalid color type in IHDR"
    error := true
  if (colorType == colorTypePalette && bitDepth > 8) ||
      ((colorType == colorTypeRgb || colorType == colorTypeGrayAlpha ||
        colorType == colorTypeRgbAlpha) && bitDepth < 8) then
    warning "Invalid color type/bit depth combination in IHDR"
    error := true
  if interlaceType ≥ 2 then
    warning "Unknown interlace method in IHDR"
    error := true
  if compressionType != 0 then
    warning "Unknown compression method in IHDR"
    error := true
  -- `PNG_MNG_FEATURES_SUPPORTED` is on (`png.c:2089-2108`).
  if (← get).mode &&& Mode.havePngSignature != 0 && mngFeaturesPermitted != 0 then
    warning "MNG features are not allowed in a PNG datastream"
  if filterType != 0 then
    if !(mngFeaturesPermitted &&& flagMngFilter64 != 0 && filterType == intrapixelDifferencing &&
        (← get).mode &&& Mode.havePngSignature == 0 &&
        (colorType == colorTypeRgb || colorType == colorTypeRgbAlpha)) then
      warning "Unknown filter method in IHDR"
      error := true
    if (← get).mode &&& Mode.havePngSignature != 0 then
      warning "Invalid filter method in IHDR"
      error := true
  if error then
    State.error "Invalid IHDR data"

/-- `png_set_IHDR` (`pngset.c:434-472`): stores the header in the info struct, checks it with
`checkIHDR`, then computes the channels, the pixel depth and the row bytes of the info struct. A
failed check leaves the fields stored and the others as they were. -/
def setIHDR {I : Zlib.Impl} (width height : UInt32) (bitDepth colorType interlaceType
    compressionType filterType : UInt8) : M I Unit := do
  modify fun s => { s with
    infoWidth := width, infoHeight := height, infoBitDepth := bitDepth,
    infoColorType := colorType, infoCompressionType := compressionType,
    infoFilterType := filterType, infoInterlaceType := interlaceType }
  checkIHDR width height bitDepth colorType interlaceType compressionType filterType
  -- `PNG_COLOR_MASK_COLOR` is 2 and `PNG_COLOR_MASK_ALPHA` is 4 (`png.h:660-663`).
  let mut channels : UInt8 :=
    if colorType == colorTypePalette then 1
    else if colorType &&& 2 != 0 then 3
    else 1
  if colorType &&& 4 != 0 then
    channels := channels + 1
  let pixelDepth := channels * bitDepth
  modify fun s => { s with
    infoChannels := channels, infoPixelDepth := pixelDepth,
    infoRowbytes := rowBytes pixelDepth width }

/-- `png_handle_IHDR` (`pngrutil.c:907-980`): the chunk's 13 bytes, its header fields kept in the
`png_struct`, then `setIHDR`. The length is checked by the caller (`pngpread.c:240-243`) and not
used. -/
def handleIHDR {I : Zlib.Impl} (_length : UInt32) : M I HandleResult := do
  modify fun s => { s with mode := s.mode ||| Mode.haveIhdr }
  let buf ← crcRead 13
  let _ ← crcFinish 0
  let width ← getUint31 buf 0
  let height ← getUint31 buf 4
  let bitDepth := byteAt buf 8
  let colorType := byteAt buf 9
  let compressionType := byteAt buf 10
  let filterType := byteAt buf 11
  let interlaceType := byteAt buf 12
  -- Set internal variables (`pngrutil.c:933-941`).
  modify fun s => { s with
    width := width, height := height, bitDepth := bitDepth, interlaced := interlaceType,
    colorType := colorType, filterType := filterType, compressionType := compressionType }
  -- Find number of channels (`pngrutil.c:943-964`); an invalid colour type is left to `setIHDR`.
  let channels : UInt8 :=
    if colorType == colorTypeRgb then 3
    else if colorType == colorTypeGrayAlpha then 2
    else if colorType == colorTypeRgbAlpha then 4
    else 1
  -- Set up other useful info (`pngrutil.c:966-967`).
  let pixelDepth := bitDepth * channels
  modify fun s => { s with
    channels := channels, pixelDepth := pixelDepth, rowbytes := rowBytes pixelDepth width }
  setIHDR width height bitDepth colorType interlaceType compressionType filterType
  return HandleResult.ok

end Png.Oracle.Ihdr
