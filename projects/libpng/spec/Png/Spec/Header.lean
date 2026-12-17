import Mathlib

/-!
# PNG: the image header

The 13 data bytes of an IHDR chunk (`png-3.md §11.2.1`) as a `Header`, the parser `parse` that
accepts exactly the valid ones, and the sizes derived from a header: `Header.channels`,
`Header.bitsPerPixel` and `Header.rowBytes`.

A valid IHDR payload has exactly 13 bytes (`png-3.md §11.2.1`). Its dimensions are big-endian
four-byte integers in `1 .. 2^31 - 1` (`png-3.md §7.1`, `png-3.md §11.2.1`). Table 12 permits
depths 1, 2, 4, 8 and 16 for colour type 0, depths 1, 2, 4 and 8 for type 3, and depths 8 and 16
for types 2, 4 and 6. Compression and filter methods are both 0, and interlace is 0 or 1.

The project uses libpng's `scripts/pnglibconf.h.prebuilt`, which enables progressive, sequential
and simplified reading as well as `PNG_MNG_FEATURES_SUPPORTED` and `PNG_SET_USER_LIMITS_SUPPORTED`.
With 64-bit `size_t`, dimensions within the configured limits, and MNG permissions clear,
the readers apply the standard's IHDR payload length and field rules. The parser therefore
needs no `Quirks` argument.

- The progressive reader, entered through `png_process_data` (`pngpread.c:49-61`), uses
  `png_push_read_chunk` (`pngpread.c:121-124`) to require exactly 13 bytes before dispatching
  IHDR (`pngpread.c:240-246`).
- The sequential reader's `png_read_info` (`pngread.c:136-137`) dispatches IHDR to the shared
  `png_handle_chunk`. The IHDR table entry sets both length bounds to 13 (`pngrutil.c:3050`).
  The dispatcher checks those bounds (`pngrutil.c:3163-3164`, `pngrutil.c:3189-3199`) and
  reports a fatal error for a length mismatch because IHDR is critical (`pngrutil.c:3207-3210`).
- The simplified API's `png_image_read_header` (`pngread.c:1278-1287`) calls `png_read_info`.

For all three paths, `png_handle_IHDR` reads both dimensions with `png_get_uint_31`
(`pngrutil.c:924-925`), which fails above `2^31 - 1` (`pngrutil.c:41-46`). The handler calls
`png_set_IHDR` (`pngrutil.c:972-976`), which calls `png_check_IHDR` (`pngset.c:453-455`).
That check rejects zero dimensions (`png.c:1969-1973`, `png.c:2021-2025`), unsupported depths
and colour types (`png.c:2044-2056`), indexed depths above 8 and truecolour or alpha depths below 8
(`png.c:2058-2065`), interlace methods 2 and above (`png.c:2067-2071`), and nonzero compression
methods (`png.c:2073-2077`). With MNG permissions clear, it rejects nonzero filter methods
(`png.c:2093-2110`). The common fatal exit for failures recorded in `png_check_IHDR` is
`png_error` (`png.c:2121`).

Application settings govern the extra dimension checks (`png.c:2011-2019`, `png.c:2033-2041`).
Both limits default to 1,000,000 in the prebuilt configuration (`png.c:275-277` initializes them
from the macros). The row size bound (`png.c:1989-2009`) is satisfied for PNG widths when
`size_t` is 64 bits (`png.h:649`). In the MNG-enabled build, the filter-method check allows
method 64 for RGB or RGBA only when `PNG_FLAG_MNG_FILTER_64` is permitted and
`PNG_HAVE_PNG_SIGNATURE` is clear (`png.c:2093-2110`). Applications opt in through
`png_permit_mng_features` (`pngset.c:1557-1566`). The progressive signature check leaves the
mode bit clear even after a successful comparison (`pngpread.c:148-178`). The sequential
signature check sets it when fewer than three signature bytes were previously checked
(`pngrutil.c:120-144`). The parser models the format's bounds and methods, with those
application settings left to reader configuration.

The structure `Png.Spec.Header` is declared in `namespace Png.Spec` and its functions in
`Png.Spec.Header`, so that no declaration is `Png.Spec.Header.Header` (`linter.dupNamespace`).

The `Nat` fields let the size functions use ordinary arithmetic, and `parse` enforces validity
when reading a payload. `Header.rowBytes` is `(w * bitsPerPixel + 7) / 8` because pixels are packed
and scanlines start on byte boundaries (`png-3.md §7.2`). The filter byte precedes those bytes
(`png-3.md §7.3`). For valid colour and depth pairs with at least eight bits per pixel, the pixel
size is a multiple of eight, so libpng's `PNG_ROWBYTES` (`pngpriv.h:754-757`) gives the same size
by dividing the pixel size by eight before multiplying. For smaller pixel sizes it rounds up
after multiplying.
-/

namespace Png.Spec

/-- The fields of an IHDR chunk (`png-3.md §11.2.1`), as numbers; `parse` returns only valid
ones. -/
structure Header where
  /-- Width in pixels. -/
  width : Nat
  /-- Height in pixels. -/
  height : Nat
  /-- Bits per sample, or per palette index for colour type 3. -/
  bitDepth : Nat
  /-- Colour type: 0, 2, 3, 4 or 6. -/
  colorType : Nat
  /-- Compression method: 0. -/
  compressionMethod : Nat
  /-- Filter method: 0. -/
  filterMethod : Nat
  /-- Interlace method: 0 (none) or 1 (Adam7). -/
  interlaceMethod : Nat
  deriving DecidableEq, Repr

namespace Header

/-- The number of samples or palette indices per pixel. Colour types 0, 2, 3, 4 and 6 have
1, 3, 1, 2 and 4 respectively (`png-3.md §11.2.1`, Table 12). -/
def channels (h : Header) : Nat :=
  match h.colorType with
  | 0 => 1
  | 2 => 3
  | 3 => 1
  | 4 => 2
  | _ => 4

/-- The bits per pixel of a header: its channels times its bit depth (`png-3.md §7.2`). -/
def bitsPerPixel (h : Header) : Nat :=
  h.channels * h.bitDepth

/-- The bytes of a scanline of `w` pixels of a header's image, without the filter byte
(`png-3.md §7.2`, `png-3.md §7.3`). -/
def rowBytes (h : Header) (w : Nat) : Nat :=
  (w * h.bitsPerPixel + 7) / 8

/-- Whether a colour type and a bit depth go together (`png-3.md §11.2.1`, Table 12). -/
def validDepth (colorType bitDepth : Nat) : Bool :=
  match colorType with
  | 0 => bitDepth ∈ [1, 2, 4, 8, 16]
  | 2 => bitDepth ∈ [8, 16]
  | 3 => bitDepth ∈ [1, 2, 4, 8]
  | 4 => bitDepth ∈ [8, 16]
  | 6 => bitDepth ∈ [8, 16]
  | _ => false

/-- The big-endian value of four bytes (`png-3.md §7.1`). -/
def uint32 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat

/-- The header in the 13 data bytes of an IHDR chunk (`png-3.md §11.2.1`), or `none` when the
chunk is invalid: not 13 bytes, a width or height outside `1 .. 2^31 - 1`, a colour type and bit
depth that do not go together, a compression or filter method other than 0, or an interlace
method other than 0 and 1. -/
def parse : List UInt8 → Option Header
  | [w0, w1, w2, w3, h0, h1, h2, h3, depth, color, compression, filter, interlace] =>
    let width := uint32 w0 w1 w2 w3
    let height := uint32 h0 h1 h2 h3
    if 1 ≤ width ∧ width < 2 ^ 31 ∧ 1 ≤ height ∧ height < 2 ^ 31 ∧
        validDepth color.toNat depth.toNat ∧ compression = 0 ∧ filter = 0 ∧ interlace ≤ 1 then
      some { width, height, bitDepth := depth.toNat, colorType := color.toNat,
             compressionMethod := 0, filterMethod := 0, interlaceMethod := interlace.toNat }
    else none
  | _ => none

end Header

end Png.Spec
