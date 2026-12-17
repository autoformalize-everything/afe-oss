import Mathlib

/-!
# PNG: the image header

The 13 data bytes of an IHDR chunk (`png-3.md §11.2.1`) as a `Header`, the parser `parse` that
accepts exactly the valid ones, and the sizes derived from a header: `Header.channels`,
`Header.bitsPerPixel` and `Header.rowBytes`.

A header is valid when (`png-3.md §11.2.1`) it has 13 bytes; width and height are four-byte
integers (`png-3.md §7.1`) in `1 .. 2^31 - 1` ("Zero is an invalid value", and a PNG four-byte
unsigned integer is limited to `2^31 - 1`); the colour type and bit depth are one of Table 12
(type 0 with 1, 2, 4, 8, 16; type 2 with 8, 16; type 3 with 1, 2, 4, 8; types 4 and 6 with 8,
16); the compression method is 0, the filter method is 0, and the interlace method is 0 or 1.

libpng accepts and rejects the same headers, so there is no `Quirks` argument. `png_handle_IHDR`
reads width and height with `png_get_uint_31` (`pngrutil.c:924-925`), which fails above `2^31 - 1`
(`pngrutil.c:41-47`), and `png_check_IHDR` (`png.c:1960-2122`) rejects a zero width
(`png.c:1969-1973`) or height (`png.c:2021-2025`), a depth other than 1, 2, 4, 8, 16
(`png.c:2044-2049`), a colour type other than 0, 2, 3, 4, 6 (`png.c:2051-2056`), a palette image
deeper than 8 or a truecolour or alpha image shallower than 8 (`png.c:2058-2065`),
an interlace method of 2 or more (`png.c:2067-2071`), a compression method other than 0
(`png.c:2073-2077`) and a filter method other than 0 (`png.c:2113-2117`; a build with
`PNG_MNG_FEATURES_SUPPORTED` runs `png.c:2079-2111` instead); all of them end in
`png_error` at `png.c:2121`. Two further checks are configuration, not the format, and are not
modelled: the application's limits on width and height (`png.c:2011-2019`,
`png.c:2033-2041`, default 1,000,000 in `pnglibconf.h`) and the filter method 64 that
`png_permit_mng_features` allows for a datastream without a PNG signature (`png.c:2093-2111`).
The check that a row fits in `size_t` (`png.c:1989-2009`) cannot fail for a width below `2^31`
on a 64-bit build.

The structure `Png.Spec.Header` is declared in `namespace Png.Spec` and its functions in
`Png.Spec.Header`, so that no declaration is `Png.Spec.Header.Header` (`linter.dupNamespace`).

Choices: the fields are `Nat`s, as the task fixes, so a `Header` can hold values `parse` never
returns; `parse` is the only place validity is decided. `parse` matches the byte list against a
13-element pattern, so a list of any other length is rejected. `Header.rowBytes` is
`(w * bitsPerPixel + 7) / 8` (`png-3.md §7.2`: samples are packed without wasted bits and every
scanline begins on a byte boundary), without the filter byte. libpng's `PNG_ROWBYTES`
(`pngpriv.h:754-757`) multiplies the width by `bits / 8` when `bits >= 8`; that is the same number,
because then `bits` is a multiple of 8.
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

/-- The number of samples per pixel of a header: 1, 3, 1, 2, 4 for colour types 0, 2, 3, 4, 6
(`png-3.md §11.2.1`, Table 12). -/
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
(`png-3.md §7.2`). -/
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
