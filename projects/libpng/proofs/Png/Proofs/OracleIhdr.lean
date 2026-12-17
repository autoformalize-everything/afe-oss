import Png.Oracle.Ihdr
import Png.Spec.Header
import Png.Proofs.OracleIhdr.Check
import Png.Proofs.OracleIhdr.Numbers
import Png.Proofs.OracleIhdr.Run

/-!
# Proofs: libpng's IHDR check accepts what the standard allows

`png_check_IHDR` (`png.c:1960-2122`), as the oracle mirrors it (`Png.Oracle.Ihdr.checkIHDR`),
returns without an error exactly for the headers of `png-3.md §11.2.1` within the user limits.

It is stated for the default `pnglibconf.h` configuration (`scripts/pnglibconf.h.prebuilt`), where
`PNG_MNG_FEATURES_SUPPORTED` is on, so the filter-method test has its MNG branch
(`png.c:2079-2110`), and for the new read struct of the progressive reader
(`Png.Oracle.State.PngStruct.init` with the default `Config`):

* `png_create_png_struct` (`png.c:273-277`) zeroes the struct, so `mng_features_permitted` is 0
  unless the application calls `png_permit_mng_features` (`pngset.c:1557-1567`), and sets the user
  limits to `PNG_USER_WIDTH_MAX` and `PNG_USER_HEIGHT_MAX`, 1,000,000 each in
  `scripts/pnglibconf.h.prebuilt`;
* `png_create_read_struct_2` (`pngread.c:50-52`) sets `mode` to `PNG_IS_READ_STRUCT`, and
  `png_push_read_sig` (`pngpread.c:147-178`) never adds `PNG_HAVE_PNG_SIGNATURE` to it.

The module defines `ihdrBytes` and proves `check_ihdr_ok_iff_spec`:

* `ihdrBytes w h bd ct cm fm il`: the 13 data bytes of an IHDR chunk with that width, height, bit
  depth, colour type, compression method, filter method and interlace method, in the datastream's
  order (`png-3.md §11.2.1`), the width and the height as four-byte integers in network byte order
  (`png-3.md §7.1`).
* `check_ihdr_ok_iff_spec`: for every `w h : UInt32` and `bd ct il cm fm : UInt8`, `checkIHDR w h
  bd ct il cm fm` run on a new read struct returns without an error exactly when `Png.Spec.Header.
  parse (ihdrBytes w h bd ct cm fm il)` is `some` and `w` and `h` are at most 1,000,000.

The arguments of `checkIHDR` are libpng's, in the order of `png_check_IHDR` (`png.c:1961-1964`):
the interlace method, then the compression method, then the filter method; `ihdrBytes` has the
datastream's order, compression, filter, interlace.

## What the proof does

Three steps, the first two in modules under `Png.Proofs.OracleIhdr`:

1. `Run` and `Check`: `checkIHDR` ends without an error exactly when none of the 13 tests of
   `png_check_IHDR` fires (`Check.checkIHDR_ok_iff`, `Check.TestsPass`), for every state that has
   the user limits and no signature in `mode` (`Run.Reads`). The proof follows the `error` flag
   test by test: the chain of tests is a chain of continuations, and each test is one application
   of `Run.Cont.stage`.
2. `Numbers`: with the user limits 1,000,000, the tests are the conditions of
   `Png.Spec.Header.parse` on numbers, and the limits (`Numbers.testsPass_iff`).
3. This module: `parse` of the bytes of `ihdrBytes` is `some` exactly when those conditions hold
   (`parse_ihdrBytes_isSome`), as `Png.Spec.Header.uint32` reads back the number that the four
   bytes of a `UInt32` stand for (`Numbers.uint32_bytes`).

## Edge cases and choices

* Width and height range over all of `UInt32`. Values from `2 ^ 31` on are invalid for the
  standard (`png-3.md §7.1`) and for libpng (`png.c:1975`, `png.c:2027`), and they are above the
  user limits as well. Zero is invalid for both (`png-3.md §11.2.1`, `png.c:1969`, `png.c:2021`).
* The row-size test (`png.c:1989-2009`) never fires in the 64-bit mirror (`Numbers.size_test`), so
  it has no counterpart on the standard's side.
* The filter method must be 0: with `mng_features_permitted` 0, the exemption of method 64
  (`png.c:2095-2099`) never applies, so a filter method other than 0 sets `error`
  (`png.c:2101-2102`).
* The theorem is stated for the zlib `Png.Oracle.Zlib.stored`, as `checks/proofs/oracle-ihdr.lean`
  fixes; `Check.checkIHDR_ok_iff` holds for every zlib `Png.Oracle.Zlib.Impl`, as the header tests
  do not touch the stream.
-/

namespace Png.Proofs.OracleIhdr

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Spec

/-- The 13 data bytes of an IHDR chunk (`png-3.md §11.2.1`) for a width, a height, a bit depth, a
colour type, a compression method, a filter method and an interlace method, in the datastream's
order: the width and the height as four-byte integers in network byte order, most significant byte
first (`png-3.md §7.1`), then one byte each. -/
def ihdrBytes (w h : UInt32) (bd ct cm fm il : UInt8) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8,
   (h >>> 24).toUInt8, (h >>> 16).toUInt8, (h >>> 8).toUInt8, h.toUInt8, bd, ct, cm, fm, il]

-- The width and the height most significant byte first, then the bit depth, the colour type and
-- the compression, filter and interlace methods, in the datastream's order (`png-3.md §11.2.1`).
example : ihdrBytes 0x01020304 0x05060708 16 6 0 0 1 =
    [1, 2, 3, 4, 5, 6, 7, 8, 16, 6, 0, 0, 1] := by decide

-- A 640 x 480 truecolour header with Adam7 interlacing is valid, and one with compression method
-- 1 is not.
example : (Header.parse (ihdrBytes 640 480 8 2 0 0 1)).isSome = true := by decide
example : (Header.parse (ihdrBytes 640 480 8 2 1 0 0)).isSome = false := by decide

/-- The spec parses the bytes of `ihdrBytes` exactly when the conditions of `png-3.md §11.2.1` hold:
a width and a height in `1 .. 2 ^ 31 - 1` (`png-3.md §7.1`), a bit depth that goes with the colour
type (Table 12), compression and filter methods 0, and an interlace method of 0 or 1. -/
theorem parse_ihdrBytes_isSome (w h : UInt32) (bd ct cm fm il : UInt8) :
    (Header.parse (ihdrBytes w h bd ct cm fm il)).isSome = true ↔
      (1 ≤ w.toNat ∧ w.toNat < 2 ^ 31 ∧ 1 ≤ h.toNat ∧ h.toNat < 2 ^ 31 ∧
        Header.validDepth ct.toNat bd.toNat = true ∧ cm = 0 ∧ fm = 0 ∧ il ≤ 1) := by
  simp only [ihdrBytes, Header.parse, Numbers.uint32_bytes]
  split
  · rename_i hc
    exact iff_of_true rfl hc
  · rename_i hc
    exact iff_of_false (by simp) hc

/-- libpng's IHDR check accepts what the standard allows, within the user limits: from a new read
struct, `png_check_IHDR` (`png.c:1960-2122`) returns without an error exactly when the spec parses
`ihdrBytes`, a valid IHDR payload (`png-3.md §11.2.1`), and the width and the height are at most
the user limits, 1,000,000. The arguments of `checkIHDR` are libpng's, interlace, compression,
filter; those of `ihdrBytes` the datastream's, compression, filter, interlace. -/
theorem check_ihdr_ok_iff_spec (w h : UInt32) (bd ct il cm fm : UInt8) :
    (Png.Oracle.State.run
        (Png.Oracle.Ihdr.checkIHDR w h bd ct il cm fm : Png.Oracle.State.M stored Unit)
        (Png.Oracle.State.PngStruct.init stored {})).1.toOption.isSome = true ↔
      ((Png.Spec.Header.parse (ihdrBytes w h bd ct cm fm il)).isSome = true ∧
        w ≤ 1000000 ∧ h ≤ 1000000) := by
  have hs : Run.Reads 1000000 1000000 (PngStruct.init stored {}) := ⟨rfl, rfl, by decide⟩
  rw [parse_ihdrBytes_isSome, ← Numbers.testsPass_iff,
    ← Check.checkIHDR_ok_iff 1000000 1000000 w h bd ct il cm fm _ hs]
  generalize (run (Png.Oracle.Ihdr.checkIHDR w h bd ct il cm fm : M stored Unit)
    (PngStruct.init stored {})).1 = r
  cases r with
  | error e => exact iff_of_false (by simp [Except.toOption]) (by intro hc; cases hc)
  | ok u => cases u; exact iff_of_true rfl rfl

end Png.Proofs.OracleIhdr
