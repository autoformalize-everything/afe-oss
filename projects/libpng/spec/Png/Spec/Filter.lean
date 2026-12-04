import Mathlib.Data.List.Basic

/-!
# PNG: the five filters (reconstruction)

Reconstruction of filtered scanlines, filter method 0 (`png-3.md §9.1`-`§9.4`, `png-3.md §7.3`):
the filter type byte at the start of each scanline selects one of None, Sub, Up, Average and
Paeth (`png-3.md §9.2`, Table 11), applied to bytes, not pixels, whatever the bit depth, with
arithmetic modulo 256. `bpp` is the number of bytes per complete pixel rounded up to one
(`bytesPerPixel`), so for bit depths below 8 the byte `a` is the byte before `x`.

libpng and the standard agree on the filters, so nothing here takes a `Quirks` argument.
libpng's `png_read_filter_row_*` (`pngrutil.c:3962-4177`) reconstruct in place with the same
rules; the oracle mirrors them and the proofs relate them to this module.

Choices and edge cases settled here:

* `paeth` works on natural numbers and computes `p = a + b - c` exactly, in `Int`, as
  `png-3.md §9.4` requires ("without overflow"); ties go to `a`, then `b`, then `c`.
* `unfilterRow` recurses on the list of filtered bytes, carrying a window of the last `bpp`
  reconstructed bytes (`a`) and of the `bpp` prior-row bytes before the current one (`c`);
  the window starts as zeros: bytes to the left of the first pixel are zero
  (`png-3.md §9.2`). `b` is read from `prior`. A `prior` shorter than `row` reads as zeros past
  its end, so `unfilterRow` fails only for a filter type above 4; callers pass the previous
  reconstructed scanline, or zeros of the row's length for the first row of an image or pass
  (`png-3.md §9.2`). `bpp = 0` does not occur (`bytesPerPixel` of a positive pixel size is at
  least 1) and would mean no left neighbour.
* A filter type above 4 is an error (`png-3.md §13.1`: "an invalid value for a row filter");
  libpng stops with "bad adaptive filter value" in the progressive reader
  (`pngpread.c:627`) and the sequential one (`pngread.c:456`), whatever the row's other bytes.
* `unfilter` fails if `data` is not exactly `rows` scanlines of a filter byte and `rowBytes`
  bytes, or if any row fails. `rows = 0` (an empty pass, `png-3.md §9.1`) has no filter bytes,
  so only the empty `data` is accepted, and `rowBytes = 0` is not special-cased: each row is
  then just its filter byte, which is checked.
-/

namespace Png.Spec.Filter

/-- The number of bytes per complete pixel, rounded up to one, for a pixel of `bitsPerPixel` bits
(`png-3.md §9.2`: `a` is the byte of the pixel before, or the byte before when the depth is
below 8). -/
def bytesPerPixel (bitsPerPixel : Nat) : Nat :=
  (bitsPerPixel + 7) / 8

/-- The Paeth predictor of `a` (left), `b` (above) and `c` (upper left): the one nearest to
`a + b - c`, ties in the order `a`, `b`, `c` (`png-3.md §9.4`). -/
def paeth (a b c : Nat) : Nat :=
  let p : Int := (a : Int) + b - c
  let pa := (p - a).natAbs
  let pb := (p - b).natAbs
  let pc := (p - c).natAbs
  if pa ≤ pb ∧ pa ≤ pc then a else if pb ≤ pc then b else c

/-- The reconstruction `Recon(x)` of the filtered byte `x` under filter type `ft` (0 to 4), given
the reconstructed byte `a` to the left, the byte `b` above and the byte `c` above the left one;
modulo 256 (`png-3.md §9.2`, Table 11; the average takes the floor of the sum, `png-3.md §9.3`).
A type above 4 leaves `x` unchanged; `unfilterRow` rejects it before. -/
def reconByte (ft : UInt8) (x a b c : UInt8) : UInt8 :=
  if ft = 1 then x + a
  else if ft = 2 then x + b
  else if ft = 3 then x + UInt8.ofNat ((a.toNat + b.toNat) / 2)
  else if ft = 4 then x + UInt8.ofNat (paeth a.toNat b.toNat c.toNat)
  else x

/-- Reconstructs the filtered bytes `row` of one scanline under filter type `ft` (0 to 4):
`aw` holds the last `bpp` reconstructed bytes, oldest first, `cw` the `bpp` bytes of `prior`
before the current one, and `prior` is the rest of the previous reconstructed scanline. -/
def unfilterBytes (bpp : Nat) (ft : UInt8) :
    (aw cw prior row : List UInt8) → List UInt8
  | _, _, _, [] => []
  | aw, cw, prior, x :: row =>
    let a := aw.headD 0
    let c := cw.headD 0
    let b := prior.headD 0
    let r := reconByte ft x a b c
    r :: unfilterBytes bpp ft ((aw ++ [r]).drop 1) ((cw ++ [b]).drop 1) prior.tail row

/-- The reconstruction of one scanline (without its filter byte) `row` under filter type `ft`
from the previous reconstructed scanline `prior` (all zeros of the same length for the first
row of an image or pass); `none` for a filter type above 4 (`png-3.md §9.2`, `§13.1`). -/
def unfilterRow (bpp : Nat) (ft : UInt8) (prior row : List UInt8) : Option (List UInt8) :=
  if ft ≤ 4 then
    some (unfilterBytes bpp ft (List.replicate bpp 0) (List.replicate bpp 0) prior row)
  else none

/-- The scanlines of `rows` rows of `data`, each a filter byte and `rowBytes` filtered bytes,
reconstructed one after the other from `prior`, the previous reconstructed scanline; `none`
if `data` has other than that length or a filter type is above 4. -/
def unfilterRows (rowBytes : Nat) (bpp : Nat) :
    (rows : Nat) → (prior data : List UInt8) → Option (List (List UInt8))
  | 0, _, data => if data = [] then some [] else none
  | _ + 1, _, [] => none
  | n + 1, prior, ft :: data =>
    if rowBytes ≤ data.length then
      match unfilterRow bpp ft prior (data.take rowBytes) with
      | none => none
      | some r => (unfilterRows rowBytes bpp n r (data.drop rowBytes)).map (r :: ·)
    else none

/-- All `rows` scanlines of an image or pass, reconstructed from `data`, which is `rows` rows of
a filter byte and `rowBytes` filtered bytes; the first row's prior row is zeros
(`png-3.md §9.2`). `none` if the length of `data` is not `rows * (1 + rowBytes)` or a row's
filter type is above 4. -/
def unfilter (bpp rowBytes rows : Nat) (data : List UInt8) : Option (List (List UInt8)) :=
  unfilterRows rowBytes bpp rows (List.replicate rowBytes 0) data

/-! ### Examples -/

/- The widths of a pixel, in bytes. -/
example : bytesPerPixel 1 = 1 ∧ bytesPerPixel 8 = 1 ∧ bytesPerPixel 24 = 3 ∧
    bytesPerPixel 64 = 8 := by decide

/- The Paeth predictor and its ties: `a` over `b` over `c` (`png-3.md §9.4`). -/
example : paeth 5 5 5 = 5 := by decide
example : paeth 10 20 10 = 20 := by decide  -- p = 20: pa = 10, pb = 0, pc = 10: `b`
example : paeth 20 10 10 = 20 := by decide  -- p = 20: pa = 0, pb = 10, pc = 10: `a`
example : paeth 0 10 0 = 10 := by decide
example : paeth 0 3 1 = 3 := by decide     -- p = 2: pa = 2, pb = pc = 1: `b` over `c`
example : paeth 0 3 2 = 0 := by decide     -- p = 1: pa = pc = 1, pb = 2: `a` over `c`
example : paeth 3 0 1 = 3 := by decide     -- p = 2: pa = pc = 1, pb = 2: `a` over `c`
example : paeth 0 0 5 = 0 := by decide     -- p = -5, exactly: pa = pb = 5 < pc = 10: `a`

/- Each filter type on a row. -/
example : unfilterRow 1 0 [0, 0, 0] [7, 8, 9] = some [7, 8, 9] := by decide
example : unfilterRow 1 1 [0, 0, 0] [1, 1, 1] = some [1, 2, 3] := by decide
example : unfilterRow 1 2 [1, 2, 3] [10, 20, 30] = some [11, 22, 33] := by decide
example : unfilterRow 1 3 [10, 20] [2, 2] = some [7, 15] := by decide
example : unfilterRow 1 4 [10, 20] [1, 1] = some [11, 21] := by decide
/- Three bytes per pixel: `a` is the byte three back. -/
example : unfilterRow 3 4 [1, 2, 3, 4, 5, 6] [1, 1, 1, 1, 1, 1] = some [2, 3, 4, 5, 6, 7] := by
  decide
example : unfilterRow 3 1 [0, 0, 0, 0, 0, 0] [1, 2, 3, 1, 1, 1] = some [1, 2, 3, 2, 3, 4] := by
  decide
/- Arithmetic is modulo 256. -/
example : unfilterRow 1 1 [0, 0] [200, 100] = some [200, 44] := by decide
/- A filter type above 4 is an error, for any bytes. -/
example : unfilterRow 1 5 [0, 0] [1, 2] = none := by decide
example : unfilterRow 1 255 [] [] = none := by decide

/- Whole images: the first row's prior is zeros; a wrong length is an error. -/
example : unfilter 1 2 2 [0, 16, 32, 0, 48, 64] = some [[16, 32], [48, 64]] := by decide
example : unfilter 1 2 2 [1, 1, 1, 2, 1, 1] = some [[1, 2], [2, 3]] := by decide
example : unfilter 1 2 2 [0, 16, 32, 0, 48] = none := by decide
example : unfilter 1 2 2 [0, 16, 32, 0, 48, 64, 0] = none := by decide
example : unfilter 1 2 2 [0, 16, 32, 5, 48, 64] = none := by decide
example : unfilter 1 2 0 [] = some [] := by decide
example : unfilter 1 2 0 [0] = none := by decide

end Png.Spec.Filter
