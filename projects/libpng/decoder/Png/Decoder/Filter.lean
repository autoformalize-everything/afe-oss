/-!
# PNG decoder: the five filters (reconstruction)

The reconstruction of filtered scanlines, filter method 0, as a decoder runs it
(`png-3.md §9.1`-`§9.4`, `png-3.md §7.3`): the filter type byte at the start of each scanline
selects None, Sub, Up, Average or Paeth (`png-3.md §9.2`, Table 11), applied to bytes, not
pixels, whatever the bit depth, with arithmetic modulo 256. The public functions have the names
and types of `Png.Spec.Filter` so that `Png.Proofs` can state `decoder = spec` plainly; nothing
here takes a `Quirks` argument, because libpng and the standard agree on the filters.

What is chosen here, for speed and for simple proofs:

* `unfilterBytes` is tail recursive over the filtered bytes of the row and carries the left
  neighbours instead of indexing: `aw`, the last `bpp` reconstructed bytes (oldest first), and
  `cw`, the `bpp` bytes of the prior row before the current one, both starting as zeros (bytes
  to the left of the first pixel are zero, `png-3.md §9.2`); `prior` is consumed in step, so `b`
  is its head. The reconstructed bytes are collected in reverse in an accumulator, reversed at
  the end, so the result is `acc.reverse ++ (the rest)` at every step.
* A `prior` shorter than the row reads as zeros past its end, so `unfilterRow` fails only for a
  filter type above 4 (`png-3.md §13.1`: "an invalid value for a row filter"). Callers pass the
  previous reconstructed scanline, or zeros of the row's length for the first row of an image or
  pass (`png-3.md §9.2`).
* `unfilterRows` is tail recursive over the rows, collecting them in reverse. `unfilter` fails if
  `data` is not exactly `rows` scanlines of a filter byte and `rowBytes` bytes, or if a row
  fails; `rows = 0` (an empty pass, `png-3.md §9.1`) accepts only the empty `data`.
* `paeth` computes `p = a + b - c` exactly, in `Int` (`png-3.md §9.4`: "without overflow"), ties
  going to `a`, then `b`, then `c`.
-/

namespace Png.Decoder.Filter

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
the reconstructed byte `a` to the left, the byte `b` above and the byte `c` above the left one,
modulo 256 (`png-3.md §9.2`, Table 11; the average takes the floor of the sum, `png-3.md §9.3`).
A type above 4 leaves `x` unchanged; `unfilterRow` rejects it before. -/
def reconByte (ft : UInt8) (x a b c : UInt8) : UInt8 :=
  if ft = 1 then x + a
  else if ft = 2 then x + b
  else if ft = 3 then x + UInt8.ofNat ((a.toNat + b.toNat) / 2)
  else if ft = 4 then x + UInt8.ofNat (paeth a.toNat b.toNat c.toNat)
  else x

/-- The loop of `unfilterRow`: reconstructs the filtered bytes `row` under filter type `ft`,
with `aw` the last `bpp` reconstructed bytes (oldest first), `cw` the `bpp` bytes of the prior
row before the current one, `prior` the rest of the prior row, and `acc` the bytes reconstructed
so far, newest first; the result is the whole reconstruction in order. -/
def unfilterLoop (ft : UInt8) :
    (aw cw prior row acc : List UInt8) → List UInt8
  | _, _, _, [], acc => acc.reverse
  | aw, cw, prior, x :: row, acc =>
    let a := aw.headD 0
    let c := cw.headD 0
    let b := prior.headD 0
    let r := reconByte ft x a b c
    unfilterLoop ft ((aw ++ [r]).drop 1) ((cw ++ [b]).drop 1) prior.tail row (r :: acc)

/-- The reconstruction of one scanline (without its filter byte) `row` under filter type `ft`
from the previous reconstructed scanline `prior` (all zeros of the same length for the first
row of an image or pass); `none` for a filter type above 4 (`png-3.md §9.2`, `§13.1`). -/
def unfilterRow (bpp : Nat) (ft : UInt8) (prior row : List UInt8) : Option (List UInt8) :=
  if ft ≤ 4 then
    some (unfilterLoop ft (List.replicate bpp 0) (List.replicate bpp 0) prior row [])
  else none

/-- The loop of `unfilter`: the `rows` scanlines left in `data`, each a filter byte and
`rowBytes` filtered bytes, reconstructed from `prior`, the previous reconstructed scanline;
`acc` holds the scanlines reconstructed so far, last first; `none` if `data` has other than
that length or a filter type is above 4. -/
def unfilterRows (rowBytes bpp : Nat) :
    (rows : Nat) → (prior data : List UInt8) → (acc : List (List UInt8)) →
      Option (List (List UInt8))
  | 0, _, data, acc => if data.isEmpty then some acc.reverse else none
  | _ + 1, _, [], _ => none
  | n + 1, prior, ft :: data, acc =>
    if rowBytes ≤ data.length then
      match unfilterRow bpp ft prior (data.take rowBytes) with
      | none => none
      | some r => unfilterRows rowBytes bpp n r (data.drop rowBytes) (r :: acc)
    else none

/-- All `rows` scanlines of an image or pass, reconstructed from `data`, which is `rows` rows of
a filter byte and `rowBytes` filtered bytes; the first row's prior row is zeros
(`png-3.md §9.2`). `none` if the length of `data` is not `rows * (1 + rowBytes)` or a row's
filter type is above 4. -/
def unfilter (bpp rowBytes rows : Nat) (data : List UInt8) : Option (List (List UInt8)) :=
  unfilterRows rowBytes bpp rows (List.replicate rowBytes 0) data []

end Png.Decoder.Filter
