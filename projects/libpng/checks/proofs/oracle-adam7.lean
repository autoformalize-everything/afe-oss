import Png.Proofs.OracleAdam7

/-!
What task `libpng/proofs/oracle-adam7` proves: libpng's stepping through the passes is the spec's.
`visited` is pinned to the oracle: `png_read_start_row` on the header state of a `w` x `h` eight-bit grey
interlaced image, then `png_read_push_finish_row` after each row, recording `(pass, row_number)` before
each call until `pass` is 7. The fields are `png_struct`'s, named and typed as `libpng/oracle/state` says.
-/

open Png.Oracle.Zlib (stored)
open Png.Oracle.State Png.Oracle.Rows
open Png.Proofs.OracleAdam7

#check (headerState : Nat → Nat → PngStruct stored)
#check (stepsFrom : Nat → PngStruct stored → List (Nat × Nat))
#check (visited : Nat → Nat → List (Nat × Nat))

/- The header fields `png_handle_IHDR` sets, on a new read struct; no transformation is set. -/
example (w h : Nat) :
    headerState w h =
      { PngStruct.init stored {} with
        width := w.toUInt32, height := h.toUInt32, bitDepth := 8, colorType := 0, interlaced := 1,
        channels := 1, pixelDepth := 8, rowbytes := w.toUInt64 } :=
  headerState_def w h

example (st : PngStruct stored) : stepsFrom 0 st = [] := stepsFrom_zero st

example (n : Nat) (st : PngStruct stored) :
    stepsFrom (n + 1) st =
      if 7 ≤ st.pass.toNat then []
      else (st.pass.toNat, st.rowNumber.toNat) :: stepsFrom n (run readPushFinishRow st).2 :=
  stepsFrom_succ n st

/- `2 * h + 7` calls are more than an image of height `h` has rows. -/
example (w h : Nat) :
    visited w h = stepsFrom (2 * h + 7) (run readStartRow (headerState w h)).2 :=
  visited_def w h

example (w h : Nat) (hw : 0 < w) (hw' : w < 2 ^ 31) (hh : 0 < h) (hh' : h < 2 ^ 31) :
    visited w h = (List.range 7).flatMap fun p =>
      if Png.Spec.Adam7.passWidth w p = 0 ∨ Png.Spec.Adam7.passHeight h p = 0 then []
      else (List.range (Png.Spec.Adam7.passHeight h p)).map fun r => (p, r) :=
  visited_eq_spec w h hw hw' hh hh'
