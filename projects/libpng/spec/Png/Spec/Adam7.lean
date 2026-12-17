import Mathlib.Tactic.IntervalCases

/-!
# PNG: Adam7 interlacing

The seven passes of interlace method 1, Adam7 (`png-3.md §8.1`): which pixels of the image each
pass carries, the size of each pass's reduced image, where a pixel of a reduced image lies in the
whole image, and the image put back together from the seven reduced images.

## What the standard says

The pass of each pixel is given by an 8-by-8 pattern repeated over the image from its upper left
corner (`pattern`, copied from `png-3.md §8.1`). Within a pass, the selected pixels are sent left
to right and the selected scanlines top to bottom, so the reduced image of a pass is the grid of
pixels at columns `xStart, xStart + xStep, …` and rows `yStart, yStart + yStep, …` that lie inside
the image; every scanline of a pass has the same number of pixels. A pass can be empty: in an
image of fewer than five columns or fewer than five rows some passes have no pixel
(`png-3.md §8.1`), and an empty reduced image has no filter type bytes (`png-3.md §13.10`).

## Pass numbers

Passes are numbered 0 to 6 here, where the standard numbers them 1 to 7: pass `p` here is the
standard's pass `p + 1`. This is libpng's numbering (`png_ptr->pass`, which indexes the tables
`png_pass_start` (`pngrutil.c:29`), `png_pass_inc` (`pngrutil.c:31`), `png_pass_ystart`
(`pngrutil.c:33`) and `png_pass_yinc` (`pngrutil.c:35`) of the sequential reader, and the same
tables of the progressive reader, `pngpread.c:38-44`), and that of the `PNG_PASS_START_ROW` and
`PNG_PASS_START_COL` macros (`png.h:2684-2685`) of the public API.

## What libpng does with an empty pass

libpng skips a pass whose reduced image has no column or no row, so that it reads no scanline,
and no filter type byte, for it: the sequential reader (`png_read_row`) in `png_read_finish_row`
(`pngrutil.c:4361-4409`), the progressive reader (`png_process_data`) in
`png_read_push_finish_row` (`pngpread.c:838-881`). Both compute the pass sizes as `passWidth` and
`passHeight` do, `(width + inc - 1 - start) / inc` (`pngrutil.c:4385-4395`,
`pngpread.c:865-876`). That holds when libpng hands the application the reduced images;
when the application asks libpng to de-interlace (`png_set_interlace_handling`, the
`PNG_INTERLACE` transformation) both readers stop the search at the next pass
(`pngrutil.c:4398-4399`, `pngpread.c:870-871`), the progressive reader after stepping over pass
1, 3 or 5 when the image is too narrow to have a pixel in it (`pngpread.c:854-857`): that is
the oracle's business, not this module's, which is about the datastream.

## Choices made here

* The functions take and return `Nat`s. There is no pass 7 or above: `passWidth` and
  `passHeight` are 0 for such a pass (`passWidth_of_le`, `passHeight_of_le`), and `passParams`
  gives it all zeros, a value nothing reads. Pass 6, the last, is not the fallback, so that a
  wrong pass number shows up as an empty pass and not as a copy of pass 6.
* The pass sizes are written as libpng computes them, not as a count of the positions in the
  image: `lt_passWidth_iff` and `lt_passHeight_iff` prove that pixel `i` of a pass exists exactly
  when its column lies inside the image, and row `j` exactly when its row does.
* The pass of a position is read off the standard's pattern (`passOf`), not computed from
  `passParams`, so that the two descriptions of `png-3.md §8.1` are stated separately and
  `passOf_position` and `position_passOf` prove they agree: every pixel of a reduced image of
  pass `p` lies at a position the pattern gives to pass `p`, and every position of the image is
  the position of the pixel of its pass that `pixelAt` reads (`passOf_lt`: always one of the
  seven passes).
* `deinterlace` is generic in the pixel type `α`, so that it serves for bytes, samples and whole
  pixels alike. A reduced image is a list of rows, each a list of pixels, and an empty pass is
  `[]`. Each position of the image takes the pixel of the pass the pattern gives it; a position
  whose pass is missing a row or a pixel gets `default`, which does not happen when the passes
  have the sizes `passWidth` and `passHeight`. Rows or pixels beyond those sizes, and passes after
  the seventh, are never read.
-/

namespace Png.Spec.Adam7

/-- The `(xStart, yStart, xStep, yStep)` of pass `p` (0 to 6): the column and row of its first
pixel, and the distance between its columns and between its rows (`png-3.md §8.1`). There is no
pass 7 or above; for those the value is all zeros. -/
def passParams : Nat → Nat × Nat × Nat × Nat
  | 0 => (0, 0, 8, 8)
  | 1 => (4, 0, 8, 8)
  | 2 => (0, 4, 4, 8)
  | 3 => (2, 0, 4, 4)
  | 4 => (0, 2, 2, 4)
  | 5 => (1, 0, 2, 2)
  | 6 => (0, 1, 1, 2)
  | _ => (0, 0, 0, 0)

/-- The width, in pixels, of the reduced image of pass `p` of an image `width` pixels wide: the
number of its columns inside the image, 0 when there are none and for a pass number above 6. -/
def passWidth (width p : Nat) : Nat :=
  if p < 7 then
    let (xStart, _, xStep, _) := passParams p
    (width + xStep - 1 - xStart) / xStep
  else 0

/-- The height, in rows, of the reduced image of pass `p` of an image `height` rows high: the
number of its rows inside the image, 0 when there are none and for a pass number above 6. -/
def passHeight (height p : Nat) : Nat :=
  if p < 7 then
    let (_, yStart, _, yStep) := passParams p
    (height + yStep - 1 - yStart) / yStep
  else 0

/-- The column and row, in the whole image, of pixel `i` of row `j` of the reduced image of
pass `p`. -/
def position (p i j : Nat) : Nat × Nat :=
  let (xStart, yStart, xStep, yStep) := passParams p
  (xStart + i * xStep, yStart + j * yStep)

/-- The 8-by-8 pattern of `png-3.md §8.1`, row by row, with the standard's pass numbers 1 to 7:
repeated over the image from its upper left corner, it gives the pass of each pixel. -/
def pattern : List (List Nat) :=
  [[1, 6, 4, 6, 2, 6, 4, 6],
   [7, 7, 7, 7, 7, 7, 7, 7],
   [5, 6, 5, 6, 5, 6, 5, 6],
   [7, 7, 7, 7, 7, 7, 7, 7],
   [3, 6, 4, 6, 3, 6, 4, 6],
   [7, 7, 7, 7, 7, 7, 7, 7],
   [5, 6, 5, 6, 5, 6, 5, 6],
   [7, 7, 7, 7, 7, 7, 7, 7]]

/-- The pass (0 to 6) that carries the pixel at column `x` and row `y` of the image. -/
def passOf (x y : Nat) : Nat :=
  ((pattern.getD (y % 8) []).getD (x % 8) 1) - 1

/-- The pixel at column `x` and row `y` of the image, taken from the reduced images `passes`:
pixel `(x - xStart) / xStep` of row `(y - yStart) / yStep` of the pass that carries it, or
`default` when that pass has no such row or pixel. -/
def pixelAt {α : Type} [Inhabited α] (passes : List (List (List α))) (x y : Nat) : α :=
  let p := passOf x y
  let (xStart, yStart, xStep, yStep) := passParams p
  ((passes.getD p []).getD ((y - yStart) / yStep) []).getD ((x - xStart) / xStep) default

/-- The image, `height` rows of `width` pixels, put back together from the reduced images
`passes` of the seven passes (each a list of rows, `[]` for an empty pass). -/
def deinterlace {α : Type} [Inhabited α] (width height : Nat) (passes : List (List (List α))) :
    List (List α) :=
  (List.range height).map fun y => (List.range width).map fun x => pixelAt passes x y

/-- The pass of a position depends only on its column and row modulo 8: the pattern repeats. -/
theorem passOf_mod (x y : Nat) : passOf x y = passOf (x % 8) (y % 8) := by
  simp [passOf]

/-- There is no pass 7 or above: its reduced image has no column. -/
theorem passWidth_of_le {width p : Nat} (h : 7 ≤ p) : passWidth width p = 0 := by
  simp [passWidth, show ¬ p < 7 by omega]

/-- There is no pass 7 or above: its reduced image has no row. -/
theorem passHeight_of_le {height p : Nat} (h : 7 ≤ p) : passHeight height p = 0 := by
  simp [passHeight, show ¬ p < 7 by omega]

/-- Pixel `i` of a row of pass `p` exists exactly when its column is inside the image. -/
theorem lt_passWidth_iff {width p : Nat} (hp : p < 7) (i j : Nat) :
    i < passWidth width p ↔ (position p i j).1 < width := by
  interval_cases p <;>
    simp only [passWidth, position, passParams, Nat.reduceLT,
      ↓reduceIte] <;> omega

/-- Row `j` of pass `p` exists exactly when its row is inside the image. -/
theorem lt_passHeight_iff {height p : Nat} (hp : p < 7) (i j : Nat) :
    j < passHeight height p ↔ (position p i j).2 < height := by
  interval_cases p <;>
    simp only [passHeight, position, passParams, Nat.reduceLT,
      ↓reduceIte] <;> omega

/-- The pattern gives each pixel of a reduced image of pass `p` to pass `p`. -/
theorem passOf_position {p : Nat} (hp : p < 7) (i j : Nat) :
    passOf (position p i j).1 (position p i j).2 = p := by
  have key : ∀ p < 7, ∀ a < 8, ∀ b < 8, passOf (position p a b).1 (position p a b).2 = p := by
    decide
  have hx : (position p i j).1 % 8 = (position p (i % 8) (j % 8)).1 % 8 := by
    interval_cases p <;> simp only [position, passParams] <;> omega
  have hy : (position p i j).2 % 8 = (position p (i % 8) (j % 8)).2 % 8 := by
    interval_cases p <;> simp only [position, passParams] <;> omega
  rw [passOf_mod, hx, hy, ← passOf_mod]
  exact key p hp _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

/-- Every position of the image is in one of the seven passes. -/
theorem passOf_lt (x y : Nat) : passOf x y < 7 := by
  have key : ∀ a < 8, ∀ b < 8, passOf a b < 7 := by decide
  rw [passOf_mod]
  exact key _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

/-- Every position of the image is the position of a pixel of the pass the pattern gives it:
pixel `(x - xStart) / xStep` of its row `(y - yStart) / yStep`, the one `pixelAt` reads. -/
theorem position_passOf (x y : Nat) :
    let (xStart, yStart, xStep, yStep) := passParams (passOf x y)
    position (passOf x y) ((x - xStart) / xStep) ((y - yStart) / yStep) = (x, y) := by
  have hx := Nat.mod_lt x (show 0 < 8 by norm_num)
  have hy := Nat.mod_lt y (show 0 < 8 by norm_num)
  rw [passOf_mod]
  interval_cases hxr : x % 8 <;> interval_cases hyr : y % 8 <;>
    simp only [passOf, pattern, List.getD, Nat.reduceMod, position, passParams] <;>
    simp <;> omega

-- Pass 2 of the standard (pass 1 here) is pixels 4, 12, 20, … of scanlines 0, 8, 16, …
-- (`png-3.md §8.1`).
example : (List.range 3).map (fun i => position 1 i 0) = [(4, 0), (12, 0), (20, 0)] := by decide

-- The third pass of a 16-by-16 image (pass 2 here) is two scanlines of four pixels each
-- (`png-3.md §8.1`).
example : (passWidth 16 2, passHeight 16 2) = (4, 2) := by decide

-- A 1-by-1 image has its pixel in pass 0, and every other pass is empty.
example : (List.range 7).map (fun p => passWidth 1 p * passHeight 1 p) = [1, 0, 0, 0, 0, 0, 0] :=
  by decide

-- A 3-by-3 image put back together.
example : (deinterlace 3 3 [[[1]], [], [], [[2]], [[3, 4]], [[5], [6]], [[7, 8, 9]]] :
    List (List Nat)) = [[1, 5, 2], [7, 8, 9], [3, 6, 4]] := by decide

end Png.Spec.Adam7
