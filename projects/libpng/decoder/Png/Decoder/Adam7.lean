/-!
# PNG decoder: Adam7 interlacing

The seven passes of interlace method 1, Adam7, as a decoder uses them (`png-3.md §8.1`): where the
reduced image of each pass starts and steps in the whole image, its size, where one of its pixels
lies in the image, and the image put back together from the seven reduced images. The names and
types are those of `Png.Spec.Adam7`, and `libpng/proofs/adam7` proves each equal to the spec's;
nothing is proved here. The decoder is written from the standard and takes no `Quirks`: how
libpng treats an empty pass is a matter of the readers, not of the datastream.

## What the standard says

Pass `p` of the image is the pixels at columns `xStart, xStart + xStep, …` of rows
`yStart, yStart + yStep, …` that lie inside it, sent left to right and top to bottom
(`png-3.md §8.1`, the pattern of 8 by 8 pixels repeated from the upper left corner), and every
scanline of a pass has the same number of pixels. A pass can be empty: an image of fewer than five
columns or rows has some (`png-3.md §8.1`).

## Choices made here

* Passes are numbered 0 to 6, where the standard says 1 to 7, as in `Png.Spec.Adam7`. A pass
  number of 7 or more has no pixels: `passWidth` and `passHeight` are 0 and `passParams` is all
  zeros.
* The pass sizes are `(width + xStep - 1 - xStart) / xStep` and likewise for the height: the
  number of columns (rows) `xStart + i * xStep` with `i` a natural number that are below `width`.
* `deinterlace` is generic in the pixel type `α` and takes the passes as lists of rows, each a list
  of pixels, as the spec does. It runs in time linear in the size of the image plus the size of the
  passes, by one traversal of the passes rather than a search of them for each pixel: it starts
  from `height` arrays of `width` copies of `default`, then writes pixel `i` of row `j` of pass
  `p` at `position p i j`, in place (`Array.modify` and `Array.set!` on arrays nobody else
  holds). Each position of the image is the position of exactly one pixel of one pass
  (`png-3.md §8.1`), so the writes do not collide, and a position whose pass lacks the row or the
  pixel keeps `default`. Rows beyond `passHeight`, pixels beyond `passWidth` and passes after
  the seventh lie outside the image or nowhere, and are not read.
-/

namespace Png.Decoder.Adam7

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

/-- The height, in scanlines, of the reduced image of pass `p` of an image `height` pixels high:
the number of its rows inside the image, 0 when there are none and for a pass number above 6. -/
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

/-- The image, `height` rows of `width` pixels, put back together from the reduced images
`passes` of the seven passes (each a list of rows, `[]` for an empty pass). -/
def deinterlace {α : Type} [Inhabited α] (width height : Nat) (passes : List (List (List α))) :
    List (List α) := Id.run do
  let mut out : Array (Array α) := Array.replicate height (Array.replicate width default)
  let mut p := 0
  for pass in passes do
    if p < 7 then
      let (xStart, yStart, xStep, yStep) := passParams p
      let mut y := yStart
      for row in pass.take (passHeight height p) do
        out := out.modify y fun line => Id.run do
          let mut line := line
          let mut x := xStart
          for pixel in row.take (passWidth width p) do
            line := line.set! x pixel
            x := x + xStep
          return line
        y := y + yStep
    p := p + 1
  return out.toList.map Array.toList

end Png.Decoder.Adam7
