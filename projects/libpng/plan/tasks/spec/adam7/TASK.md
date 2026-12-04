# Spec: Adam7 interlacing

Define, in `projects/libpng/spec/Png/Spec/Adam7.lean` (module `Png.Spec.Adam7`), the seven passes of
interlace method 1 (`png-3.md §8.1`). Passes are numbered 0 to 6 here, the standard's 1 to 7, as libpng
numbers them (`png_ptr->pass`); say so in the module doc:

- `passParams (p : Nat) : Nat × Nat × Nat × Nat`: `(xStart, yStart, xStep, yStep)` of pass `p`
  (`(0,0,8,8)`, `(4,0,8,8)`, `(0,4,4,8)`, `(2,0,4,4)`, `(0,2,2,4)`, `(1,0,2,2)`, `(0,1,1,2)`);
- `passWidth (width p : Nat) : Nat` and `passHeight (height p : Nat) : Nat`: the size of the reduced image of
  pass `p` of a `width` by `height` image (0 when the image has no pixel in that pass; a pass with no
  pixel has no scanlines at all, which is why libpng skips them: `png_read_push_finish_row`,
  `pngpread.c:838-881`);
- `position (p i j : Nat) : Nat × Nat`: the column and row, in the whole image, of pixel `i` of row `j` of
  the reduced image of pass `p`;
- `deinterlace {α : Type} [Inhabited α] (width height : Nat) (passes : List (List (List α))) : List (List α)`:
  the image, `height` rows of `width` pixels, from the seven passes' reduced images (each a list of rows of
  pixels, `[]` for an empty pass); a position no pass covers gets `default` (never, when the passes have
  the sizes above).

Generic in the pixel type: the byte-level and sample-level uses (`libpng/spec/scanline`,
`libpng/spec/decode`) instantiate it. No `Quirks` argument.

## Done when

- `Png.Spec.Adam7` has the definitions of `checks/spec/adam7.lean`.
- `#guard`s show the pass sizes of 1x1, 3x3 and 8x8 images, the pass parameters, that the seven reduced images of a 3x3 and of an 8x8 image cover every position exactly once, and `deinterlace` on a 3x3 image.
- `projects/libpng/tools/check-task.sh spec/adam7` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Adam7.lean`
- `projects/libpng/spec/Png/Spec/Adam7/*`
- `projects/libpng/tests/Png/Test/SpecAdam7*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. What a PNG is and means is the standard's: `projects/libpng/standard/png-3.md` (W3C Third Edition, `projects/libpng/standard/README.md`); cite it as `png-3.md §<number>` after reading the section. Where libpng departs from it, that is a quirk (`Png.Spec.Quirks`), never a change to the spec for `Quirks.strict`. What libpng does is the vendored source's: the C sources in `projects/libpng/upstream` (libpng 1.6.59), documented in `projects/libpng/docs/surface-area/*.md`; cite them as `file.c:LINE` or `file.c:FROM-TO`, and read the lines before you cite them. This module imports Mathlib and other `Png.Spec` modules only (`Spec/Quirks.lean` imports nothing).

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh spec/adam7` must pass too: `checks/spec/adam7.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
