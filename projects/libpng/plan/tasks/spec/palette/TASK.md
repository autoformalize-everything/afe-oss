# Spec: PLTE, tRNS and bKGD

Define, in `projects/libpng/spec/Png/Spec/Palette.lean` (module `Png.Spec.Palette`):

- `abbrev Rgb := UInt8 × UInt8 × UInt8`;
- `inductive Disposition (α : Type) | keep (a : α) | drop | reject` (`deriving DecidableEq, Repr`): the
  chunk's data is used, the chunk is ignored as if absent, or the datastream is rejected;
- `plte (q : Quirks) (h : Header) (data : List UInt8) : Disposition (List Rgb)`: `png-3.md §11.2.2`. Colour
  type 3 and 1 to `2 ^ bitDepth` entries (more than that: `reject`, or with `q.truncatePalette` keep the first
  `2 ^ bitDepth`), 2 and 6: any 1 to 256 entries; a length that is not a multiple of three or above 768 in
  type 2 or 6: `reject`, or `drop` with `q.ignoreInvalidPlteInRgb`; types 0 and 4 (the chunk shall not
  appear): `reject`, or `drop` with `q.ignorePlteInGrey`; a PLTE of length 0 is `reject` in every mode (libpng
  too: `png_set_PLTE`, `pngset.c:777-785`); in type 3 a bad length is `reject` in every mode (`pngrutil.c:1008-1009`);
- `trns (q : Quirks) (h : Header) (palette : List Rgb) (data : List UInt8) : Disposition (List UInt8)`:
  `png-3.md §11.3.1.1`. Colour type 0: two bytes, 2: six bytes (a sample takes two bytes whatever the
  depth; below 16 bits, `keep` the value with the unused high bits masked to 0, which the standard says
  decoders must do, or unmasked with `q.keepUnmaskedTrns`, as `png_set_tRNS` stores it, `pngset.c:1240-1258`);
  type 3: between 1 and `palette.length` alpha bytes, kept as they are; any other length, and types 4 and
  6: `reject`, or `drop` with `q.ignoreInvalidTrns`;
- `bkgd (q : Quirks) (h : Header) (data : List UInt8) : Bool`: whether a bKGD chunk is kept
  (`png-3.md §11.3.4.1`). Its colour is not in v1's outcome. Whether it is kept matters only to
  `libpng/spec/sequence`: in a truecolour image libpng drops a PLTE that follows a bKGD it kept, and only
  one it kept (`pngrutil.c:1022-1024`, `pngrutil.c:3219-3222`).
  - The length must be 1 for colour type 3, 2 for types 0 and 4, and 6 for types 2 and 6. Any other
    length is `false` in every mode (libpng's "invalid", `pngrutil.c:1807-1812`).
  - Below 16 bits a sample's unused high bits are masked to 0, which the standard says decoders must do,
    and the chunk is kept. With `q.ignoreUnmaskedBkgd`, a sample at or above `2 ^ bitDepth` makes it
    `false` instead (libpng's "invalid gray level" and "invalid color", `png_handle_bKGD`,
    `pngrutil.c:1849-1874`).
  - A type 3 index is not judged: there the PLTE comes first, and the bKGD has no effect on the outcome.

The *position* rules (tRNS and bKGD after PLTE, PLTE before IDAT, at most one) and the CRC rules are
`libpng/spec/sequence`'s. The palette index check (`allowIndexBeyondPalette`) is `libpng/spec/decode`'s.

## Done when

- `Png.Spec.Palette` has the definitions of `checks/spec/palette.lean`.
- `#guard`s show each of the quirks in both directions: truncation, PLTE in grey, an invalid PLTE in truecolour, the empty PLTE, tRNS of a wrong length, masked and unmasked tRNS, and bKGD masked, unmasked and of a wrong length.
- `projects/libpng/tools/check-task.sh spec/palette` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Palette.lean`
- `projects/libpng/spec/Png/Spec/Palette/*`
- `projects/libpng/tests/Png/Test/SpecPalette*.lean`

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

`projects/libpng/tools/check-task.sh spec/palette` must pass too: `checks/spec/palette.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
