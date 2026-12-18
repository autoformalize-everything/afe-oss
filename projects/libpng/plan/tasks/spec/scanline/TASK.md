# Spec: scanline layout and samples

Define, in `projects/libpng/spec/Png/Spec/Scanline.lean` (module `Png.Spec.Scanline`), how the filtered
image data is laid out (`png-3.md §7.2`, `png-3.md §4.6.2`, `png-3.md §8.1`):

- `passSizes (h : Header) : List (Nat × Nat)`: `(width, height)` of each pass that has scanlines, in order:
  one `(h.width, h.height)` when the interlace method is 0; for method 1 the seven reduced images of
  `Png.Spec.Adam7`, leaving out the empty ones;
- `rowSizes (h : Header) : List Nat`: the size in bytes of each scanline, filter byte included, in the
  order the data holds them: for each pass `(width, height)` of `passSizes h`, `height` copies of
  `1 + h.rowBytes width`. This is the `rows` argument of `Png.Spec.Zlib.decompress`;
- `dataSize (h : Header) : Nat`: the number of bytes the decompressed image data must have,
  `(rowSizes h).sum`;
- `unpackRow (bitDepth count : Nat) (row : List UInt8) : List Nat`: the first `count` samples of a
  reconstructed scanline: `bitDepth` bits each, most significant bit first for depths 1, 2 and 4, one byte
  for 8, two bytes big-endian for 16 (`png-3.md §7.2`); the bits after the last sample (padding) are
  ignored, whatever they hold.

A pass (and so a scanline) of an interlaced image holds `bitsPerPixel * passWidth` bits, padded to a byte
boundary at the end of *each pass's scanline*, not of the full image row (`png-3.md §8.1`). No `Quirks`
argument.

## Done when

- `Png.Spec.Scanline` has the definitions of `checks/spec/scanline.lean`.
- `#guard`s show `passSizes`, `rowSizes` and `dataSize` for a non-interlaced and an interlaced image, and `unpackRow` at every bit depth.
- `projects/libpng/tools/check-task.sh spec/scanline` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Scanline.lean`
- `projects/libpng/spec/Png/Spec/Scanline/*`
- `projects/libpng/tests/Png/Test/SpecScanline*.lean`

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

`projects/libpng/tools/check-task.sh spec/scanline` must pass too: `checks/spec/scanline.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

Note (2026-12-18): `checks/spec/scanline.lean` now opens `Png.Spec` as well, so that `Header`
names the spec's header structure `Png.Spec.Header` (there is no `Png.Spec.Header.Header`;
STYLE.md). A Scanline.lean that passed the check with that one line changed needs no other change.
