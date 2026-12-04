# Spec: the five filters

Define, in `projects/libpng/spec/Png/Spec/Filter.lean` (module `Png.Spec.Filter`), reconstruction of
filtered scanlines (`png-3.md §9.1`-`§9.4`, `png-3.md §7.3`): the five filter types of filter method 0, arithmetic
modulo 256, `bpp` the number of bytes per complete pixel rounded up to one (`png-3.md §9.2`):

- `bytesPerPixel (bitsPerPixel : Nat) : Nat` (`(bitsPerPixel + 7) / 8`);
- `paeth (a b c : Nat) : Nat`, the Paeth predictor of `png-3.md §9.4` (the nearest of left, above and
  upper-left; ties in the order left, above, upper-left);
- `unfilterRow (bpp : Nat) (ft : UInt8) (prior row : List UInt8) : Option (List UInt8)`: the reconstruction
  of one scanline (without its filter byte) from the previous *reconstructed* scanline `prior` (all zeros
  of the same length for the first row of an image or pass) and the filter type; `none` for a filter type
  above 4 (`png-3.md §13.1`, an invalid value for a row filter is an error; libpng:
  "bad adaptive filter value", `pngpread.c:627`);
- `unfilter (bpp rowBytes rows : Nat) (data : List UInt8) : Option (List (List UInt8))`: all `rows`
  scanlines of an image or pass from `data`, `rows * (1 + rowBytes)` bytes, each row a filter byte and
  `rowBytes` bytes; `none` if the length is wrong or a row fails.

Structural recursion on lists, written to be reasoned about (STYLE.md); the decoder
(`libpng/decoder/filter`) is the fast version, `libpng/proofs/filter` proves them equal, and
`libpng/oracle/filter` mirrors libpng's `png_read_filter_row_*` (`pngrutil.c:3962-4177`), which the
proofs also relate. No `Quirks` argument: libpng and the standard agree on the filters.

## Done when

- `Png.Spec.Filter` has the definitions of `checks/spec/filter.lean`.
- `#guard`s/`example`s show each filter type on the rows of the check, filter type 5 rejected, a data length that is not `rows * (1 + rowBytes)` rejected, and the Paeth ties.
- `projects/libpng/tools/check-task.sh spec/filter` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Filter.lean`
- `projects/libpng/spec/Png/Spec/Filter/*`
- `projects/libpng/tests/Png/Test/SpecFilter*.lean`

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

`projects/libpng/tools/check-task.sh spec/filter` must pass too: `checks/spec/filter.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
