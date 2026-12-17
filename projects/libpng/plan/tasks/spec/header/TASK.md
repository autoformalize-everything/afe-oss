# Spec: the image header

Define, in `projects/libpng/spec/Png/Spec/Header.lean` (module `Png.Spec.Header`):

- `structure Header`, declared in `namespace Png.Spec` so that it is `Png.Spec.Header` (not
  `Png.Spec.Header.Header`, which Mathlib's `linter.dupNamespace` rejects; STYLE.md), with `width height bitDepth colorType compressionMethod filterMethod interlaceMethod : Nat`
  (`deriving DecidableEq, Repr`);
- in `namespace Png.Spec.Header` (the structure's own namespace): `parse : List UInt8 → Option Header`: the 13 data bytes of an IHDR chunk (`png-3.md §11.2.1`: width and
  height four bytes each, then the five one-byte fields), accepted exactly when the chunk is valid: 13
  bytes, width and height in `1 .. 2^31 - 1` (`png-3.md §7.1`), a colour type and bit depth that go
  together (the table of `§11.2.1`: type 0 with 1, 2, 4, 8, 16; type 2 with 8, 16; type 3 with 1, 2, 4, 8;
  types 4 and 6 with 8, 16), compression method 0, filter method 0, interlace method 0 or 1;
- `Header.channels` (1, 3, 1, 2, 4 for colour types 0, 2, 3, 4, 6), `Header.bitsPerPixel`
  (`channels * bitDepth`) and `Header.rowBytes h w` (the bytes of a scanline of `w` pixels:
  `(w * bitsPerPixel + 7) / 8`, `png-3.md §7.2`, without the filter byte).

No `Quirks` argument: libpng accepts and rejects the same headers (`png_check_IHDR`, `png.c:1960-2122`,
with `png.c:2121` as the common exit), except where an application's limits or `png_permit_mng_features`
come in, which are configuration (`docs/PLAN.md`), not quirks. Do not model the 1,000,000 limit here.

## Done when

- `Png.Spec.Header` has the definitions of `checks/spec/header.lean`.
- `#guard`s accept the valid combinations and reject every invalid one the check lists (including width 2^31 and a 12-byte chunk).
- `projects/libpng/tools/check-task.sh spec/header` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Header.lean`
- `projects/libpng/spec/Png/Spec/Header/*`
- `projects/libpng/tests/Png/Test/SpecHeader*.lean`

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

`projects/libpng/tools/check-task.sh spec/header` must pass too: `checks/spec/header.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
