# Decoder: the image header, PLTE, tRNS and bKGD

Write, in `projects/libpng/decoder/Png/Decoder/Header.lean` (module `Png.Decoder.Header`) and
`projects/libpng/decoder/Png/Decoder/Palette.lean` (module `Png.Decoder.Palette`), the image header and the
palette, transparency and background chunks as a decoder reads them, from `png-3.md §11.2.1`, `§11.2.2`,
`§11.3.1.1` and `§11.3.4.1`: `Header`, `parse`, `Header.channels`, `bitsPerPixel`, `rowBytes`, and `Rgb` (an
`abbrev` for `UInt8 × UInt8 × UInt8`, as the spec's), `Disposition`, `plte`, `trns`, `bkgd`, with the types,
the cases and the quirks of `Png.Spec.Header` and `Png.Spec.Palette` (`libpng/spec/header`,
`libpng/spec/palette`: `truncatePalette`, `ignorePlteInGrey`, `ignoreInvalidPlteInRgb`, `ignoreInvalidTrns`,
`keepUnmaskedTrns`, `ignoreUnmaskedBkgd`). The header limits of libpng's configuration (1,000,000 columns and rows) are not
here: they are `Png.Decoder.Decode.Limits`, `libpng/decoder/decode`'s.

## Done when

- `Png.Decoder.Header` and `Png.Decoder.Palette` have the definitions of `checks/decoder/header.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/header` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Header.lean`
- `projects/libpng/decoder/Png/Decoder/Header/*`
- `projects/libpng/decoder/Png/Decoder/Palette.lean`
- `projects/libpng/decoder/Png/Decoder/Palette/*`
- `projects/libpng/tests/Png/Test/DecoderHeader*.lean`
- `projects/libpng/tests/Png/Test/DecoderPalette*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. The decoder is written from the standard, not from libpng: what it does is justified by `projects/libpng/standard/png-3.md` (cite `png-3.md §<number>` after reading the section), and its `Quirks` argument says where libpng's behaviour differs (`docs/DEVIATIONS.md`). It imports Lean core, `Std`, `Png.Spec.Quirks` and other `Png.Decoder` modules only: never another `Png.Spec` module, `Png.Oracle` or `Png.Proofs`. Public functions use the same names and types as the spec module of the same name (`checks/` fixes them), so that `Png.Proofs` states `decoder = spec` plainly; inside, write for speed (tail recursion, `Array`, tables), and prove nothing here. Cite C code (`file.c:LINE`, read first) only for what the `Quirks` argument changes.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh decoder/header` must pass too: `checks/decoder/header.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
