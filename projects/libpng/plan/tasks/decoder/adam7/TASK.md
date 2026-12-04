# Decoder: Adam7 and scanline layout

Write, in `projects/libpng/decoder/Png/Decoder/Adam7.lean` (module `Png.Decoder.Adam7`) and
`projects/libpng/decoder/Png/Decoder/Scanline.lean` (module `Png.Decoder.Scanline`), the interlace and
layout code of a decoder, from `png-3.md §8.1` and `§7.2`: `passParams`, `passWidth`, `passHeight`, `position`,
`deinterlace`, and `passSizes`, `dataSize`, `unpackRow`, with the types and results of `Png.Spec.Adam7` and
`Png.Spec.Scanline` (`libpng/spec/adam7`, `libpng/spec/scanline`). `Scanline.passSizes` and `dataSize` take
the header of `Png.Decoder.Header` (`libpng/decoder/header`). Linear-time `deinterlace` (an `Array` per
row, filled in place), not a search of the passes for every pixel.

## Done when

- `Png.Decoder.Adam7` and `Png.Decoder.Scanline` have the definitions of `checks/decoder/adam7.lean`; the `#guard`s hold.
- `projects/libpng/tools/check-task.sh decoder/adam7` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/decoder/Png/Decoder/Adam7.lean`
- `projects/libpng/decoder/Png/Decoder/Adam7/*`
- `projects/libpng/decoder/Png/Decoder/Scanline.lean`
- `projects/libpng/decoder/Png/Decoder/Scanline/*`
- `projects/libpng/tests/Png/Test/DecoderAdam7*.lean`
- `projects/libpng/tests/Png/Test/DecoderScanline*.lean`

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

`projects/libpng/tools/check-task.sh decoder/adam7` must pass too: `checks/decoder/adam7.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
