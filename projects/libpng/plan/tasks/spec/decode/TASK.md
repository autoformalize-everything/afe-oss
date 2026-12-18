# Spec: what a datastream decodes to

Define, in `projects/libpng/spec/Png/Spec/Decode.lean` (module `Png.Spec.Decode`), what image a datastream
decodes to, from the parts:

- `decode (o : Sequence.CheckOrder) (inflate : Zlib.Inflate) (q : Quirks) (input : List UInt8) :
  Option Outcome.Image`: `Chunk.parse q`, `Sequence.effective o q`, `Header.parse` of the IHDR data, `Palette.plte` / `Palette.trns` for the PLTE and
  tRNS chunks that remain (`keep`: used, `drop`: as if absent, `reject`: `none`), the data fields of
  the IDAT chunks that remain, in order, and
  `Zlib.decompress q inflate (Scanline.rowSizes h) (1 + h.rowBytes h.width) payloads`. These are the
  payloads, not their concatenation: libpng's reading after the last row depends on where they end
  (`libpng/spec/zlib`). Then, for each pass of
  `Scanline.passSizes h`: `Filter.unfilter` (with `Filter.bytesPerPixel h.bitsPerPixel`),
  `Scanline.unpackRow` of every row (`width * channels` samples), and `Adam7.deinterlace` (or the single pass)
  into `Image.samples`; an indexed image whose sample exceeds the palette is rejected unless
  `q.allowIndexBeyondPalette` (`png-3.md §11.2.2` calls it an error; `png-3.md §13.1` has a viewer show the
  pixel as opaque black, which an outcome of indexes does not show; libpng's progressive reader never
  checks, and the sequential reader only reports it, `pngread.c:695-700`), in which case the sample stays
  as it is;
  an indexed image without a PLTE chunk is rejected (`png-3.md §11.2.2`; `Sequence.effective` guarantees one);
- `Decodes (o) (inflate) (q) (input) (img) : Prop := decode o inflate q input = some img`.

The IHDR chunk is taken from `Sequence.effective`'s list by its type, not as its head: with
`allowUnknownBeforeIhdr` that list keeps an unknown ancillary chunk in front of it (`wAllowUnknownBeforeIhdr`),
so the IHDR is the first chunk of the type `IHDR`, and its data is what `Header.parse` reads.

`Image.palette` is the kept PLTE entries (also for colour types 2 and 6), `Image.trns` the kept tRNS data
(`Palette.trns`'s result), `Image.interlaced` the interlace method. Other ancillary chunks are not
interpreted (`docs/PLAN.md`, scope of v1).

`checks/spec/decode.lean` fixes what the quirk witnesses decode to, for `Quirks.libpng` and with each
field off in turn: that table is this task's acceptance; if a witness's expected outcome cannot be
produced from the standard without changing a part, report the part in `debug`.

## Done when

- `Png.Spec.Decode.decode` and `Decodes` exist as in `checks/spec/decode.lean`.
- Every `#guard` of `checks/spec/decode.lean` holds: the 21 quirk witnesses, each with `Quirks.libpng` and with only its own field off, plus the minimal datastream.
- `projects/libpng/tools/check-task.sh spec/decode` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/spec/Png/Spec/Decode.lean`
- `projects/libpng/spec/Png/Spec/Decode/*`
- `projects/libpng/tests/Png/Test/SpecDecode*.lean`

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

`projects/libpng/tools/check-task.sh spec/decode` must pass too: `checks/spec/decode.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
