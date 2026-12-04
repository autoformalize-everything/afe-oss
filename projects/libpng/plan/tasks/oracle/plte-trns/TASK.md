# Oracle: PLTE, tRNS and bKGD

Write, in `projects/libpng/oracle/Png/Oracle/PlteTrns.lean` (module `Png.Oracle.PlteTrns`), the three
handlers that depend on the palette, with the setters they call:

- `handlePLTE` (`png_handle_PLTE`, `pngrutil.c:987-1084`): the chain of tests that picks `errmsg` (`duplicate`,
  `out of place`, `ignored in grayscale PNG`, `invalid`, and `out of place` again for a non-palette image
  that has seen `tRNS` or `bKGD`: `pngrutil.c:1022-1024`), the palette cut to the bit depth
  (`pngrutil.c:1028-1041`), the CRC finished as an ancillary chunk's when the image is not colour-mapped
  (`png_crc_finish_critical`'s last argument, `pngrutil.c:1049-1051`), `PNG_HAVE_PLTE`, `setPLTE`, and on
  error `png_chunk_error` for a palette image and a benign error for the others (`pngrutil.c:1067-1078`);
- `handletRNS` (`png_handle_tRNS`, `pngrutil.c:1695-1774`) for the three colour types that allow it, with
  its lengths, its out-of-place test and its CRC handling, then `settRNS`;
- `handlebKGD` (`png_handle_bKGD`, `pngrutil.c:1780-1885`): only its checks and effects on the state the
  oracle keeps (the chunk is marked seen when it is valid, and PLTE consults that); the background colour
  itself is not kept (no transform uses it);
- `setPLTE` (`png_set_PLTE`, `pngset.c:749-831`) and `settRNS` (`png_set_tRNS`, `pngset.c:1181-1271`, including
  the warning for samples the bit depth cannot hold and the clamp of `num_trans`): the info struct's
  `palette`, `num_palette`, `trans_alpha`, `trans_color`, `num_trans`, `valid` and the `png_struct`'s copies.

All three return `HandleResult` (`error`, `discarded`, `saved`, `ok`: `pngpriv.h:1788-1791`); a chunk whose
handler returns below `saved` is not marked seen by `png_handle_chunk` (`libpng/oracle/dispatch`).

`checks/oracle/plte-trns.lean` reads an IHDR chunk with `handleIHDR` (`libpng/oracle/ihdr`) before the chunks it tests:
that is why `libpng/oracle/ihdr` is a dependency, and the check imports the module itself. None of the handlers
above calls it; they read the `bit_depth` and `color_type` it stored in the read struct (set at `pngrutil.c:935`
and `pngrutil.c:937`).

## Done when

- `Png.Oracle.PlteTrns` has the definitions of `checks/oracle/plte-trns.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines in its doc comment.
- `projects/libpng/tools/check-task.sh oracle/plte-trns` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/PlteTrns.lean`
- `projects/libpng/oracle/Png/Oracle/PlteTrns/*`
- `projects/libpng/tests/Png/Test/OraclePlteTrns*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. The oracle is libpng's C mirrored in Lean: the same structure, state and order of checks, so that the two can be read side by side. It mirrors the progressive reader (`png_process_data`, `pngpread.c`) of the vendored libpng 1.6.59 in its default `pnglibconf.h` configuration (`projects/libpng/upstream`, documented in `projects/libpng/docs/surface-area/*.md`); say in the module doc which C functions it mirrors, cite their lines as `file.c:LINE` (read them first), and name Lean functions after the C ones without the `png_` prefix (`png_read_chunk_header` is `readChunkHeader`). It imports Lean core, `Std` and other `Png.Oracle` modules only: never `Png.Spec`, `Png.Decoder` or `Png.Proofs`. Write it to run (`ByteArray`, `Array`, `UInt32`, tail recursion); where the C code's result depends on zlib, take zlib as the `Png.Oracle.Zlib.Impl` parameter, never as a Lean reimplementation of DEFLATE.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh oracle/plte-trns` must pass too: `checks/oracle/plte-trns.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
