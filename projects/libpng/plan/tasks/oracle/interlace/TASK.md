# Oracle: interlace handling in the progressive reader

Write, in `projects/libpng/oracle/Png/Oracle/Interlace.lean` (module `Png.Oracle.Interlace`):

- `passStart`, `passInc`, `passYStart`, `passYInc` (`png_pass_start` and the others, `pngpread.c:38-44`, and
  their twins in `pngrutil.c`), as `Array UInt8`;
- `doReadInterlace` (`png_do_read_interlace`, `pngrutil.c:3719-3959`): for each pixel depth (1, 2, 4, and the
  whole-byte depths) the right-to-left expansion in place, written on a copy of the reader's row buffer
  (a `ByteArray` bigger than the row: the bytes after the expanded row are not touched, and they are observable
  by the application, `docs/PLAN.md`, "The VM"), with the `row_info` it updates (`width` is `width * png_pass_inc`,
  `rowbytes` follows). `PNG_PACKSWAP` is a transformation the oracle does not support (the argument stays, as in the
  C, and the value of the flag is `Transformation.packswap` of `Png.Oracle.State`);
- `setInterlaceHandling` (`png_set_interlace_handling`, `pngtrans.c:126-138`): `PNG_INTERLACE` in
  `transformations` and 7 for an interlaced image, 1 for the others.

`Png.Oracle.State` has the `Transformation` constants (`PNG_INTERLACE` 0x2, `PNG_PACKSWAP`:
`pngpriv.h:657-690`); the oracle supports no other transformation (`docs/PLAN.md`, "Scope of v1").

## Done when

- `Png.Oracle.Interlace` has the definitions of `checks/oracle/interlace.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines in its doc comment.
- `projects/libpng/tools/check-task.sh oracle/interlace` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Interlace.lean`
- `projects/libpng/oracle/Png/Oracle/Interlace/*`
- `projects/libpng/tests/Png/Test/OracleInterlace*.lean`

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

`projects/libpng/tools/check-task.sh oracle/interlace` must pass too: `checks/oracle/interlace.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
