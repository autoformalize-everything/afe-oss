# Oracle: the row machinery and the application's callbacks

Write, in `projects/libpng/oracle/Png/Oracle/Rows.lean` (module `Png.Oracle.Rows`):

- `startReadImage` (`png_start_read_image`, `pngread.c:202-217`; the second call is `png_app_error`: an error unless
  `png_set_benign_errors` turned application errors into warnings) and `readStartRow` (`png_read_start_row`,
  `pngrutil.c:4412-4688`): `num_rows` and `iwidth` for the first pass (`PNG_INTERLACE` makes `num_rows` the
  height), `maximum_pixel_depth`, the row buffers' size (`row_bytes + 48`) and their contents (zero-filled; the C
  `png_calloc`s `row_buf` for an interlaced image and `png_malloc`s it otherwise, and the bytes it does not
  write are never read), `prev_row` cleared, the claim of the zstream (`inflateClaim`), `PNG_FLAG_ROW_INIT`.
  Transformations other than `PNG_INTERLACE` are not supported: `png_init_read_transformations` is a no-op
  for them (`docs/PLAN.md`, "Scope of v1");
- `inflateClaim` (`png_inflate_claim`, `pngrutil.c:425-521`: `zowner`, `inflateInit2` or `inflateReset2` through the
  `Impl`, the release-build warning `<chunk> using zstream`) and `zlibInflate` (`png_zlib_inflate`,
  `pngrutil.c:530-545`: the `invalid window size (libpng)` test on the first byte, then one `inflate` call with
  `Z_SYNC_FLUSH` on the window `avail_in` / `avail_out` of the `png_struct`; it updates `next_out`, `avail_in`,
  `avail_out` and `msg` from the `Step`);
- `readPushFinishRow` (`png_read_push_finish_row`, `pngpread.c:838-881`), `pushProcessRow` (`png_push_process_row`,
  `pngpread.c:608-836`: the filter byte test `bad adaptive filter value`, `readFilterRow`, `prev_row`, the
  `transformed_pixel_depth` checks, and the two ways out: with `PNG_INTERLACE` the case analysis of
  `pngpread.c:654-829` through `doReadInterlace`, otherwise one row), and the callbacks `pushHaveInfo`,
  `pushHaveRow`, `pushHaveEnd` (`pngpread.c:883-903`) as the reference application runs them
  (`docs/PLAN.md`, "The reference application"): `pushHaveInfo` appends `Event.info` and, on its first call only,
  runs the application's `png_set_interlace_handling` (if `Config.interlaceHandling`) and `startReadImage`;
  `pushHaveRow` appends `Event.row` with the first `ROWBYTES(pixel_depth, w)` bytes of `row_buf + 1`, where `w`
  is the width the row has at that point (`iwidth`, or `iwidth * png_pass_inc[pass]` after
  `doReadInterlace`); `pushHaveEnd` appends `Event.finish` with the palette and the tRNS the info struct holds.

The starting state of `checks/oracle/rows.lean` is the one after an IHDR chunk, which it reaches with `restoreBuffer`,
`readChunkHeader` and `handleIHDR` (`libpng/oracle/buffer`, `chunk`, `ihdr`): that is why those three tasks are
dependencies, and the check imports their modules itself. The row machinery calls none of them: `png_read_start_row`
reads what `png_handle_IHDR` stored in the read struct (the fields `width`, `height`, `bit_depth`, `color_type`,
`interlaced`, `pixel_depth` and `rowbytes`, set at `pngrutil.c:933-967`).

## Done when

- `Png.Oracle.Rows` has the definitions of `checks/oracle/rows.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines in its doc comment.
- `projects/libpng/tools/check-task.sh oracle/rows` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Rows.lean`
- `projects/libpng/oracle/Png/Oracle/Rows/*`
- `projects/libpng/tests/Png/Test/OracleRows*.lean`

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

`projects/libpng/tools/check-task.sh oracle/rows` must pass too: `checks/oracle/rows.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
