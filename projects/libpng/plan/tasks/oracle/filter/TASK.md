# Oracle: the read filters

Write, in `projects/libpng/oracle/Png/Oracle/Filter.lean` (module `Png.Oracle.Filter`), the unfilter routines of
`pngrutil.c`, one function per C function and with its arithmetic (`int` intermediates, truncation to a byte):
`png_read_filter_row_sub` (`pngrutil.c:3962-3978`), `_up` (`3980-3994`), `_avg` (`3996-4021`),
`_paeth_1byte_pixel` (`4023-4072`), `_paeth_multibyte_pixel` (`4074-4123`) and the dispatcher
`png_read_filter_row` (`4162-4177`), whose choice of routine is `png_init_filter_functions`
(`4125-4160`: Paeth by `(pixel_depth + 7) >> 3` equal to one or not; the SIMD overrides, `PNG_FILTER_OPTIMIZATIONS`,
are not mirrored and the fuzzers build libpng without them).

The Lean names are those of `checks/oracle/filter.lean`: `readFilterRowSub`, `readFilterRowUp`, `readFilterRowAvg`,
`readFilterRowPaeth1byte`, `readFilterRowPaethMultibyte` and `readFilterRow`.

`RowInfo` (`png_row_info`: `width`, `rowbytes`, `color_type`, `bit_depth`, `channels`, `pixel_depth`) is
declared in `Png.Oracle.State` (`libpng/oracle/state`). The routines take the row and the previous row without
the filter byte and return the new row as a `ByteArray` (the C works in place: say so in the doc comment; the
result has the same size as the input row). `fuzz/unit/filter_diff.c` (`libpng/fuzz/unit-filter`) calls the
C routines directly and compares them with these.

## Done when

- `Png.Oracle.Filter` has the definitions of `checks/oracle/filter.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines in its doc comment.
- `projects/libpng/tools/check-task.sh oracle/filter` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Filter.lean`
- `projects/libpng/oracle/Png/Oracle/Filter/*`
- `projects/libpng/tests/Png/Test/OracleFilter*.lean`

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

`projects/libpng/tools/check-task.sh oracle/filter` must pass too: `checks/oracle/filter.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
