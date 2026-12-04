# Fuzz: libpng's row and pass geometry against the oracle's

A unit harness for the geometry of rows and passes: the values `png_read_start_row` computes from an image header
(`pngrutil.c:4412-4688`: `num_rows` and `iwidth` for the first pass, `PNG_INTERLACE`'s effect on them
(`pngrutil.c:4423-4441`), and the other fields `Png.Oracle.Rows` mirrors), the stepping `png_read_push_finish_row` does after each row (`pngpread.c:838-881`) and the
expansion `png_do_read_interlace` makes of an Adam7 row when interlace handling is on (`pngrutil.c:3719-3959`),
against `Png.Oracle.Rows` and `Png.Oracle.Interlace` (`libpng/oracle/rows`, `libpng/oracle/interlace`). The
functions are global symbols of the library (`pngpriv.h`); the harness builds a `png_struct` with
`png_create_read_struct`, sets its header fields as `png_set_IHDR` would for the input's header (width 1 to 70,
height 1 to 70, any of the 15 valid colour type and depth combinations, interlaced or not: the input's first bytes,
reduced into those ranges, and whether `PNG_INTERLACE` is in `transformations`, as `png_set_interlace_handling` sets
it), calls `png_read_start_row` and then `png_read_push_finish_row` until `pass` is 7 (at most 70 * 70 * 7 calls),
recording the tuple (`pass`, `row_number`, `num_rows`, `iwidth`) after each call, and, for an interlaced image with
handling on, runs `png_do_read_interlace` on the bytes that follow in the input for each row. The oracle does the
same through `fuzz/ffi/Png/Ffi/Unit/Rows.lean`; the tuples and the expanded rows are compared. The stable words:
`rows: the start values differ`, `rows: the pass sequence differs`, `rows: an expanded row differs`.

A harness is two files: `fuzz/unit/rows_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Rows.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Rows)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `rows_diff` compares the per-call tuples of `png_read_start_row` and `png_read_push_finish_row` and the expanded rows of `png_do_read_interlace` with the oracle's.
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/rows_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh rows 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/unit/rows_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Rows.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. C code is built out of tree (`projects/libpng/fuzz/build/`, ignored by git); harnesses follow `projects/libpng/fuzz/README.md` (written by task `libpng/fuzz/ffi`): a harness is a file `fuzz/unit/NAME_diff.c` with its Lean module `fuzz/ffi/Png/Ffi/Unit/<Name>.lean`, and `build.sh` builds it by glob, so no shared file lists it. libpng is `projects/libpng/upstream` (libpng 1.6.59) in its default configuration, built with the portable C filters (no SIMD) and with sanitizers; cite it as `file.c:LINE` after reading the lines. The Lean side (`Png.Oracle`, `Png.Decoder`) is reached through `@[export]` functions; zlib (outside the formalization) through the shim of `fuzz/ffi`.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.
