# Fuzz: libpng's read filters against the oracle's

A unit harness for the filter routines against `Png.Oracle.Filter.readFilterRow` (`libpng/oracle/filter`): no
datastream, no CRC and no zlib stand between the fuzzer and the function. The C function is `png_read_filter_row`
(`pngrutil.c:4162-4177`), a global symbol of the library (declared in `pngpriv.h`, which the harness includes from
`build/upstream/`): it does nothing for a filter type outside 1 to 4 and otherwise calls the routine in
`pp->read_filter[]`, which `png_init_filter_functions` (`pngrutil.c:4125-4160`) fills on the first call from
`pp->pixel_depth` (so each input gets a fresh `png_struct`, or the harness clears `read_filter[0]`); the routines
are `png_read_filter_row_sub`, `_up`, `_avg` and the two Paeth ones (`pngrutil.c:3962-4160`, the portable C code the
build uses). Input layout: one byte for the filter type (taken modulo 8, so that 0 and 5 to 7 are tried), one for
`pixel_depth` (the value modulo 9 indexes 1, 2, 4, 8, 16, 24, 32, 48, 64), two for `rowbytes` (1 to 2048, and at
least `(pixel_depth + 7) / 8`: the Avg routine computes `rowbytes - bpp` unsigned, `pngrutil.c:3997-4021`), then
`rowbytes` bytes of row and `rowbytes` of the previous row (a short input is padded with zeros). Both sides get
the same `png_row_info` (`width`, `rowbytes`, `pixel_depth`) and are compared on the row bytes. The stable words:
`filter: the oracle's row differs from libpng's`. A failing input is kept as a `#guard` in the unit tests of
`libpng/oracle/filter` (a finding task does that).

A harness is two files: `fuzz/unit/filter_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Filter.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Filter)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `filter_diff` calls `png_read_filter_row` on rows of every filter type and `pixel_depth` and compares the row and the warning with the oracle's.
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/filter_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh filter 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/unit/filter_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Filter.lean`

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
