# Fuzz: libpng's IHDR check against the oracle's

A unit harness for `png_check_IHDR` (`png.c:1960-2122`) against `Png.Oracle.Ihdr.checkIHDR` (`libpng/oracle/ihdr`): the
function takes the seven header fields and reports each invalid one with a warning and the whole with `png_error`
"Invalid IHDR data". Input layout: 4 bytes of width, 4 of height, then bit depth, colour type, interlace
method, compression method, filter method (13 bytes; a shorter input is skipped), plus, in the next two bytes, the
user limits (0 meaning the default 1,000,000; otherwise the value `1 + v` so that small limits are tried too) that
the harness sets with `png_set_user_limits` on the C side and in the oracle's `Config`. The function is a global
symbol of the library. Both sides are run on a fresh read struct with warnings recorded; compared: whether
`png_error` was raised, and the list of warning texts in order. The stable words: `ihdr: libpng accepts and the oracle
rejects`, `ihdr: libpng rejects and the oracle accepts`, `ihdr: the warnings differ`. The campaign needs almost no
seeds: the fuzzer finds 13-byte inputs quickly, and libFuzzer's `-max_len=16` keeps it there.

A harness is two files: `fuzz/unit/ihdr_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Ihdr.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Ihdr)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `ihdr_diff` compares `png_check_IHDR` with the oracle on the headers the input encodes, including the user limits.
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/ihdr_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh ihdr 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/unit/ihdr_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Ihdr.lean`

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
