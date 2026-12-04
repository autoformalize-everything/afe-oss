# Fuzz: libpng against the oracle on whole datastreams

The standing check that `Png.Oracle` is libpng. `fuzz/unit/read_diff.c` gives its input, a datastream, to
`libpng_app_decode` (libpng's progressive reader, the whole input in one `png_process_data` call, with
the sanitizers on: a memory error in libpng is itself a finding, and an upstream bug) and to the oracle's
`Png.Oracle.App.decodeAll` with the real zlib (`Png.Ffi.Zlib.real`), through the module
`fuzz/ffi/Png/Ffi/Unit/Read.lean` (`Png.Ffi.Unit.Read`, an `@[export]` over `Png.Oracle.App.decodeAll` and
`encode`), and aborts unless the two give the same canonical bytes (`docs/PLAN.md`, "How the decoder and the
oracle meet"). The kinds of disagreement, as the stable words of `unit_fail`: `read: libpng accepts and the
oracle rejects`, `read: libpng rejects and the oracle accepts`, `read: both accept and the images differ`. It
skips inputs for which `libpng_app_skip` says the header claims more than 2^24 samples. Inputs are at most 64
kB (`-max_len`); `LLVMFuzzerCustomMutator` is `png_custom_mutate` (`libpng/fuzz/mutator`), so that most mutated inputs
keep valid CRCs and zlib streams. With `AFE_FUZZ_DUMP=PATH` it writes libpng's canonical bytes to PATH and compares
nothing.

The first minute of fuzzing is this task's acceptance test of the oracle's most used paths: read what the
disagreements say, in `debug`, and report them as `followups`; do not edit the oracle (it is other tasks'
files; the standing campaign `read` in `plan/fuzz.toml` files each distinct finding as a task with the oracle
in its paths).

A harness is two files: `fuzz/unit/read_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Read.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Read)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `build/read_diff` compares libpng's and the oracle's canonical bytes as above, honours `AFE_FUZZ_DUMP`, and finds the three kinds of disagreement when given a deliberately wrong oracle (the summary says how that was checked: for instance an environment variable of the Lean module that flips one sample).
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/read_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh read 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/unit/read_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Read.lean`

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
