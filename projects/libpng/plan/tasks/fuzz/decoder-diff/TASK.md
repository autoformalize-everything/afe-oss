# Fuzz: the decoder against the oracle

The standing check that the decoder, written from the standard, with `Quirks.libpng` does what libpng does: the
decoder's output is compared with the oracle's, which `libpng/fuzz/read-diff` keeps equal to libpng's, so that
the three (decoder, oracle, libpng) stay equal on whole-input decodes, and the `Png.Spec.Quirks` fields are
complete. `fuzz/unit/decoder_diff.c` gives its input to `Png.Decoder.Decode.decode Png.Ffi.Zlib.inflate
Png.Spec.Quirks.libpng` (the real zlib, call by call, `libpng/fuzz/ffi`) and to `Png.Oracle.App.decodeAll` with
`Png.Ffi.Zlib.real`, both through
`fuzz/ffi/Png/Ffi/Unit/Decoder.lean` (`Png.Ffi.Unit.Decoder`), compares the canonical bytes, and on a disagreement
also runs `libpng_app_decode`, so that the finding says who is the odd one out. The stable words: `decoder: the
decoder differs from the oracle and libpng`, `decoder: the oracle differs from the decoder and libpng`, `decoder:
the three differ`. It skips inputs for which `libpng_app_skip` says the header claims more than 2^24 samples;
inputs are at most 64 kB, with `png_custom_mutate` (`libpng/fuzz/mutator`) as the custom mutator.

A finding of the first kind is either a decoder bug (then `libpng/proofs/decode` should have caught it: that is
a finding about the proof's hypotheses) or, usually, a behaviour of libpng that no `Quirks` field describes: a new
deviation (`docs/DEVIATIONS.md`, `tools/check_deviations.py`). The first minute of fuzzing is this task's
acceptance test: report what it finds under `followups`, do not edit the decoder or the quirks (other tasks'
files; the campaign `decoder` in `plan/fuzz.toml` files each distinct finding as a task).

A harness is two files: `fuzz/unit/decoder_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Decoder.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Decoder)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `build/decoder_diff` compares the decoder and the oracle as above, and its three `unit_fail` lines are reachable (the summary says how each was provoked).
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/decoder_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh decoder 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/unit/decoder_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Decoder.lean`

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
