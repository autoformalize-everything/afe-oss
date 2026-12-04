# Fuzz: a structure-aware mutator for PNG datastreams

A byte-level mutation of a PNG nearly always breaks a CRC (libpng ends on the first critical chunk with a wrong one: `png_crc_finish_critical`,
`pngrutil.c:311-357`, raises `png_chunk_error(png_ptr, "CRC error")` unless the CRC action says to use the data) or the zlib stream's Adler-32 (a wrong one loses the image when it is in the IDAT chunk that completes the image, as it
usually is: `docs/PLAN.md`, "The reference application"), and then both sides only say "error" and the fuzzer learns nothing about
filters, Adam7 or palettes. Write the mutator the `read` and `decoder` harnesses use
(`libpng/fuzz/read-diff`, `libpng/fuzz/decoder-diff`), in `fuzz/ffi/png_mutator.c` and `.h` (compiled into
every program by `build.sh`'s glob over `fuzz/ffi/*.c`):

- `size_t png_mutate_fix_crcs(uint8_t *data, size_t size)`: walks the chunks by their length fields (stopping at the
  first chunk that runs past `size`) and rewrites each CRC in place with zlib's `crc32` over the type and data;
- `size_t png_mutate_idat(uint8_t *data, size_t size, size_t max_size, unsigned seed)`: inflates the concatenated
  IDAT data with zlib, applies a few seeded mutations to the filtered bytes (flip a bit; change a row's filter byte
  to 0..5; truncate; extend; duplicate a row), deflates again (level and strategy chosen from `seed`, or stored
  blocks) with a correct Adler-32, and writes it back as one IDAT chunk or several (a seeded split) with correct
  CRCs, the other chunks copied; the result is at most `max_size` bytes (the input unchanged if it does not
  fit or has no inflatable IDAT);
- `static inline size_t png_custom_mutate(uint8_t *data, size_t size, size_t max_size, unsigned seed)` in the
  header: what a harness's `LLVMFuzzerCustomMutator` calls: libFuzzer's `LLVMFuzzerMutate` first, then half the
  time `png_mutate_fix_crcs`, and one time in four `png_mutate_idat` (which fixes the CRCs itself).

The harness `fuzz/unit/mutator_diff.c` (module `Png.Ffi.Unit.Mutator`) tests the mutator against the oracle's own
code: after `png_mutate_fix_crcs`, every chunk that lies inside the input has the CRC `Png.Oracle.Chunk.crc32`
computes (`libpng/oracle/chunk`) for it, and after `png_mutate_idat` the IDAT data inflates (zlib) to exactly the
mutated filtered bytes the mutator reports through an out-parameter (compiled in for the test). Its input is any
bytes, mutated with `seed` taken from the first four bytes.

A harness is two files: `fuzz/unit/mutator_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/Mutator.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_Mutator)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `png_mutate_fix_crcs` and `png_mutate_idat` are as above, and `mutator_diff` finds no chunk whose CRC the oracle's CRC contradicts and no IDAT that does not inflate to the mutated bytes, on the seeds and in the minute's run.
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/mutator_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh mutator 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/ffi/png_mutator.c`
- `projects/libpng/fuzz/ffi/png_mutator.h`
- `projects/libpng/fuzz/unit/mutator_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Mutator.lean`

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
