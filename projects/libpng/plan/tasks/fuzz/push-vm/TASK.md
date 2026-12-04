# Fuzz: the progressive reader as a byte-coded program, libpng against the oracle

The stateful fuzzer: the same byte-coded program drives libpng's `png_process_data` and the oracle's
`Png.Oracle.Vm.run`, and the two traces of what the application's callbacks saw are compared byte for byte.
`docs/PLAN.md` ("The VM") has the program format (opcodes and operands), the trace format and the normalisation
of warnings; `libpng/oracle/vm` implements the oracle's half, and `checks/oracle/vm.lean` has traces measured on
libpng. This task writes the libpng half and the harness:

- `fuzz/vm/vm.c` and `vm.h`: `vm_run(prog, prog_len, data, size, &trace, &trace_len)`: creates a read
  struct with an error and a warning function that record events, `png_set_progressive_read_fn` with an info,
  a row and an end callback that record events as `docs/PLAN.md` says (the info callback calls
  `png_set_interlace_handling` once if `SETINTERLACE` was executed, and `png_start_read_image` on its first
  call), executes the instructions (`FEED n`: `png_process_data` with the next `min(n, left)` bytes, `FEEDALL`;
  the settings call `png_set_crc_action`, `png_set_benign_errors`, `png_set_user_limits`,
  `png_set_chunk_cache_max`, `png_set_chunk_malloc_max`; `RESUME` lets the program go on feeding after an error,
  as `longjmp` returns to the `setjmp`), and returns the trace in the format of the PLAN with the unmirrored-chunk
  warnings dropped. `fuzz/vm/vmprog.py` writes programs (for the seeds and for tests).
  The read struct is made with `png_create_read_struct_2` and the harness's own `malloc` and `free` functions (the types
  `png_malloc_ptr` and `png_free_ptr`, `png.h:885-888`; `PNG_USER_MEM_SUPPORTED` is defined, `scripts/pnglibconf.h.prebuilt:131`),
  which keep a table of the live blocks. `vm_run` ends with `png_destroy_read_struct` on every path, after an error
  recovered by `longjmp` and after `RESUME` as well. A block still live after it is a leak: `unit_fail("push-vm: libpng
  leaked memory")`; a `free` of a pointer that is not in the table is `unit_fail("push-vm: libpng freed a pointer it did not
  allocate")`. No allocation is made to fail (the oracle does not model memory exhaustion). These two checks judge libpng
  alone, so on a run without `RESUME` a finding of either kind is an upstream bug (`docs/upstream-bugs/`), not a change
  to the oracle. After `RESUME` it is not. libpng's errors do not return to their caller
  (`libpng-manual.txt:4258-4264`), and the manual's answer to one is `png_destroy_read_struct`
  (`libpng-manual.txt:419-421`), so feeding the struct again is the harness using libpng outside its contract. On such
  a run, the harness frees the blocks still in its table after `png_destroy_read_struct` and reports nothing about
  memory. The traces are still compared, because the oracle mirrors libpng's code there too.
- `fuzz/unit/push_vm_diff.c` and `fuzz/ffi/Png/Ffi/Unit/PushVm.lean` (`Png.Ffi.Unit.PushVm`: an `@[export]` over
  `Png.Oracle.Vm.run` with `Png.Ffi.Zlib.real`, `filterWarnings` and `encodeTrace`): the harness. Its input is one
  byte `n`, then `n` bytes of program, then the datastream; the program is what `decodeProgram` reads of those
  `n` bytes (it stops at `END`, at a byte that is no opcode, or at a truncated operand), and an input shorter than
  `1 + n` is skipped. The harness aborts unless the two traces are equal; the stable words: `push-vm: the traces
  differ in an info event` (and `a row event`, `a finish event`, `a warning`, `an error`, and `the oracle's trace
  ends early`, `libpng's trace ends early`). With `AFE_FUZZ_DUMP=PATH` it writes libpng's trace to PATH. It skips
  inputs whose header claims more than 2^24 samples. Inputs are short, because what the harness explores is the
  program (at most 255 bytes) and not the size of the image: `plan/fuzz.toml` runs it with `-max_len=2048` (campaign
  `push-vm`) and with `-max_len=16384` (`push-vm-large`).
- `fuzz/seeds/push_vm/` (the directory `fuzz/run.sh push_vm` seeds from): 20 or so seeds, each a program and a
  datastream and at most 2 kB (the smaller `-max_len`, so that the small campaign keeps them whole): whole input in
  one piece, in one-byte pieces, in pieces that split a chunk header, a bad Adler-32 in pieces and whole
  (`docs/PLAN.md` explains why the results differ), an interlaced image with and without `SETINTERLACE`, a late
  IDAT, `SETCRC` with each action, a tiny `SETLIMITS`, `SETCHUNKCACHE 1`, `SETCHUNKMALLOC` below a chunk's size,
  `RESUME` after an error.

The first minute of fuzzing is the acceptance test of the oracle's VM: the traces of `checks/oracle/vm.lean` must
come out in both. Report the disagreements it finds under `followups`; the oracle's files are other tasks' (the
standing campaign `push-vm` in `plan/fuzz.toml` files each distinct finding as a task with the oracle in its paths).

A harness is two files: `fuzz/unit/push_vm_diff.c` and its Lean module `fuzz/ffi/Png/Ffi/Unit/PushVm.lean` (`fuzz/README.md`,
"Unit harnesses"; adding the two files is all it takes: `build.sh` builds `fuzz/unit/*_diff.c` by glob, the Lake
library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them). Its header comment gives the input
layout, what each side is given and the preconditions of the C function with the C lines they come from. It starts its
Lean module in `LLVMFuzzerInitialize` with `unit_init(initialize_libpng_Png_Ffi_Unit_PushVm)`. On a disagreement it
prints the details (both results) on lines of their own and then `unit_fail("<what>")`, which prints one
`AFE-FUZZ:` line in stable words and aborts; the words carry no numbers, because the fuzz runner files one
task per distinct line. An input that does not fit the layout is skipped (the harness returns 0), never a
failure: `check_fuzz.py --build` runs every harness on the 191 PNG files of `fuzz/corpus/seed`, whatever their layout.

## Done when

- `vm_run` produces, for the programs in `checks/oracle/vm.lean`'s traces, the same bytes the check's `#guard`s show (the summary compares them), and `build/push_vm_diff` aborts on a deliberately corrupted oracle trace.
- The leak check works: a throwaway build of `vm_run` that skips `png_destroy_read_struct` (outside the repository) makes the harness print `push-vm: libpng leaked memory`; the summary says so.
- `python3 projects/libpng/tools/check_fuzz.py --build` passes: `build.sh` builds `build/push_vm_diff` and it runs on every file of `fuzz/corpus/seed` (`-runs=0`).
- `projects/libpng/fuzz/run.sh push_vm 60` has run for a minute; the result's summary quotes libFuzzer's final `stat::` lines and either "no finding" or the `AFE-FUZZ:` lines it printed (a disagreement it finds is a finding for the standing campaign, `plan/fuzz.toml`: do not fix other tasks' files, and list it under `followups`).
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/vm/*`
- `projects/libpng/fuzz/unit/push_vm_diff.c`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/PushVm.lean`
- `projects/libpng/fuzz/seeds/push_vm/*`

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
