# Fuzz: libpng, zlib and the Lean libraries from C

Make libpng, zlib and the Lean libraries callable from libFuzzer harnesses, and write the shared pieces every
harness uses. `docs/PLAN.md` ("The fuzzing layer", "The reference application", "zlib") says what each harness
compares and why; `projects/bzip2/fuzz/` is a worked example of the same layout (read its `build.sh`, `run.sh` and
`README.md` first; this project differs in that every harness is a *unit harness*, so that harness tasks do not
share a file). Builds go to `projects/libpng/fuzz/build/` (ignored by git).

- `fuzz/build.sh` (POSIX `sh`, any working directory): copies `upstream/*.c *.h` and
  `upstream/scripts/pnglibconf.h.prebuilt` (as `pnglibconf.h`: the default configuration) to `build/upstream/`
  (`upstream/` is read-only) and builds libpng with clang and `-fsanitize=address,undefined,fuzzer-no-link`, the
  portable C filters (`-DPNG_ARM_NEON_OPT=0` and the other `PNG_*_OPT=0`: `pngpriv.h:118-146`; SSE is off unless
  `PNG_INTEL_SSE` is defined, `pngpriv.h:211-226`) and the *system* zlib (`-lz`; say its version in the README: it
  decides zlib's error messages, `docs/PLAN.md`, "zlib"); builds the Lean static libraries (`lake build PngFfi:static`
  and the `PngOracle`, `PngDecoder` and `PngSpec` libraries it links: the decoder's one import from the spec is
  `Png.Spec.Quirks`, so only that module's object is needed at link time); compiles every `fuzz/ffi/*.c` and
  `fuzz/vm/*.c` (by glob: a later task adds its C files without editing this one) and links them into every
  program; builds `build/ffi_smoke` from `fuzz/ffi_smoke.c`; and builds every `fuzz/unit/NAME_diff.c` into
  `build/NAME_diff` by the loop `for source in fuzz/unit/*_diff.c; do` that `tools/check_fuzz.py` looks for. Every
  program is linked `-no-pie` (clang 14's ASan crashes at startup in some position-independent executables).
- `lakefile.toml`: the `lean_lib` `PngFfi` (`srcDir = "fuzz/ffi"`, `roots = ["Png.Ffi.Zlib", "Png.Ffi.Smoke"]`,
  `globs = [..., "Png.Ffi.Unit.+"]`, `defaultFacets = ["static"]`, not a default target: `verify.sh`'s `build` stage
  stays as fast as before). The package is `libpng`, so a module's initializer is
  `initialize_libpng_Png_Ffi_Unit_<Name>`, the name `check_fuzz.py` looks for.
- `fuzz/run.sh TARGET SECONDS [LIBFUZZER-OPTION...]`: as bzip2's: runs `build/TARGET_diff` for SECONDS seconds on
  `fuzz/corpus/TARGET/` (created, grown, ignored by git), seeded from `fuzz/seeds/TARGET/` if that exists and, for
  every harness without such a directory, from `fuzz/corpus/seed/` and `fuzz/seeds/png/`; rebuilds when a source is
  newer than the harness; artifacts to `build/artifacts/TARGET/`; further arguments go to libFuzzer.
- `fuzz/ffi/Png/Ffi/Zlib.lean` (module `Png.Ffi.Zlib`) and `fuzz/ffi/zlib_shim.c`: zlib behind the two abstract
  interfaces. `real : Png.Oracle.Zlib.Impl`: `State` is an external object holding a `z_stream`; `init` is
  `inflateInit2(strm, 0)`, `reset` is `inflateReset2(strm, 0)`, and `inflate` makes one `inflate(strm, Z_SYNC_FLUSH)`
  call with the given input and output room, in place when the state object is not shared (`lean_is_exclusive`) and on
  an `inflateCopy` of it otherwise, so that the interface is pure and a linear run copies nothing.
  `inflate : Png.Decoder.Zlib.Inflate`: the same state and the same call (`init` is `inflateInit2(strm, 0)`, `step`
  is one `inflate(strm, Z_SYNC_FLUSH)` call with the given input and room, in place or on a copy as above), for the
  spec's and the decoder's call-by-call reading (`libpng/spec/zlib`). `Z_STREAM_END` is `streamEnd`, `Z_OK` and
  `Z_BUF_ERROR` (no progress) are `needMore`, and any other return is `dataError`. `used` is the input the call
  consumed and `out` the bytes it wrote. Both read what libpng reads of a `z_stream`: `pngrutil.c:425-521` for
  how libpng starts and resets it.
- `fuzz/ffi/libpng_app.c` and `.h`: the reference application in C, as `docs/PLAN.md` ("The reference application")
  defines it: `libpng_app_decode(data, size, &out, &out_size)` runs libpng's progressive reader on the whole input
  in one `png_process_data` call and returns the canonical outcome bytes (`Png.Spec.Outcome.encode`'s). It
  never allocates by the header's claim: it keeps only the rows that arrive, and `libpng_app_skip(data, size)`
  says whether the IHDR in the first bytes claims more than 2^24 samples (the harnesses skip those inputs: neither
  side's memory is what is being tested).
- `fuzz/unit/unit.h`: the helpers of the unit harnesses (read bzip2's `unit/unit.h`): `unit_init`, `unit_fail`, the
  `ByteArray` constructors and accessors, `unit_dump(const char *env, bytes)` (when the environment variable
  `AFE_FUZZ_DUMP` is set, a harness that supports it writes *libpng's* result to that file instead of comparing; used
  by `libpng/tests/golden` to record vectors), and `libpng_ffi.h`'s `png_ffi_init`: a process starts one Lean module.
- `fuzz/ffi/Png/Ffi/Unit/Bytes.lean`: the format in which the unit harnesses pass numbers and byte strings
  (numbers as 32-bit little-endian words), with `@[export]` helpers.
- `fuzz/ffi_smoke.c` and `Png.Ffi.Smoke`: call each entry point once and exit 0: the C application on the 2x2 grey
  image of `docs/PLAN.md` gives the 25 bytes `checks/spec/outcome.lean` shows; `real` on a compressed stream and
  on its stored-block re-encoding gives the same output as zlib called directly from C with the same input and
  room schedule, and as `Png.Oracle.Zlib.stored` on the stored one; `inflate` gives the same calls' results as
  `real`, and as `Png.Decoder.Zlib.stored` on the stored stream.
- `fuzz/README.md`: the layout, the build and run commands, the unit-harness protocol (the paragraph the harness
  tasks repeat), the `AFE-FUZZ:` convention, `AFE_FUZZ_DUMP`, the `-no-pie` reason. It names only files that exist
  (`tools/check_fuzz.py` checks it).

## Done when

- `projects/libpng/fuzz/build.sh` builds libpng, the Lean libraries and `build/ffi_smoke` in the project image, and `build/ffi_smoke` exits 0.
- `python3 projects/libpng/tools/check_fuzz.py` passes; `lake build PngFfi:static` is not part of `verify.sh`'s default `build` stage.
- `libpng_app_decode` reproduces, on the 21 quirk witnesses of `checks/spec/quirks.lean`, the libpng outcomes of `checks/spec/decode.lean`: the smoke test (or a second program `build.sh` links) compares them, and the summary quotes the result.
- `projects/libpng/tools/verify.sh` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/fuzz/build.sh`
- `projects/libpng/fuzz/run.sh`
- `projects/libpng/fuzz/README.md`
- `projects/libpng/fuzz/ffi_smoke.c`
- `projects/libpng/fuzz/unit/unit.h`
- `projects/libpng/fuzz/ffi/libpng_ffi.h`
- `projects/libpng/fuzz/ffi/libpng_app.c`
- `projects/libpng/fuzz/ffi/libpng_app.h`
- `projects/libpng/fuzz/ffi/zlib_shim.c`
- `projects/libpng/fuzz/ffi/zlib_shim.h`
- `projects/libpng/fuzz/ffi/Png/Ffi/Zlib.lean`
- `projects/libpng/fuzz/ffi/Png/Ffi/Smoke.lean`
- `projects/libpng/fuzz/ffi/Png/Ffi/Unit/Bytes.lean`
- `projects/libpng/lakefile.toml`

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

## Note

This task was held from 2026-12-04 to 2026-12-17: `tools/verify.sh` failed on master, in no file of
this task, because `tests/Png/Test/DecoderZlib.lean` and `SpecZlib.lean` declared the same names at the
root (`lean_audit.py` imports every module together). Each is now in its own namespace (afe-oss#191). Run the
task as written; an earlier attempt's PR may hold work to reuse.
