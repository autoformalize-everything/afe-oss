# Differential fuzzing: libpng, zlib and the Lean libraries from C

libFuzzer harnesses that feed the same input to libpng (the vendored `../upstream`, copied to
`build/` since `upstream/` is read-only, built with sanitizers) and to the Lean formalization
(`Png.Oracle`, `Png.Decoder`, `Png.Spec`, linked in as static libraries), and abort on any
disagreement. `docs/PLAN.md` ("The fuzzing layer", "The reference application", "zlib") says what
each harness compares and why; this file says how the pieces fit, and how to build and run them.

Layout (every path is relative to `projects/libpng/fuzz/`):

    build.sh               builds libpng, the Lean libraries and every program into build/
    run.sh NAME SECS       runs the unit harness NAME for SECS seconds
    ffi_smoke.c            the smoke test (build/ffi_smoke): every entry point of ffi/ once
    ffi/libpng_app.c       the reference application over libpng: libpng_app_decode and
    ffi/libpng_app.h       libpng_app_skip (the contract is in the header)
    ffi/zlib_shim.c        zlib behind the oracle's and the decoder's abstract inflate (C half of
    ffi/zlib_shim.h        Png.Ffi.Zlib), and the start of the Lean runtime (png_ffi_init)
    ffi/libpng_ffi.h       png_ffi_init: how a program starts one Lean module
    ffi/Png/Ffi/Zlib.lean  Png.Ffi.Zlib: `real : Png.Oracle.Zlib.Impl` and
                           `inflate : Png.Decoder.Zlib.Inflate`, over the shim
    ffi/Png/Ffi/Smoke.lean Png.Ffi.Smoke: the Lean half of the smoke test
    ffi/Png/Ffi/Unit/Bytes.lean   the format of the unit harnesses' calls into Lean
    ffi/Png/Ffi/Unit/NAME.lean    a unit harness's Lean module ("Unit harnesses" below)
    unit/unit.h            the unit harnesses' helpers
    unit/NAME_diff.c       the unit harnesses
    vm/*.c                 more C that every program links, if a task adds any (by glob)
    corpus/seed/           the 191 distinct PNG files of upstream/ (committed)
    seeds/png/             seeds this project made, written by make_seeds.py (committed)
    build/                 everything that is built, and build/artifacts/NAME/ (ignored by git)
    corpus/NAME/           what run.sh grows for a harness (ignored by git)

The standing campaigns that fuzz these harnesses for long are in `plan/fuzz.toml`.

## Build and run

From the repository root:

    projects/libpng/fuzz/build.sh
    projects/libpng/fuzz/build/ffi_smoke
    projects/libpng/fuzz/run.sh NAME 60

`build.sh` works from any directory (`CC` names the compiler, clang by default). `ffi_smoke` exits 0
when every check passes (see "The smoke test"). `run.sh NAME SECONDS` runs `build/NAME_diff` on
`corpus/NAME/`, which it creates and grows, and prints libFuzzer's final `stat::` lines. It builds
first when the harness is missing or a source (the harness, `ffi/`, the Lean libraries, libpng,
`build.sh`, `lakefile.toml`) is newer than it. The seeds are `seeds/NAME/` if there is such a
directory and `corpus/seed/` with `seeds/png/` otherwise. A crashing input is written to
`build/artifacts/NAME/crash-<sha1>`, after the harness has printed its `AFE-FUZZ:` line, and
`run.sh` exits non-zero. Arguments after the seconds go to libFuzzer, after the defaults
(`-timeout=60`), so they override them:

    projects/libpng/fuzz/run.sh NAME 3600 -fork=16 -ignore_crashes=1
    projects/libpng/fuzz/run.sh NAME 60 -max_len=4096

Reproduce a crash, and shrink it:

    projects/libpng/fuzz/build/NAME_diff projects/libpng/fuzz/build/artifacts/NAME/crash-...
    projects/libpng/fuzz/build/NAME_diff -minimize_crash=1 -runs=100000 \
        -exact_artifact_path=/tmp/min projects/libpng/fuzz/build/artifacts/NAME/crash-...

What `build.sh` builds, in this order:

1. **libpng**, from `upstream/*.c` and `upstream/*.h` copied to `build/upstream/`, with the prebuilt
   default configuration of `upstream/scripts/` as libpng's configuration header (libpng 1.6.59,
   benign read errors are warnings, `pngread.c:61-62`, `pngerror.c:308-319`). It is compiled with
   `-fsanitize=address,undefined,fuzzer-no-link` and with the portable C filters: every
   `PNG_*_OPT` is set to 0 (`pngpriv.h:118-209`; SSE is off unless `PNG_INTEL_SSE` is defined,
   `pngpriv.h:211-227`), so what runs is the code of the top-level directory, and the same on
   every machine.
2. **zlib** is the *system* zlib (`-lz`), which this repository does not vendor: the project's
   image has **zlib 1.2.13** (Debian `1:1.2.13.dfsg-1+deb12u1`; `ffi_smoke` prints the version it
   runs against). Its version decides what each `inflate` call does (how much input it takes, what
   it holds back when the room runs out) and the texts of its errors, so it decides the corners
   the oracle models (`docs/PLAN.md`, section 4, "zlib"). A different zlib may need the oracle,
   `Png.Oracle.Zlib.stored` and the smoke test looked at again.
3. **The Lean libraries**: `lake build PngFfi:static PngOracle:static PngDecoder:static
   PngSpec:static`. `PngFfi` (`ffi/Png/Ffi/`: zlib, the smoke test, the unit harnesses' modules)
   is not a default target of the Lake package, so `tools/verify.sh` does not build it. The link
   needs from `PngSpec` only the object of `Png.Spec.Quirks`, the one module the decoder
   imports from it.
4. **Every `ffi/*.c` and `vm/*.c`**, by glob, compiled once and linked into every program.
5. **`build/ffi_smoke`**, from `ffi_smoke.c`, and **`build/NAME_diff` for every `unit/NAME_diff.c`**
   (a loop over the glob: a harness is added by adding its files, and no list names them). The
   harnesses link libFuzzer (`-fsanitize=address,undefined,fuzzer`).

Every program links with `-no-pie` because clang 14's ASan can crash before `main` in
position-independent executables (see `projects/bzip2/fuzz/README.md`).

## Unit harnesses

Every harness of this project is a *unit harness*: it compares one piece of libpng (a function, a
whole read of a datastream, a program for the progressive reader) with the Lean counterpart that
mirrors it, so that tasks that add harnesses share no file.

A harness `NAME` is two files: `unit/NAME_diff.c` and its Lean module
`ffi/Png/Ffi/Unit/<Name>.lean` (`<Name>` is `NAME` capitalised, without `_`: `PushVm` for
`push_vm`). Adding the two files is all it takes: `build.sh` builds `unit/*_diff.c` by glob, the
Lake library `PngFfi` builds `Png.Ffi.Unit.*` by glob, and no shared file lists them
(`tools/check_fuzz.py` checks that each harness has its module and starts it). Its header comment
gives the input layout, what each side is given and the preconditions of the C function with the C
lines they come from. It starts its Lean module in `LLVMFuzzerInitialize` with
`unit_init(initialize_libpng_Png_Ffi_Unit_<Name>)` (the package is `libpng`, so the module
`Png.Ffi.Unit.<Name>` is initialized by `initialize_libpng_Png_Ffi_Unit_<Name>`; the modules it
imports come with it), and calls the Lean side through `@[export]` functions, which it declares
`extern`. On a disagreement it prints the details (both results) on lines of their own and then
`unit_fail("<what>")`, which prints one `AFE-FUZZ:` line in stable words and aborts; the words
carry no numbers, because the fuzz runner files one task per distinct line. An input that does not
fit the layout is skipped (the harness returns 0), never a failure: `tools/check_fuzz.py --build`
runs every harness on the 191 PNG files of `corpus/seed`, whatever their layout.

The calls into Lean take and return `ByteArray`s and machine numbers only, so that C needs no
knowledge of Lean's object layout. `ffi/Png/Ffi/Unit/Bytes.lean` defines the format: a number in
an array is a 32-bit little-endian word (an `Int` in two's complement), a byte string is a
`ByteArray`, and a single number is a `UInt32` or `UInt64` argument or result. `unit/unit.h` is
the C side: `unit_words` and `unit_bytes` make a `ByteArray` from words or bytes, `unit_word`,
`unit_byte`, `unit_size`, `unit_data` and `unit_equal` read one, and `unit_input` with `unit_u8`,
`unit_u16` and `unit_u32` reads the fuzz input front to back (past its end every byte is 0, so any
input is valid). Lean's `@[export]` functions take their arguments owned (the call consumes them)
and return an owned result, which the caller releases with `lean_dec`; name each export after its
module (`png_filter_lean_...`), since the exports of all harnesses share one namespace of C
symbols. A process starts one Lean module (`ffi/libpng_ffi.h`: `png_ffi_init`, which `unit_init`
calls). `png_ffi_init` switches the leak checker off while Lean's module initialization runs,
because that keeps some constants (GMP numbers) for the life of the process; everything else a
harness is given must be released with `lean_dec`, or LeakSanitizer reports it.

## `AFE-FUZZ:` and `AFE_FUZZ_DUMP`

`unit_fail(what)` prints `AFE-FUZZ: <what>` to stderr and aborts. `what` names the kind of
disagreement in stable words, without numbers (`read: libpng accepts and the oracle rejects`):
afe-fleet's fuzz runner files one task per distinct line (`plan/fuzz.toml`), so a line with a
number in it would file one task per input. The details (which entry, both values) are printed
before, on lines of their own; `unit_show(label, data, size)` prints a hex dump of at most 256
bytes.

A harness that records libpng's result for others to compare with calls
`unit_dump("AFE_FUZZ_DUMP", bytes, size)` first. When the environment variable `AFE_FUZZ_DUMP` is
set, that writes the `size` bytes, which are *libpng's* result for the input (not the Lean side's),
to the file the variable names, replacing it, and returns 1: the harness then returns 0 without
comparing anything. `libpng/tests/golden` records its vectors this way, on one input at a time:

    AFE_FUZZ_DUMP=/tmp/out projects/libpng/fuzz/build/NAME_diff input.bin

## The reference application

The reference application turns progressive reader callbacks into a single outcome for comparison
with the oracle (`docs/PLAN.md`, "The reference application"). It exposes two functions.

- `libpng_app_decode(data, size, &out, &out_size)` runs libpng's progressive reader
  (`png_process_data`, the whole input in one call, libpng's default configuration, no transform)
  and returns the canonical bytes of `Png.Spec.Outcome.encode` in a `malloc`ed buffer
  (see `ffi/libpng_app.h` for the encoding and `checks/spec/outcome.lean` for the 25-byte
  example). The application requires both info and end callbacks, every expected row and
  no libpng error. Otherwise it returns the single error byte `00`. It counts warnings per
  decode and omits them from the outcome. It keeps rows as they arrive and allocates the
  image result only once all rows have arrived.
- `libpng_app_skip(data, size)` tells harnesses to skip inputs whose first IHDR claims more than
  2^24 samples. The guard requires all 13 data bytes and all four CRC bytes, like the progressive
  reader (`pngpread.c:27-29`, `pngpread.c:240-246`). It does not validate the checksum.

`libpng_app_decode` returns `LIBPNG_APP_OK` for either outcome. It returns `LIBPNG_APP_FAILED`
if the application cannot allocate memory or the caller supplies invalid arguments.

## zlib behind the abstract interfaces

`Png.Ffi.Zlib.real` implements the oracle's `Png.Oracle.Zlib.Impl`. It reports zlib's return code,
input consumed, output bytes and `msg`. `Png.Ffi.Zlib.inflate` implements the decoder's
`Png.Decoder.Zlib.Inflate`, which has the same call semantics as the spec's separate
`Png.Spec.Zlib.Inflate` type (`docs/PLAN.md`, section 4). The decoder gets the input count,
output bytes and a status of `streamEnd`, `needMore` or `dataError`.

Both interfaces use `inflateInit2(strm, 0)` and the oracle's reset uses `inflateReset2(strm, 0)`,
matching the default progressive reader with the system zlib (`pngrutil.c:462-501`). Each step
in `ffi/zlib_shim.c` makes one direct `inflate(strm, Z_SYNC_FLUSH)` call. The IDAT reader uses
this flush mode (`pngpread.c:541`, `pngpriv.h:1725-1729`) through a wrapper that can reject the
first byte before calling zlib (`pngrutil.c:530-545`). The shim leaves that check to the reader.

Each Lean external object owns a `z_stream`. The shim updates an exclusive object in place
(`lean_is_exclusive`) and uses `inflateCopy` for a shared state, including the initial constant.
This lets two runs continue independently from the same state.

## The smoke test

`build/ffi_smoke` exits 0 when every check passes. It reports each disagreement with
`ffi_smoke: FAILED: ...` and exits 1 if it found any. The checks cover the following cases.

- The reference application must produce the expected bytes for the 2x2 grey image, invalid
  inputs, the 21 quirk witnesses of `checks/spec/quirks.lean` and `unusedInFinalIdat`. The
  tables in `ffi_smoke.c` use the libpng outcomes from `checks/spec/decode.lean`.
- The test builds 120 images covering all 15 colour type and bit depth pairs, four sizes,
  plain and Adam7. It checks the final IEND chunk and the decoded samples. The guard tests
  cover the 2^24 sample limit and every prefix of a header claiming too many samples.
- Both zlib interfaces run seven schedules on a compressed stream, its stored-block encoding,
  six malformed streams and one requesting a preset dictionary. Each record must match the
  corresponding fields from a direct C call to zlib. The schedules include empty input windows,
  zero output room and an early stop. Other checks cover reset and two independent continuations
  from a shared state.
- The stored-block references `Png.Oracle.Zlib.stored` and `Png.Decoder.Zlib.stored` must
  match the same records on the stored stream and the seven exceptional cases.
- A fixed seed gives 300 more comparisons with varying input windows and output room. The
  streams include whole, truncated and modified data.
- The words of `Png.Ffi.Unit.Bytes` must match those of `unit/unit.h`.

`Png.Ffi.Smoke` (the Lean half) says how a schedule is run and what a record holds.

## Seeds

`corpus/seed/` holds the 191 PNG files of `upstream/` (one per content, named after their path
there with `/` as `__`); `seeds/png/` holds the files `make_seeds.py` writes (every colour type and
bit depth, Adam7, the zlib strategies, each ancillary chunk, IDAT layouts, damaged CRCs), which
cover what the upstream files do not. A harness without a `seeds/NAME/` of its own starts from both.
The corpora `run.sh` grows (`corpus/NAME/`) and `build/` are not committed.
