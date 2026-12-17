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
    corpus/seed/           the 191 PNG files of upstream/ (committed)
    seeds/png/             seeds this project made, written by make_seeds.py (committed)
    build/                 everything that is built, and build/artifacts/NAME/ (ignored by git)
    corpus/NAME/           what run.sh grows for a harness (ignored by git)

The standing campaigns that fuzz these harnesses for long are in `plan/fuzz.toml`.

## Build and run

From the repository root:

    projects/libpng/fuzz/build.sh
    projects/libpng/fuzz/build/ffi_smoke
    projects/libpng/fuzz/run.sh NAME 60

`build.sh` works from any directory (`CC` names the compiler, clang by default) and builds
everything each time, in about 20 seconds once Lake has built the libraries. `ffi_smoke` exits 0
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
   default configuration: benign errors are warnings, `pngread.c:61-62`). It is compiled with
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

Every program is linked `-no-pie`: clang 14's ASan crashes at startup (a bare `SIGSEGV`, before
`main`, with no output) in some runs of a position-independent executable. Measured with clang
14.0.6 on the host kernel 7.0.0-31-generic: 8 of 40 starts of `ffi_smoke` linked that way crashed
(exit status 139), and none of 40 linked `-no-pie`; a program whose first statement writes a line
to stderr, built with `-fsanitize=address,undefined -pie`, crashed in 10 of 60 starts, none of
which printed it. `projects/bzip2/fuzz/README.md` attributes the crash to kernels that randomise
`mmap` with 32 bits, which was not investigated here (`vm.mmap_rnd_bits` is not readable from the
image).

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

libpng does not decode a PNG, it calls an application back; what "libpng's outcome" is, is defined
by one small application (`docs/PLAN.md`, "The reference application"), which exists twice: in C
over the library, here, and in Lean over the oracle's events (`Png.Oracle.App`). The harnesses
that compare outcomes call it:

- `libpng_app_decode(data, size, &out, &out_size)` runs libpng's progressive reader
  (`png_process_data`, the whole input in one call, libpng's default configuration, no transform)
  and returns the canonical bytes of `Png.Spec.Outcome.encode` in a `malloc`ed buffer
  (`ffi/libpng_app.h` has the encoding; the 2x2 grey image of `docs/PLAN.md` is the 25 bytes
  `checks/spec/outcome.lean` shows). The outcome is an image only if libpng raised no error, the
  info and end callbacks ran and every row of the image arrived (the application's rule, not
  libpng's); otherwise it is the error, the one byte `00`. It keeps the rows as they arrive and
  never allocates by the header's claim.
- `libpng_app_skip(data, size)` says whether the first IHDR claims more than 2^24 samples; the
  harnesses skip those inputs (neither side's memory is what is being tested).

An error of libpng is not a failure of the application: it is the outcome. `libpng_app_decode`
returns `LIBPNG_APP_FAILED` only for what the outcome cannot say (no memory, an argument that
cannot be a datastream).

## zlib behind the abstract interfaces

The oracle takes `Png.Oracle.Zlib.Impl` and the spec and the decoder take
`Png.Decoder.Zlib.Inflate`: an abstract incremental `inflate`, so that nothing in the formalization
depends on a zlib (`docs/PLAN.md`, section 4). `Png.Ffi.Zlib` is where the real one comes in:
`real` and `inflate` are the same stream and the same call, `inflate(strm, Z_SYNC_FLUSH)` with an
input window and room for output, read as zlib's return code, `used`, the output and `msg` (for the
oracle) or as `streamEnd`, `needMore` or `dataError` (for the spec and the decoder). `init` is
`inflateInit2(strm, 0)` and `reset` `inflateReset2(strm, 0)`, as libpng starts and restarts its
stream (`pngrutil.c:462-501`). The state is an external object holding the `z_stream`
(`ffi/zlib_shim.c`); the interface is pure, so a call is made in place when nothing else refers to
the state (`lean_is_exclusive`: a run that uses each state once copies nothing) and on an
`inflateCopy` of it otherwise. Neither library is proved to be zlib: the smoke test compares them
with zlib called directly.

## The smoke test

`build/ffi_smoke` calls each entry point and exits 0 when every check passes; each failed check
prints a line `ffi_smoke: FAILED: ...` and the exit status is 1. It checks:

- the reference application on the 2x2 grey image (the 25 bytes), on inputs that are not images,
  and on the 21 quirk witnesses of `checks/spec/quirks.lean` and `unusedInFinalIdat`: the outcomes
  are the libpng outcomes that `checks/spec/decode.lean` states for them (the tables are copied
  from those files); on 120 images the program builds itself (the 15 colour type and bit depth
  pairs, four sizes, plain and Adam7), whose samples are known; and `libpng_app_skip` on headers
  either side of 2^24 samples;
- `Png.Ffi.Zlib.real` and `Png.Ffi.Zlib.inflate`, on a compressed stream, on its re-encoding in
  stored blocks, and on seven streams zlib rejects (a wrong Adler-32, a wrong header check, an
  unknown method, an invalid window size, invalid stored block lengths, an invalid block type, a
  preset dictionary), each with seven schedules of calls (the whole stream at once, byte by byte,
  13 bytes in and 5 out, 16 bytes of room, no room at first, empty windows, a run that stops
  early): the record of every call (return code, input used, output, `msg`) must equal that of
  zlib called directly from C with the same schedule. Each stream is also run through zlib once,
  to check that it ends with the return code and message it is named for. It also checks `reset`
  (the same schedule again on the stream a run ended in) and that two schedules that share their
  first calls and continue from one state do not see each other;
- `Png.Oracle.Zlib.stored` and `Png.Decoder.Zlib.stored` against the same records, on the streams
  of stored blocks and on those they reject as zlib does;
- the same comparisons on 300 pseudo-random streams (a fixed seed): random stored blocks or
  zlib's output for random data, whole, cut, or with a byte changed, with random windows and room;
- the words of `Png.Ffi.Unit.Bytes` against `unit/unit.h`.

`Png.Ffi.Smoke` (the Lean half) says how a schedule is run and what a record holds.

## Seeds

`corpus/seed/` holds the 191 PNG files of `upstream/` (one per content, named after their path
there with `/` as `__`); `seeds/png/` holds the files `make_seeds.py` writes (every colour type and
bit depth, Adam7, the zlib strategies, each ancillary chunk, IDAT layouts, damaged CRCs), which
cover what the upstream files do not. A harness without a `seeds/NAME/` of its own starts from both.
The corpora `run.sh` grows (`corpus/NAME/`) and `build/` are not committed.
