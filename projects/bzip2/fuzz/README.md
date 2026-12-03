# Differential fuzzing: the C library against the oracle

libFuzzer harnesses that feed the same input to the C library (built from
the vendored `../upstream`, copied to `build/` since `upstream/` is read-only, with sanitizers) and to the Lean oracle (linked in
as a static library), and abort on any disagreement.

Layout (the `bzip2/fuzz/*` tasks create it):

    ffi/                 Lean side: @[export] C entry points over Bzip2.Oracle, and their header
    build.sh             builds libbz2, the oracle library and the harnesses into build/
    run.sh TARGET SECS   runs one harness for SECS seconds on corpus/TARGET (seeded from
                         corpus/TARGET-seed if there is one, else corpus/seed; decompress also
                         from corpus/bzip2-tests)
    coverage.sh TARGET [DIR...]  which lines and branches of libbz2 the seeds (and DIR...) reach
    decompress_diff.c    same verdict (ok / magic / data / eof) and, on ok, the same bytes
    test_fix_crcs.sh     checks decompress_diff.c's CRC repair (multi-block streams; seconds)
    compress_diff.c      each side decompresses the other's output to the input, and the
                         two compressed streams are byte-identical
    stream_vm.c          libbz2's streaming API against itself and, built with
                         -DSTREAM_VM_ORACLE (the default), against the oracle's trace of the
                         same byte-coded program (VM_FORMAT.md)
    VM_FORMAT.md         the stream VM's wire format, fingerprints and checks: the contract
                         the Lean model of the VM follows
    unit/NAME_diff.c     unit harnesses: one internal libbz2 function against its oracle
                         function ("Unit harnesses" below)
    unit/unit.h          their helpers: the Lean module's start, ByteArrays, AFE-FUZZ lines
    vm/vmprog.py         writes VM programs (seeds, tests)
    vm/make_seeds.py     rewrites corpus/stream_vm-seed/
    corpus/seed/         committed seed inputs; build/ and other corpora are not committed
    corpus/bzip2-tests/  the bzip2-tests collection's .bz2 files under 100 kB ("Seeds" below)
    corpus/stream_vm-seed/  committed stream VM programs
    make_seeds.py        rewrites corpus/seed/

Build and run the FFI smoke test from the repository root:

    projects/bzip2/fuzz/build.sh
    projects/bzip2/fuzz/build/ffi_smoke

The C API is in `ffi/bzip2_oracle.h`. Each call returns a libbz2 status code or
`BZIP2_ORACLE_UNIMPLEMENTED` (-10), and fills a result whose buffer is released with
`bzip2_oracle_result_free`. `decompress_stream` also reports the consumed input bytes.

Every program is linked `-no-pie`: clang 14's ASan crashes at startup (a bare `SIGSEGV`, before
`main`) in some runs of a position-independent executable on kernels that randomise `mmap`
with 32 bits.

## Differential decompression

`decompress_diff.c` decompresses its input with libbz2's `BZ2_bzBuffToBuffDecompress` (one
stream, `small` 0, a 16 MiB output buffer) and with the oracle's `decompressStream`, and aborts
unless both give the same verdict (`ok`, `magic`, `data`, `eof`) and, on `ok`, the same bytes
and the same number of input bytes consumed. `BZ_OUTBUFF_FULL` is skipped (the oracle has no
output limit). The header comment of `decompress_diff.c` says how each verdict and the consumed
count are obtained.

A mutation inside a block nearly always breaks the block's CRC, and then both sides say `data`.
So the harness has its own mutator: after libFuzzer's mutation, half the time, `fix_crcs`
rewrites every CRC of the stream: each block's stored CRC becomes the CRC of the bytes the
block decompresses to, and the combined CRC after the end-of-stream magic becomes the
combination of the block CRCs, both as libbz2 computes them (`bzlib.c:824-835`). Mutated blocks
then decode, in any block of the stream, and their bytes are compared.

The blocks are found by libbz2's own progress, not by a scan for the block magic (which can
occur inside a block's data): `fix_crcs` has `BZ2_bzDecompress` decode the stream once and stop
at the first CRC error, takes the block's CRC from the decoder's state and writes it into the
stream, lets the decoder accept the block, and reads the bit position where the next magic
starts from the decoder's input position. If a block magic is there, the 32 bits after it, which
the decoder has not read yet, get a placeholder, so that the next block's CRC is an error too
and the decoder stops at it. Only CRC fields change; a stream broken before some block is
repaired up to there and left as it is after it. The header comment of `decompress_diff.c`
gives the steps and the cases. `sh projects/bzip2/fuzz/test_fix_crcs.sh` checks it: it
builds `decompress_diff.c` with `-DFIX_CRCS_TEST` (a `main` instead of the libFuzzer entry
points) and, on `corpus/seed/made-two-blocks.bz2` and a three-block stream made with the
vendored bzip2, damages every CRC, repairs them, and requires the original bytes back; it also
changes a byte of the second block and requires that libbz2 then fails, if at all, with
something other than a CRC error.

Run it from the repository root (it builds first when a source is newer than the binary):

    projects/bzip2/fuzz/run.sh decompress 120

It reads and grows `corpus/decompress/`, reads `corpus/seed/` and `corpus/bzip2-tests/`, and writes a crashing input to
`build/artifacts/decompress/crash-<sha1>`, after printing a stable disagreement line (for
instance `AFE-FUZZ: verdict libbz2=data oracle=eof`). The exit status is non-zero when it
found something. The standing campaign is configured in afe-tasks' `tasks/bzip2/fuzz.toml`
and run by `afe-fleet fuzz run`.

Longer campaigns: arguments after the seconds go to libFuzzer and override the defaults
(`-timeout=60`). In parallel, sharing one corpus and carrying on past crashes:

    projects/bzip2/fuzz/run.sh decompress 3600 -fork=16 -ignore_crashes=1

`-max_len=N` bounds the input size (by default the largest seed, 73732 bytes); small inputs run
much faster. Every crash lands in `build/artifacts/decompress/`. Shrink the corpus now and then
(`-merge=1` into a fresh directory, then replace `corpus/decompress/` with it):

    projects/bzip2/fuzz/build/decompress_diff -merge=1 /tmp/merged \
        projects/bzip2/fuzz/corpus/decompress projects/bzip2/fuzz/corpus/seed \
        projects/bzip2/fuzz/corpus/bzip2-tests

Reproduce and minimise a crash:

    projects/bzip2/fuzz/build/decompress_diff projects/bzip2/fuzz/build/artifacts/decompress/crash-...
    projects/bzip2/fuzz/build/decompress_diff -minimize_crash=1 -runs=100000 \
        -exact_artifact_path=/tmp/min projects/bzip2/fuzz/build/artifacts/decompress/crash-...

The first line runs the one input and prints the failed check. The second writes a smaller
input with the same crash to `/tmp/min` (it accepts any crash; check that `/tmp/min` prints the
same check). Compare with the vendored `bzip2 -d` and the oracle CLI:

    b=$(sh projects/bzip2/tests/vectors/build-bzip2.sh)
    "$b/classify" /tmp/min /tmp/min.out                       # ok | magic | data | eof
    (cd projects/bzip2 && lake build bzip2-oracle && .lake/build/bin/bzip2-oracle -d < /tmp/min)

`classify` and the oracle CLI decode concatenated streams as `bzip2 -d` does; the harness looks
at the first stream only. A disagreement is either an oracle bug, fixed in
`oracle/Bzip2/Oracle/Decompress*` with the input added as a golden case in
`tests/vectors/generate.py`, or a question for the spec (`bzip2/spec/*`).

## Differential compression

`compress_diff.c` uses the first input byte to choose a level, `1 + byte % 9`, and compresses
the remaining bytes with both libbz2 and the oracle. It checks that each side decompresses the
other side's stream to those bytes. The C compressor uses `workFactor = 0`, which libbz2 treats
as 30 (`bzlib.c:1269`). A mismatch prints a stable `AFE-FUZZ:` reason before aborting.

It also compares the two compressed streams byte for byte, since the oracle's compressor is
byte-exact. That check is on by default. To leave only the round trips, change the
`#define AFE_FUZZ_BYTE_EXACT` in `compress_diff.c` to 0: `build.sh` takes no extra compiler
flags, and the edit makes `run.sh` rebuild.

Run the committed seeds with:

    projects/bzip2/fuzz/run.sh compress 60 -runs=0

The seeds include `sample1.bz2` and `sample2.bz2` (32348 and 73732 bytes), which to this
harness are input data, and already compressed, so run-length coding barely shortens them:
their blocks go to `mainSort`. `BZ2_blockSort` (`blocksort.c:1044`) uses it for blocks of
10000 bytes or more after run-length coding, and sorts again with `fallbackSort` when a block is
too repetitive for its work budget (`blocksort.c:1076-1079`).

A corpus without large inputs stays small: libFuzzer lengthens inputs slowly, and from an empty
corpus a 90-second run stayed under 100 bytes. `-len_control=0` lets it pick any length up to
`-max_len` from the start (in 90 seconds from an empty corpus, about 6700 coverage counters
instead of 4300):

    projects/bzip2/fuzz/run.sh compress 600 -max_len=150000 -len_control=0

## The stream VM

`stream_vm.c` runs a program of up to 256 operations against one compressing stream and two
decompressing ones (`small` 0 and 1, fed the same requests). The operations cover building
input, `Init`/`Compress`/`Decompress`/`End` with chosen buffer sizes and actions, flipping
bits in the compressed bytes and failing a chosen allocation. It checks libbz2 against itself:
the two decompressors agree, chunked decompression and compression agree with the one-shot
calls, nothing leaks, and `End` answers as documented. `VM_FORMAT.md` is the contract,
including the fingerprint line each step prints (`AFE_VM_TRACE=1` prints them all), which the
Lean model of the VM (`Bzip2.Oracle.StreamVM.trace`) reproduces.

The same source is also compared with that model, selected at compile time: `build.sh` builds
`build/stream_vm` with `-DSTREAM_VM_ORACLE`, linked against the oracle library, and
`STREAM_VM_ORACLE=0 projects/bzip2/fuzz/build.sh` builds the libbz2-only `build/stream_vm`
(no Lean needed) and stops. With the oracle, the program keeps its own fingerprint lines, and
once its own checks have passed it hands its input to the model (`bzip2_oracle_stream_vm`, in
`ffi/bzip2_oracle.h`: the program's bytes in, the lines out) and compares the two traces line
by line. At the first difference it prints both lines and

    AFE-FUZZ: stream VM: <op> differs from the oracle (<field>)

where `<op>` is the operation's name (`c_step:finish`, `d_init:comp`, ...) and `<field>` the
first token of the line that differs, `ret`, `in`, `out`, `crc` or `allocs`, or `line` for
anything else (an operand, a skip reason, a missing or extra line). It has no numbers, so the
fuzz runner groups by it. The leak check does not cover the oracle's call, which leaves a
Lean-runtime GMP number allocated.

    projects/bzip2/fuzz/run.sh stream_vm 60 -runs=0
    AFE_VM_TRACE=1 projects/bzip2/fuzz/build/stream_vm \
        projects/bzip2/fuzz/corpus/stream_vm-seed/byte-at-a-time-*

`vm/make_seeds.py` rewrites `corpus/stream_vm-seed/`; `git status` must show no change
afterwards. Calls outside the API are not made: `BZ2_bzDecompress` again
after `BZ_DATA_ERROR` or `BZ_MEM_ERROR` (undefined behaviour, a leak;
`docs/upstream-bugs/stream-vm-call-after-error.md`).

## Unit harnesses

A unit harness calls one internal libbz2 function directly and compares it with the oracle
function that follows it: no stream around it, so no CRC or header stands between the fuzzer
and the function, and the harness states exactly what the C function is given. The internal
functions are global symbols of the library objects (`docs/surface-area.md` §6); a `static`
one is reached by including its C file from `build/upstream/` in the harness.

A harness `NAME` is two files, and adding them is all it takes (no list names them):

- `unit/NAME_diff.c`: the libFuzzer harness. Its header comment gives the input layout and
  the C function's preconditions, with the C lines they come from. It starts its Lean module
  in `LLVMFuzzerInitialize` with `unit_init(initialize_bzip2_Bzip2_Ffi_Unit_NAME)`, and on a
  disagreement prints the details and then `unit_fail("NAME: ...")`, which prints one
  `AFE-FUZZ:` line in stable words (no numbers) and aborts.
- `ffi/Bzip2/Ffi/Unit/NAME.lean` (`NAME` capitalised, `Huffman` for `huffman`): module
  `Bzip2.Ffi.Unit.NAME`, the oracle calls the harness needs as `@[export]` functions over
  `ByteArray`s and machine numbers, in the format of `Bzip2.Ffi.Unit.Bytes` (numbers as
  32-bit little-endian words). The harness declares them `extern`.

`build.sh` builds every `unit/*_diff.c` into `build/NAME_diff`, the Lake library `Bzip2Ffi`
builds every `Bzip2.Ffi.Unit` module, and `run.sh NAME` runs it. A process starts one Lean
module (`ffi/bzip2_ffi.h`). `tools/check_fuzz.py` checks that each harness has its module and
starts it.

`unit/huffman_diff.c` is the reference harness: `BZ2_hbMakeCodeLengths`, `BZ2_hbAssignCodes`
and `BZ2_hbCreateDecodeTables` (`huffman.c:63-200`) against `Bzip2.Oracle.Compress.Huffman`
and `Bzip2.Oracle.Decompress.Huffman`, on any alphabet size, frequencies, lengths and
`minLen`/`maxLen` within the functions' preconditions. Its inputs are at most 778 bytes:

    projects/bzip2/fuzz/run.sh huffman 60 -max_len=800

## Seeds

`corpus/seed/` holds the upstream samples (`upstream/sample{1,2,3}.bz2`) and hand-made streams:
the empty stream, short level 1 and level 9 streams, runs for the run-length stages, two
concatenated streams, a stream with trailing garbage, a truncated stream, and a one-block
stream with the randomised flag set and its CRCs fixed so that it decodes. The `made-*` seeds
are blocks no compressor writes, built by `make_seeds.py` from a BWT output and an `origPtr`
of its choice: a run of 259, four equal bytes at the end of a block (with and without the count
byte), 18010 selectors, an `origPtr` that starts the walk elsewhere, 100 000 and 100 001 bytes
in a level-1 block, and two blocks. Each comment in `make_seeds.py` cites the C code involved.
Regenerate them:

    b=$(sh projects/bzip2/tests/vectors/build-bzip2.sh)
    python3 projects/bzip2/fuzz/make_seeds.py "$b"

`git status` must show no change afterwards.

`corpus/bzip2-tests/` is a second seed directory of the `decompress` target, which `run.sh`
reads after `corpus/seed/` (libFuzzer reads directories recursively). It is not under
`corpus/seed/` because `make_seeds.py` deletes and rewrites that directory. Its files, their
licenses and how it was made are in `corpus/bzip2-tests/README.md`. The directory is ignored by
the root `.gitignore` (`/projects/bzip2/fuzz/corpus/*/`), so a new file there needs
`git add -f`.

## Coverage

`coverage.sh TARGET [CORPUS_DIR...]` reports which lines and branches of libbz2 a harness
reaches. `TARGET` is named as for `run.sh` (`decompress`, `compress`, `stream_vm`, a unit
harness such as `huffman`). It builds libbz2 from `upstream/*.c` with
`-fprofile-instr-generate -fcoverage-mapping` into the directory `coverage` under `build/` (only libbz2 is
instrumented, so the report is about the C library and not the oracle or the harness), links
the harness against it, replays once (`-runs=0`) the seed directories `run.sh` uses for the
target and each `CORPUS_DIR`, merges the profile with `llvm-profdata` and prints `llvm-cov
report` for the C files of libbz2 (`crctable.c` and `randtable.c` hold tables only and have no
lines to report): per file the regions, functions, lines and branches, and a total.

    sh projects/bzip2/fuzz/coverage.sh decompress
    sh projects/bzip2/fuzz/coverage.sh decompress projects/bzip2/fuzz/corpus/decompress

On the seeds alone it takes about 10 seconds (most of it the compiler and `lake build`). The
exit status is that of the replay: a seed on which the harness reports a disagreement stops
the script with the harness's output, since an aborted process writes no profile. For
`decompress`, `COVERAGE_WITHOUT_BZIP2_TESTS=1` leaves `corpus/bzip2-tests/` out, to measure
what it adds.

What the bzip2-tests import adds to `decompress` (`llvm-cov` lines and branches, covered of
total; the other columns of the report are in `coverage.sh`'s output):

| File | Lines, `corpus/seed` | Lines, with `corpus/bzip2-tests` | Branches, `corpus/seed` | Branches, with `corpus/bzip2-tests` |
|---|---|---|---|---|
| `blocksort.c` | 0 / 585 (0.00%) | 0 / 585 (0.00%) | 0 / 358 (0.00%) | 0 / 358 (0.00%) |
| `huffman.c` | 19 / 77 (24.68%) | 19 / 77 (24.68%) | 18 / 68 (26.47%) | 18 / 68 (26.47%) |
| `compress.c` | 0 / 410 (0.00%) | 0 / 410 (0.00%) | 0 / 202 (0.00%) | 0 / 202 (0.00%) |
| `decompress.c` | 402 / 446 (90.13%) | 402 / 446 (90.13%) | 384 / 594 (64.65%) | 388 / 594 (65.32%) |
| `bzlib.c` | 219 / 989 (22.14%) | 227 / 989 (22.95%) | 92 / 898 (10.24%) | 99 / 898 (11.02%) |
| total | 640 / 2507 (25.53%) | 648 / 2507 (25.85%) | 494 / 2120 (23.30%) | 505 / 2120 (23.82%) |

The decompressor was already well covered; the import adds 8 lines and 11 branches:

- the output buffer filling up: `unRLE_obuf_to_output_FAST` stops for want of room
  (`bzlib.c:613`), `BZ2_bzDecompress` returns `BZ_OK` with the block unfinished (`bzlib.c:838`)
  and `BZ2_bzBuffToBuffDecompress` returns `BZ_OUTBUFF_FULL` (`bzlib.c:1340-1345`):
  `lbzip2/idx899999.bz2`, `lbzip2/ch255.bz2` and `pyflate/45MB-00.bz2`, `45MB-fb.bz2`, which
  decompress to 46 619 999, 46 620 000 and 45 899 235 bytes, more than the harness's 16 MiB
  buffer. The harness skips `BZ_OUTBUFF_FULL` (the oracle has no output limit), so they check
  nothing beyond "no crash";
- a block ending inside a run (`bzlib.c:645-650`): `commons-compress/multiple.bz2`,
  `lbzip2/codelen20.bz2`, `lbzip2/fib.bz2`;
- a wrong block CRC (`bzlib.c:830-831`, `lbzip2/crc2.bz2.bad`) and a wrong combined CRC
  (`bzlib.c:847-848`, `lbzip2/crc1.bz2.bad`);
- a run length of 2 Mi or more (`decompress.c:396`, `lbzip2/cve.bz2.bad`, `cve2.bz2.bad`) and
  a block that overruns `nblockMAX` (`decompress.c:427`, `lbzip2/overrun2.bz2.bad`);
- a wrong first or third magic byte (`decompress.c:198`, `204`): the README and license text
  files (`BZ2 test files from ...` has `B` and `Z`, then not `h`; the others do not start
  with `B`).

Measured one file at a time on top of `corpus/seed/` (lines and branches that the seeds
leave uncovered), the other 30 `.bz2` and `.bz2.bad` files add nothing: `commons-compress/`
`COMPRESS-131.bz2`, `bla.tar.bz2`, `bla.txt.bz2`, `bla.xml.bz2`; `dotnetzip/sample1.bz2`,
`sample2.bz2`; `go/compress/` `e.txt.bz2`, `fail-issue5747.bz2.bad`, `pass-random1.bz2`,
`pass-random2.bz2`, `pass-sawtooth.bz2`, `random.data.bz2`; `go/crypto/` `SigVer.rsp.bz2`,
`pss-vect.txt.bz2`; `lbzip2/` `32767.bz2`, `concat.bz2`, `empty.bz2`, `gap.bz2`,
`incomp-1.bz2`, `incomp-2.bz2`, `overrun.bz2.bad`, `rand.bz2`, `repet.bz2`, `trash.bz2`,
`void.bz2.bad`; `pyflate/` `510B.bz2`, `765B.bz2`, `aaa.bz2`, `empty.bz2`,
`hello-world.bz2`. They stay: they are small and are libbz2's own regression inputs.
