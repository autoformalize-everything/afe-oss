# Tests: golden vectors recorded from libpng, run by `lake test`

Replace the stub `projects/libpng/tests/Png/Tests.lean` (the `lake test` driver, `libpng_tests`) with a runner of
golden vectors, so that libpng's recorded behaviour is checked on every `verify.sh` run, without C and without zlib:

- `tests/vectors/`: `NAME.png` with `NAME.out` (the canonical outcome bytes of libpng's reference application, hex
  on one line) for whole-input decodes, and `NAME.vm` (a harness input of `fuzz/push-vm`: length byte, program,
  datastream) with `NAME.trace` (libpng's trace, hex) for the stateful runs. Every datastream uses stored zlib blocks
  only (`Png.Oracle.Zlib.stored` and `Png.Decoder.Zlib.stored` run it), so a vector that comes from a compressed PNG is
  its re-encoding (`tests/tools/stored.py`: decompress the IDAT data with Python's `zlib`, write it as stored
  blocks with the right Adler-32, rewrite the chunk and its CRC), and its `.out` is libpng's outcome *on the
  re-encoded file*, not on the original. Contents: the 19 quirk witnesses (the libpng column of
  `checks/spec/decode.lean`), a hundred or so of `fuzz/corpus/seed/*.png` small enough to commit (each under 2 kB
  after re-encoding; `README.md` lists the choice rule), the chunking-dependent cases of `checks/oracle/idat.lean`
  and `checks/oracle/vm.lean` as `.vm` vectors, and the interlaced 3x3 image with and without interlace handling.
- `tests/Png/Tests.lean` and `tests/Png/Tests/*` (modules `Png.Tests.*`): the runner. For each `NAME.png` it
  runs `Png.Oracle.App.decodeAll Png.Oracle.Zlib.stored` and `Png.Decoder.Decode.decode Png.Spec.Quirks.libpng
  Png.Decoder.Zlib.stored` and compares `encode` of each with `NAME.out`; for each `NAME.vm` it splits the input as
  `libpng/fuzz/push-vm` does and compares `encodeTrace (filterWarnings (run stored prog data))` with `NAME.trace`. It
  prints one line per failing vector and a summary, and exits non-zero on any failure. The vectors are read at run
  time from `tests/vectors/` (the path is relative to the project, as `lake test` runs there). The runner imports
  `Png.Oracle` and `Png.Decoder` only, so it does not load Mathlib.
- `tests/tools/`: `stored.py` (above), `record.sh NAME...` (rewrites `NAME.out` and `NAME.trace` from libpng: runs
  `fuzz/build/read_diff` and `fuzz/build/push_vm_diff` on the input with `AFE_FUZZ_DUMP` set; needs the fuzz
  build) and `import_seeds.py` (the choice of seeds, deterministic).
- `tests/vectors/README.md`: the formats, how to add a vector (this is what the campaigns' `fix` texts refer to:
  copy the failing input, re-encode it with `stored.py` if it is compressed, record with `record.sh`) and
  a statement of what the vectors do not cover (compressed blocks: `docs/PLAN.md`, "zlib").

Every vector must pass with the oracle and with the decoder as they are; if one does not, that is a finding about
a part (say which in `debug`) and not a reason to change the recorded outcome. `lake test` must finish in under a
minute.

## Done when

- `lake test` runs every vector in `tests/vectors/` through the oracle and the decoder and prints a summary line; `projects/libpng/tools/verify.sh` runs it in its `test` stage and passes.
- `tests/vectors/` has the 19 witnesses, the chunking-dependent cases and at least 80 re-encoded seed files; `tests/vectors/README.md` says how to add one.
- `tests/tools/record.sh` reproduces every `.out` and `.trace` file byte for byte when run on a fuzz build (the summary says it was run, and quotes the result).

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/tests/Png/Tests.lean`
- `projects/libpng/tests/Png/Tests/*`
- `projects/libpng/tests/vectors/*`
- `projects/libpng/tests/tools/*`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. Unit tests are `#guard`s in `tests/Png/Test/<Part>.lean`; the golden vectors run in `lake test` (`tests/Png/Tests.lean`). Cite the standard as `png-3.md §<number>` and C code as `file.c:LINE`, after reading them.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.
