# Oracle: the reference application and the whole decode

Write, in `projects/libpng/oracle/Png/Oracle/App.lean` (module `Png.Oracle.App`), the application half of the
oracle, as `docs/PLAN.md` ("The reference application") defines it and `fuzz/ffi/libpng_app.c` implements it in C:

- `assemble (events : List Event) : Option Image`: from the events of a run (`Png.Oracle.Vm.run` with the
  application's program), the image the application delivers: the first `info` event gives the header; every
  `row` event with data is placed by `row` number and `pass` (the pass's pixels at their Adam7 positions when the
  image is interlaced, the row itself otherwise), one sample per `bit_depth` bits, sixteen-bit samples
  big-endian; `finish` gives the palette and the tRNS bytes; and the result is `none` (an error) unless there was
  an `info` event, no `error` event, a `finish` event, and exactly as many rows delivered as the image has
  (the sum over the passes for an interlaced image): "every row arrived" is part of the application, not of
  libpng, and `docs/PLAN.md` explains why;
- `decode (I : Zlib.Impl) (prog : List Vm.Op) (input : ByteArray) : Option Image` is `assemble (Vm.run I prog
  input)` and `decodeAll I input` is `decode I [Vm.Op.feedAll] input`: libpng's progressive reader fed the whole
  input in one `png_process_data` call (the reference column of the quirk witnesses, and the oracle side of the
  comparison of `libpng/fuzz/read-diff`).

`checks/oracle/app.lean` decodes the 21 quirk witnesses of `checks/spec/quirks.lean` and compares their
encodings with what the C application printed for libpng: that is this task's acceptance test of the whole oracle.
If a witness does not come out, the difference is a finding about a part (say which in `debug`), not a reason to
change the expected bytes.

## Done when

- `Png.Oracle.App` has the definitions of `checks/oracle/app.lean`.
- Every `#guard` of it holds: the minimal datastream, the chunking-dependent bad Adler-32, and the 21 quirk witnesses.
- `projects/libpng/tools/check-task.sh oracle/app` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/App.lean`
- `projects/libpng/oracle/Png/Oracle/App/*`
- `projects/libpng/tests/Png/Test/OracleApp*.lean`

## Ground rules

Read "The Lean formalization" in `projects/libpng/README.md` and all of
`projects/libpng/STYLE.md` first; reviewers hold the change to exactly those rules and this
task. The oracle is libpng's C mirrored in Lean: the same structure, state and order of checks, so that the two can be read side by side. It mirrors the progressive reader (`png_process_data`, `pngpread.c`) of the vendored libpng 1.6.59 in its default `pnglibconf.h` configuration (`projects/libpng/upstream`, documented in `projects/libpng/docs/surface-area/*.md`); say in the module doc which C functions it mirrors, cite their lines as `file.c:LINE` (read them first), and name Lean functions after the C ones without the `png_` prefix (`png_read_chunk_header` is `readChunkHeader`). It imports Lean core, `Std` and other `Png.Oracle` modules only: never `Png.Spec`, `Png.Decoder` or `Png.Proofs`. Write it to run (`ByteArray`, `Array`, `UInt32`, tail recursion); where the C code's result depends on zlib, take zlib as the `Png.Oracle.Zlib.Impl` parameter, never as a Lean reimplementation of DEFLATE.

Change only the files listed under "Files" above: add your own modules, import what you need
directly, and leave everything else alone, in particular `projects/libpng/upstream`,
`projects/libpng/standard`, `projects/libpng/tools/`, `projects/libpng/checks/` and the root
modules. Unit tests are `#guard`s in the test module named there.

`projects/libpng/tools/verify.sh` must pass; it runs named stages (`packages sources build style axioms lint test`),
and after a failure you can rerun one: `projects/libpng/tools/verify.sh style`. Quote its `verify: ...` lines in your
result's summary.

`projects/libpng/tools/check-task.sh oracle/app` must pass too: `checks/oracle/app.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.

## Note

This task was held from 2026-12-04 to 2026-12-17: `tools/verify.sh` failed on master, in no file of
this task, because `tests/Png/Test/DecoderZlib.lean` and `SpecZlib.lean` declared the same names at the
root (`lean_audit.py` imports every module together). Each is now in its own namespace (afe-oss#191). Run the
task as written; an earlier attempt's PR may hold work to reuse.
