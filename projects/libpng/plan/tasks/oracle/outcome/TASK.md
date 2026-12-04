# Oracle: the decoded image and its canonical encoding

Write, in `projects/libpng/oracle/Png/Oracle/Outcome.lean` (module `Png.Oracle.Outcome`), `Image` and
`encode : Option Image -> List UInt8` with the same fields, the same derived instances and the same
canonical byte encoding as `Png.Spec.Outcome` (`libpng/spec/outcome`; the encoding is also the C reference
application's output, `docs/PLAN.md`, "How the decoder and the oracle meet"). It is a copy, because the oracle
imports no spec module: `checks/oracle/outcome.lean` repeats the spec's examples byte for byte, and the fuzzers
compare the encodings, not the images. The oracle never builds an `Image` from libpng's `png_struct`: the
reference application does, from the events of a run (`libpng/oracle/app`).

## Done when

- `Png.Oracle.Outcome.Image` and `encode` exist as in `checks/oracle/outcome.lean`; its `#guard`s hold.
- `projects/libpng/tools/check-task.sh oracle/outcome` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Outcome.lean`
- `projects/libpng/oracle/Png/Oracle/Outcome/*`
- `projects/libpng/tests/Png/Test/OracleOutcome*.lean`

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

`projects/libpng/tools/check-task.sh oracle/outcome` must pass too: `checks/oracle/outcome.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
