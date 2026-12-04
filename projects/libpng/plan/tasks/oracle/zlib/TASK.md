# Oracle: zlib's inflate, abstractly

Write, in `projects/libpng/oracle/Png/Oracle/Zlib.lean` (module `Png.Oracle.Zlib`), what the oracle needs of zlib
and nothing more (`docs/PLAN.md`, "zlib"): the C code calls `inflate(&png_ptr->zstream, Z_SYNC_FLUSH)` with an
input window (`next_in`, `avail_in`) and an output window (`next_out`, `avail_out`), `png_inflate_claim`
creates or resets the stream (`pngrutil.c:425-521`), and the IDAT loop reads what happened
(`pngpread.c:515-598`). So:

- `inductive Code` with `ok streamEnd needDict errno streamError dataError memError bufError versionError`
  (zlib's `Z_OK` 0, `Z_STREAM_END` 1, `Z_NEED_DICT` 2, `Z_ERRNO` -1, `Z_STREAM_ERROR` -2, `Z_DATA_ERROR` -3,
  `Z_MEM_ERROR` -4, `Z_BUF_ERROR` -5, `Z_VERSION_ERROR` -6), `Code.toInt`, `deriving DecidableEq, Repr`;
- `structure Step` (one call's result): `code : Code`, `used : Nat` (bytes of input consumed: `avail_in`
  decreases by this), `out : ByteArray` (the bytes written to the output window: `out.size <= room`),
  `msg : Option String` (`z_stream.msg`);
- `structure Impl` with `State : Type`, `init : State` (`inflateInit2(strm, 0)`), `reset : State -> State`
  (`inflateReset2(strm, 0)`) and `inflate : State -> ByteArray -> Nat -> Step x State` (one call with
  `Z_SYNC_FLUSH`: input, output room). The oracle is parameterised by an `Impl`
  (`Png.Oracle.State.PngStruct (I : Impl)`); executables supply an `Impl` built on the C library
  (`libpng/fuzz/ffi`), so no DEFLATE is written anywhere in the oracle;
- `stored : Impl`, a reference for zlib streams whose blocks are all stored (`BTYPE = 00`), which behaves as
  zlib does call by call: it consumes input eagerly (everything that needs no room for output: the header, the
  block headers, the trailer, and as many stored bytes as there is room for), reports `streamEnd` when the
  Adler-32 trailer has been read and matches, `dataError` with zlib's message for a bad header
  (`incorrect header check`, `unknown compression method`, `invalid window size`), bad `LEN`/`NLEN`
  (`invalid stored block lengths`) and a bad trailer (`incorrect data check`), `needDict` for `FDICT`,
  `bufError` when it could make no progress (empty input), and for a compressed block (`BTYPE` 01, 10) the
  code `errno` with the message `compressed block: not supported by the reference` (that is this
  reference's limit, not zlib's). Bytes after the end of the stream are not consumed. The unit tests of this
  task and the `lake test` vectors (`libpng/tests/golden`) use stored-block streams, so they run without zlib.

`checks/oracle/zlib.lean` fixes the behaviour on ten inputs, each measured on a real zlib; do not "fix" them
to what looks more regular.

## Done when

- `Png.Oracle.Zlib` has the definitions of `checks/oracle/zlib.lean`; every `#guard` of it holds.
- `stored` consumes input and produces output exactly as the measured zlib calls in the check do, including the two-call case.
- `projects/libpng/tools/check-task.sh oracle/zlib` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Zlib.lean`
- `projects/libpng/oracle/Png/Oracle/Zlib/*`
- `projects/libpng/tests/Png/Test/OracleZlib*.lean`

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

`projects/libpng/tools/check-task.sh oracle/zlib` must pass too: `checks/oracle/zlib.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
