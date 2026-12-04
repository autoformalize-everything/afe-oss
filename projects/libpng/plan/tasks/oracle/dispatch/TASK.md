# Oracle: png_handle_chunk and the chunks without effect

Write, in `projects/libpng/oracle/Png/Oracle/Dispatch.lean` (module `Png.Oracle.Dispatch`), the dispatcher
that `png_push_read_chunk` calls for every chunk but IDAT:

- `structure ChunkInfo` (`supported`, `maxLength`, `minLength`, `posBefore`, `posAfter`, `multiple`) and
  `chunkInfo : UInt32 -> Option ChunkInfo`: the table `read_chunks` (`pngrutil.c:2995-3092`) for every chunk in
  `PNG_KNOWN_CHUNKS` (`pngpriv.h:965-990`), with the values of the `CD...` macros and `supported` false where the
  default build defines the handler as `NULL` (`pngrutil.c:2980-2982` and the `#define png_handle_... NULL` of
  the unsupported ones: read them against `pnglibconf.h`), and `png_chunk_index_from_name`
  (`pngrutil.c:3095-3113`) as `none` for a name not in the table; `png_chunk_max` (`pngpriv.h:1126-1135`) for the
  `Limit` entries;
- `handleChunk` (`png_handle_chunk`, `pngrutil.c:3115-3226`): not-known or unsupported -> `handleUnknown`;
  `missing IHDR`; position (`out of place`); duplicates (`chunks_seen`); `too short`; `too long` and
  `length exceeds libpng limit`; then the handler: `handleIHDR`, `handlePLTE`, `handletRNS`, `handlebKGD`,
  `handleIEND`, and `handleSkipped` for every other supported chunk; then the error handling of
  `pngrutil.c:3207-3217` (critical: `chunkError`; ancillary: `crcFinish length` then a benign error) and
  marking the chunk seen when the handler returned `saved` or `ok`;
- `handleIEND` (`png_handle_IEND`, `pngrutil.c:1091-1105`);
- `handleUnknown` (`png_handle_unknown`, `pngrutil.c:2769-2969`) for the default configuration the reference
  application runs in (no user chunk callback, `png_set_keep_unknown_chunks` never called, so the chunk is
  skipped with `crcFinish`, and an unknown critical chunk is `unhandled critical chunk`); the paths for a
  callback or a keep setting are not mirrored (say so in the module doc);
- `handleSkipped`: what the handler of every other known ancillary chunk does to the state the oracle keeps:
  it reads and checks nothing of the chunk's content, runs `crcFinish length`, and returns `error` when that
  reported a CRC error and `ok` otherwise (libpng's handlers do that and more: content checks that warn or
  refuse the chunk; they have no effect on the decoded image, `docs/PLAN.md` "Scope of v1", and the warnings
  they raise are not compared by the fuzzers: `libpng/fuzz/push-vm`).

## Done when

- `Png.Oracle.Dispatch` has the definitions of `checks/oracle/dispatch.lean`; every `#guard` of it holds.
- The module doc says which chunks' handlers are `handleSkipped` and what libpng's handlers do beyond it.
- `projects/libpng/tools/check-task.sh oracle/dispatch` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Dispatch.lean`
- `projects/libpng/oracle/Png/Oracle/Dispatch/*`
- `projects/libpng/tests/Png/Test/OracleDispatch*.lean`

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

`projects/libpng/tools/check-task.sh oracle/dispatch` must pass too: `checks/oracle/dispatch.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
