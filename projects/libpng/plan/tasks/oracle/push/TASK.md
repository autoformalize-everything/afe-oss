# Oracle: png_process_data

Write, in `projects/libpng/oracle/Png/Oracle/Push.lean` (module `Png.Oracle.Push`), the top of the progressive
reader, the part that makes it incremental:

- `processData` (`png_process_data`, `pngpread.c:49-62`): restore the buffer, then `processSomeData` while
  `buffer_size` is non-zero;
- `processSomeData` (`png_process_some_data`, `pngpread.c:107-139`): the switch on `process_mode`, including
  the `default:` that throws the rest of the buffer away;
- `pushReadSig` (`png_push_read_sig`, `pngpread.c:147-178`): the partly read signature with the `size_t`
  arithmetic of `num_to_check - 4` (`pngpread.c:164-166`), and the two messages;
- `pushReadChunk` (`png_push_read_chunk`, `pngpread.c:180-288`): the eight bytes needed for a header, `PNG_HAVE_CHUNK_HEADER`
  across calls, the IDAT branch (`PNG_HAVE_CHUNK_AFTER_IDAT`, `Missing IHDR before IDAT`, `Missing PLTE before IDAT`,
  an empty IDAT in the middle of a run, `Too many IDATs found`), the `Invalid IHDR length` test, IEND (handled,
  then `PNG_READ_DONE_MODE` and the end callback), the general case through `handleChunk` after
  `saveBufferIfFull`, and the first IDAT's switch to IDAT mode with the info callback, `idat_size` and the output
  window (`pngpread.c:269-279`). The branch `PNG_HANDLE_AS_UNKNOWN_SUPPORTED` (`pngpread.c:258-267`) is taken
  only when `png_set_keep_unknown_chunks` was called, which the reference application never does: mirror the
  condition as `false`, with a comment saying why.

Not mirrored: `png_process_data_pause` and `png_process_data_skip` (`pngpread.c:64-102`), the text-chunk modes
(`PNG_READ_tEXt_MODE` and the others are never entered in 1.6.59).

## Done when

- `Png.Oracle.Push` has the definitions of `checks/oracle/push.lean`; every `#guard` of it holds.
- The input arrives in pieces of any size and the events are the same, except where `checks/oracle/idat.lean` says libpng's differ.
- `projects/libpng/tools/check-task.sh oracle/push` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Push.lean`
- `projects/libpng/oracle/Png/Oracle/Push/*`
- `projects/libpng/tests/Png/Test/OraclePush*.lean`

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

`projects/libpng/tools/check-task.sh oracle/push` must pass too: `checks/oracle/push.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
