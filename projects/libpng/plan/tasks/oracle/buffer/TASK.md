# Oracle: the progressive reader's input buffering

Write, in `projects/libpng/oracle/Png/Oracle/Buffer.lean` (module `Png.Oracle.Buffer`), the input side of the
progressive reader, function by function:

- `restoreBuffer` (`png_push_restore_buffer`, `pngpread.c:393-401`): make the application's data the current
  buffer, `buffer_size` = it plus what was saved;
- `fillBuffer n` (`png_push_fill_buffer`, `pngpread.c:290-331`): take `n` bytes, first from the saved bytes and
  then from the current buffer, decreasing the sizes; it does not check that `n` bytes are there (the
  callers check `buffer_size` first), and gives what there is;
- `saveBuffer` (`png_push_save_buffer`, `pngpread.c:333-391`): move what is left of the current buffer to the
  save buffer, with the same `save_buffer_max` growth (the oracle keeps the arithmetic, including the error
  `Potential overflow of save_buffer`, but allocation does not fail);
- `readData n` (`png_read_data`, `pngrio.c:30-40`): the read function of a progressive read struct is
  `png_push_fill_buffer`, so it is `fillBuffer n`;
- `saveBufferIfLt n` and `saveBufferIfFull` (the macros `PNG_PUSH_SAVE_BUFFER_IF_LT` and
  `PNG_PUSH_SAVE_BUFFER_IF_FULL`, `pngpread.c:27-32`): `true` when they saved and the caller must return.

Keep the byte contents in `ByteArray`s and the positions as C keeps them (`save_buffer_ptr` as an offset), so
that the code reads like the C. These are the only functions that touch the buffer fields.

## Done when

- `Png.Oracle.Buffer` has the definitions of `checks/oracle/buffer.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines.
- `projects/libpng/tools/check-task.sh oracle/buffer` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Buffer.lean`
- `projects/libpng/oracle/Png/Oracle/Buffer/*`
- `projects/libpng/tests/Png/Test/OracleBuffer*.lean`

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

`projects/libpng/tools/check-task.sh oracle/buffer` must pass too: `checks/oracle/buffer.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
