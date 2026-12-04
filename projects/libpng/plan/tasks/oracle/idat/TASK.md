# Oracle: reading IDAT data

Write, in `projects/libpng/oracle/Png/Oracle/Idat.lean` (module `Png.Oracle.Idat`), the two functions that run
the image data of the progressive reader, with their control flow and messages as they are:

- `processIDATData` (`png_process_IDAT_data`, `pngpread.c:496-606`): the input window, the loop while there is input
  and the stream has not ended, the refill of the output window to `ROWBYTES + 1` bytes, one `zlibInflate`,
  and the three exits: a zlib error (the truncation warning once all rows are done, else a benign error
  `IDAT: ADLER32 checksum mismatch` for `Z_DATA_ERROR` and `Decompression error in IDAT` otherwise, then a
  return that skips the row produced by the failing call), data after the last row (`Extra compressed data in IDAT`),
  a complete row (`pushProcessRow`), and bytes left after the end of the stream (`Extra compression data in IDAT`);
- `pushReadIDAT` (`png_push_read_IDAT`, `pngpread.c:403-494`): the chunk header of the next chunk read without
  `readChunkHeader` (`pngpread.c:412-418`: no name check, `png_get_uint_31`; a name other than `IDAT` goes back to
  chunk mode, and is the error `Not enough compressed data` if the zlib stream has not ended, `pngpread.c:420-428`),
  then the data from the saved bytes and from the current buffer in two passes
  (`idat_size` against what is there), with `calculateCrc` over what is given to `processIDATData`, and
  `crcFinish` at the end of the chunk (`pngpread.c:486-493`).

`checks/oracle/idat.lean` has measured traces for bad checksums and trailing data; the chunk loop is exercised
through `libpng/oracle/push`. Its starting state is the one after an IHDR chunk and `startReadImage`, which it reaches
with `handleIHDR` (`libpng/oracle/ihdr`, a dependency for that reason; the check imports the module itself).

## Done when

- `Png.Oracle.Idat` has the definitions of `checks/oracle/idat.lean`; every `#guard` of it holds.
- The messages of `pngpread.c:403-606` appear in the module with the C's conditions.
- `projects/libpng/tools/check-task.sh oracle/idat` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Idat.lean`
- `projects/libpng/oracle/Png/Oracle/Idat/*`
- `projects/libpng/tests/Png/Test/OracleIdat*.lean`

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

`projects/libpng/tools/check-task.sh oracle/idat` must pass too: `checks/oracle/idat.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
