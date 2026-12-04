# Oracle: chunk headers and CRCs

Write, in `projects/libpng/oracle/Png/Oracle/Chunk.lean` (module `Png.Oracle.Chunk`), the chunk layer of
libpng's reader, each function after its C counterpart and citing it:

- `getUint32`, `getUint31` (`png_get_uint_32`, `pngrutil.c:62-72`; `png_get_uint_31`, `pngrutil.c:40-49`: error
  `PNG unsigned integer out of range` above 2^31 - 1), `sigCmp` (`png_sig_cmp`, `png.c:79-97`, `memcmp`'s
  result as an `Int`: only zero and non-zero matter to the callers, and the clamping of `start` and
  `num_to_check` does), `checkChunkName` (`check_chunk_name`, `pngrutil.c:152-177`, on the four bytes as a
  `UInt32`, bit for bit);
- `crc32 : UInt32 -> ByteArray -> UInt32`, zlib's `crc32(crc, buf, len)` (initial value 0, final complement
  inside): the one piece of zlib other than `inflate` that libpng calls. It is the oracle's own table-driven
  implementation (the standard's CRC, `png-3.md §5.5`), not the decoder's: the oracle imports no other layer;
  `libpng/proofs/crc` proves the three equal;
- `resetCrc` (`png_reset_crc`, `png.c:139-144`), `calculateCrc` (`png_calculate_crc`, `png.c:151-200`: no CRC
  is computed when the flags say it will not be used: `PNG_FLAG_CRC_ANCILLARY_*`, `PNG_FLAG_CRC_CRITICAL_IGNORE`);
- `readChunkHeader` (`png_read_chunk_header`, `pngrutil.c:182-222`): eight bytes through `readData`, the length
  by `getUint31`, `chunk_name` set at once (so that the error names the new chunk), the CRC reset and run over the
  type, then the two tests the C has in this order (the first, `bad header (invalid length)`, is dead code
  behind `png_get_uint_31`; keep it: the mirror follows the C, and `checks/oracle/chunk.lean` shows the order);
- `crcRead` (`png_crc_read`, `pngrutil.c:225-233`), `crcError` (`png_crc_error`, `pngrutil.c:238-299`),
  `crcFinishCritical` and `crcFinish` (`png_crc_finish_critical`, `png_crc_finish`, `pngrutil.c:311-363`): skip
  the rest of the data in `PNG_INFLATE_BUF_SIZE` pieces, read and compare the CRC, and warn
  (`CRC error`, a chunk warning) or error according to the flags and the chunk's class
  (`PNG_CHUNK_ANCILLARY` is bit 5 of the first byte of the name).

The IDAT path of the progressive reader reads its next chunk header without `readChunkHeader`
(`pngpread.c:412-418`): that is `libpng/oracle/idat`'s, which uses these functions.

## Done when

- `Png.Oracle.Chunk` has the definitions of `checks/oracle/chunk.lean`; every `#guard` of it holds.
- Each function names the C function it mirrors and its lines in its doc comment.
- `projects/libpng/tools/check-task.sh oracle/chunk` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Chunk.lean`
- `projects/libpng/oracle/Png/Oracle/Chunk/*`
- `projects/libpng/tests/Png/Test/OracleChunk*.lean`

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

`projects/libpng/tools/check-task.sh oracle/chunk` must pass too: `checks/oracle/chunk.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
