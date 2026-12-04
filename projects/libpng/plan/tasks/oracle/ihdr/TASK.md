# Oracle: the IHDR chunk

Write, in `projects/libpng/oracle/Png/Oracle/Ihdr.lean` (module `Png.Oracle.Ihdr`):

- `checkIHDR` (`png_check_IHDR`, `png.c:1960-2122`): all the tests in the C's order, each failure a `warning`
  with its text, then `Invalid IHDR data` as an `error` if any failed: width and height zero or above 2^31 - 1
  or above the user limits, the row-size limit of this architecture (64-bit: `size_t` arithmetic, as in the C),
  bit depth, colour type, colour type with bit depth, interlace method, compression method, and the filter method
  with the MNG branch of the default configuration (`PNG_MNG_FEATURES_SUPPORTED` is on, `png_permit_mng_features`
  never called, and `PNG_HAVE_PNG_SIGNATURE` never set by the progressive reader);
- `setIHDR` (`png_set_IHDR`, `pngset.c:434-472`): `checkIHDR`, then the info struct's header fields and the
  channels, pixel depth and row bytes `png_set_IHDR` computes (these are what the info callback reports);
- `handleIHDR` (`png_handle_IHDR`, `pngrutil.c:907-980`): sets `PNG_HAVE_IHDR`, reads the 13 bytes with
  `crcRead`, `crcFinish 0`, reads the width and the height with `getUint31` (`pngrutil.c:924-925`: a value above
  2^31 - 1 is the error `PNG unsigned integer out of range` there, before any test of `png_check_IHDR`),
  stores the header fields in the `png_struct` (`width`, `height`, `bit_depth`,
  `interlaced`, `color_type`, `compression_type`, `filter_type`, `channels`, `pixel_depth`, `rowbytes`) and calls
  `setIHDR`; it returns `HandleResult.ok`. The length (13) is checked by its caller, `png_push_read_chunk`
  (`pngpread.c:240-243`, `libpng/oracle/push`).

`png_check_IHDR`'s message texts are compared by the fuzzers, so copy them from `png.c`.

## Done when

- `Png.Oracle.Ihdr` has the definitions of `checks/oracle/ihdr.lean`; every `#guard` of it holds.
- Every message of `png_check_IHDR` appears in the module, in the C's order.
- `projects/libpng/tools/check-task.sh oracle/ihdr` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/Ihdr.lean`
- `projects/libpng/oracle/Png/Oracle/Ihdr/*`
- `projects/libpng/tests/Png/Test/OracleIhdr*.lean`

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

`projects/libpng/tools/check-task.sh oracle/ihdr` must pass too: `checks/oracle/ihdr.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
