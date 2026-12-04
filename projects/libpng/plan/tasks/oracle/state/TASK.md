# Oracle: png_struct, the events of a run and the error mechanism

Write, in `projects/libpng/oracle/Png/Oracle/State.lean` (module `Png.Oracle.State`), the state every other oracle
module works on, as a Lean structure whose fields are `png_struct`'s (`pngstruct.h`), named as in C in
lowerCamelCase and typed as in C (`png_byte` is `UInt8`, `png_uint_32` is `UInt32`, `size_t` is `UInt64`: the
oracle mirrors a 64-bit build and the arithmetic wraps as C's does, in particular `num_to_check - 4` in
`pngpread.c:165`), and only the fields the progressive reader of the default configuration reads or writes:
`mode`, `flags`, `process_mode`, the buffer fields (`buffer_size`, `save_buffer_size`, `current_buffer_size`
with their contents), `chunk_name`, `push_length`, `idat_size`, `crc`, `sig_bytes`, the header fields (`width`,
`height`, `bit_depth`, `color_type`, `interlaced`, `channels`, `pixel_depth`, `rowbytes`), the row fields
(`iwidth`, `num_rows`, `row_number`, `pass`, `transformations`, `row_buf`, `prev_row`, `maximum_pixel_depth`,
`transformed_pixel_depth`), the zlib stream (`zstream` is a field of type `I.State`, with `zowner`,
`zstream_start`, and the window `avail_in`, `avail_out`), the palette and transparency of the info struct
(`palette`, `num_palette`, `trans_alpha`, `trans_color`, `num_trans`, the `valid` bits, and the header fields
`png_set_IHDR` writes and `png_get_IHDR` reads), the limits
(`user_width_max`, `user_height_max`, `user_chunk_cache_max`, `user_chunk_malloc_max`) and the chunk-seen
bits (`chunks_seen`). Cite the C struct in the module doc and say which fields are left out and why.

- `structure Failure` (`msg : String`), `inductive Event`: `warning msg`, `error msg`,
  `info width height bitDepth colorType interlaced` (the info callback with what `png_get_IHDR` gives),
  `row rowNumber pass (data : Option (Array UInt8))` (the row callback; `none` is the NULL row of
  `pngpread.c:678`), `finish palette trns` (the end callback with `png_get_PLTE` and `png_get_tRNS`; `trns` is
  `none` when `png_get_tRNS` returns 0, else the `trans_alpha` bytes for colour type 3 and the big-endian
  `trans_color` words for the others, as `fuzz/ffi/libpng_app.c` prints them); `deriving BEq, Repr`;
- `structure Config`: what the application chose before the first call (`libpng/oracle/vm` sets it from its
  program): `interlaceHandling : Bool` (it calls `png_set_interlace_handling`, `pngtrans.c:126-138`, in the
  info callback), `crcCritical`, `crcAncillary` (`png_set_crc_action`: the `PNG_FLAG_CRC_*` bits), `benignErrors : Option Bool`
  (`png_set_benign_errors`, `pngset.c:1925-1943`: `some true` sets `PNG_FLAG_BENIGN_ERRORS_WARN`,
  `PNG_FLAG_APP_WARNINGS_WARN` and `PNG_FLAG_APP_ERRORS_WARN`, `some false` clears the three, `none` is no call: a new
  read struct has the first and, as this is a stable build, the second, `pngread.c:61-69`), `maxWidth`, `maxHeight` (`png_set_user_limits`),
  `chunkCacheMax`, `chunkMallocMax`; the defaults are the library's (`pnglibconf.h`: 1,000,000, 1,000,000,
  1000, 8,000,000; benign errors are warnings in a read struct, `pngread.c:61-62`);
- `PngStruct (I : Zlib.Impl)`, `PngStruct.init (I) (cfg : Config) : PngStruct I` (`png_create_read_struct_2`,
  `pngread.c:40-80`, then `png_set_progressive_read_fn`, `pngpread.c:922-935`), `abbrev M (I) :=
  ExceptT Failure (StateM (PngStruct I))` (the state survives an error, as the C struct does after a
  `longjmp`) and `run (m : M I a) (s : PngStruct I) : Except Failure a × PngStruct I`;
- `error`, `warning`, `chunkError`, `chunkWarning`, `benignError`, `chunkBenignError`, `appError`, `appWarning` for
  `png_error`, `png_warning`, `png_chunk_error`, `png_chunk_warning`, `png_benign_error`, `png_chunk_benign_error`,
  `png_app_error`, `png_app_warning` (`pngerror.c:36-52`, `176-185`, `307-335`, `337-361`, `422-472`): each appends its
  event, and the errors then throw. An application error or warning is the plain event when its flag is set and an
  error otherwise;
  `chunkNameString` is `png_format_buffer`'s name part (`pngerror.c:379-420`), and a message is cut at 195
  characters there;
- `structure RowInfo` (`png_row_info`: `width : UInt32`, `rowbytes : UInt64`, `colorType bitDepth channels pixelDepth
  : UInt8`; the routines that take a row take this) and `inductive HandleResult` (`png_handle_result_code`:
  `error discarded saved ok`, `toNat` 0 to 3, `pngpriv.h:1788-1791`; `deriving DecidableEq, Repr`), which every
  chunk handler returns;
- namespaces `Name` (`IHDR PLTE IDAT IEND tRNS`: `png_IHDR`... as `UInt32`), `Mode` (`PNG_HAVE_IHDR`,
  `PNG_HAVE_PLTE`, `PNG_HAVE_IDAT`, `PNG_AFTER_IDAT`, `PNG_HAVE_IEND`, `PNG_HAVE_CHUNK_HEADER`,
  `PNG_HAVE_PNG_SIGNATURE`, `PNG_HAVE_CHUNK_AFTER_IDAT`, `PNG_IS_READ_STRUCT`: `pngpriv.h:640-655`, `png.h:642-644`),
  `Flag` (`pngpriv.h:696-733`: the ones in `checks/oracle/state.lean`), `Transformation` (`interlace`, `packswap`:
  `pngpriv.h:657-684`, the only transformation flags the oracle knows) and `ProcessMode` (`sig chunk idat done`:
  `pngpread.c:17-25`).

Nothing here parses: the reader's logic is in the other oracle modules. The initial values must be the C
ones (`png_create_png_struct`, `png.c`; `mode = PNG_IS_READ_STRUCT`, everything else zero except what the
check shows).

## Done when

- `Png.Oracle.State` has the definitions of `checks/oracle/state.lean`; every `#guard` of it holds.
- The module doc names `pngstruct.h`, lists the `png_struct` fields it keeps, and says which are left out.
- `projects/libpng/tools/check-task.sh oracle/state` passes.

## Files

This task may add and change only (`*` crosses directories):

- `projects/libpng/oracle/Png/Oracle/State.lean`
- `projects/libpng/oracle/Png/Oracle/State/*`
- `projects/libpng/tests/Png/Test/OracleState*.lean`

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

`projects/libpng/tools/check-task.sh oracle/state` must pass too: `checks/oracle/state.lean` states what this
task provides, under the names other tasks import. Do not edit it; if it is wrong, say so in your
result's `debug`.
