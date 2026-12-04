# libpng's reading API

Maintained by the task `libpng/surface-area/read`. Part of the inventory of libpng's surface
(`../surface-area.json`, `../README.md`): every public function and every exported internal
defined in `pngread.c`, `pngpread.c`, `pngrtran.c`, `pngrutil.c` and `pngrio.c` of the vendored
libpng 1.6.59 (`upstream/`), with the reader's behaviour around them.

Conventions:

- Citations are `file.c:LINE` into `upstream/`, and `png-3.md §` plus a section number into the
  W3C Third Edition (`standard/png-3.md`). The code is the authority; where `png.h`'s comments or
  `upstream/libpng-manual.txt` disagree, that is said (collected again in section 8).
- "Default build" means the configuration of `scripts/pnglibconf.h.prebuilt` (the one
  `surface-area.json` was generated from). Everything in this document is in that build unless a
  `PNG_*_SUPPORTED` macro is named as turning it off. The macros that matter here are all
  defined there: `PNG_READ_SUPPORTED`, `PNG_SEQUENTIAL_READ_SUPPORTED`,
  `PNG_PROGRESSIVE_READ_SUPPORTED`, `PNG_SIMPLIFIED_READ_SUPPORTED`,
  `PNG_READ_TRANSFORMS_SUPPORTED`, `PNG_READ_INTERLACING_SUPPORTED`,
  `PNG_BENIGN_READ_ERRORS_SUPPORTED`, `PNG_HANDLE_AS_UNKNOWN_SUPPORTED`,
  `PNG_READ_UNKNOWN_CHUNKS_SUPPORTED`, `PNG_READ_USER_CHUNKS_SUPPORTED`,
  `PNG_SAVE_UNKNOWN_CHUNKS_SUPPORTED`, `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`,
  `PNG_SET_USER_LIMITS_SUPPORTED`, `PNG_USER_LIMITS_SUPPORTED`, `PNG_SET_OPTION_SUPPORTED`,
  `PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED`, `PNG_MNG_FEATURES_SUPPORTED`,
  `PNG_READ_INT_FUNCTIONS_SUPPORTED`, `PNG_IO_STATE_SUPPORTED`, `PNG_STDIO_SUPPORTED`, every
  `PNG_READ_cHNK_SUPPORTED` for the chunks below, and every `PNG_READ_*` transform. Not defined
  by default: `PNG_DISABLE_ADLER32_CHECK_SUPPORTED`. Numeric settings of the default build:
  `PNG_USER_WIDTH_MAX` = `PNG_USER_HEIGHT_MAX` = 1000000, `PNG_USER_CHUNK_CACHE_MAX` = 1000,
  `PNG_USER_CHUNK_MALLOC_MAX` = 8000000, `PNG_IDAT_READ_SIZE` = `PNG_ZBUF_SIZE` = 8192,
  `PNG_INFLATE_BUF_SIZE` = 1024 (lines 209-225 of `scripts/pnglibconf.h.prebuilt`, which the
  citation checker cannot address because it is not a top-level `.h` file).
- `png_ptr` is the `png_struct` (`pngstruct.h`), `info_ptr` the `png_info` (`pnginfo.h`).
  "Field `x`" means `png_ptr->x` unless `info_ptr` is named.
- Pass numbers are libpng's, 0 to 6; the standard numbers the Adam7 passes 1 to 7
  (`png-3.md §8.1`).

## 0. How the reader reports errors

Everything below says which of these a failure goes through; the default read struct decides
what each does.

- `png_error(png_ptr, msg)`: calls the application's `error_fn` (or `png_default_error`), which
  must not return; the default longjmps to the `setjmp` the application made. Never returns to
  its caller. `png_chunk_error(png_ptr, msg)` is `png_error` with the message prefixed by the
  current chunk name and `": "`, e.g. `"IHDR: CRC error"`; a non-letter byte of the name is
  printed as `[XX]` hex (`png_format_buffer`, `pngerror.c:379-421`;
  `png_chunk_error`, `pngerror.c:425-438`).
- `png_warning` / `png_chunk_warning`: call `warn_fn` and return (`png_chunk_warning`,
  `pngerror.c:442-454`).
- `png_chunk_report(png_ptr, msg, level)`: on a read struct, a `png_chunk_warning` for levels
  below `PNG_CHUNK_ERROR`, else a `png_chunk_benign_error` (`png_chunk_report`,
  `pngerror.c:476-497`). The `png_set_*` functions use level `PNG_CHUNK_WRITE_ERROR`
  (`pngpriv.h:2053-2055`), so **while reading these reports are warnings**.
- `png_benign_error` / `png_chunk_benign_error`: a warning when `PNG_FLAG_BENIGN_ERRORS_WARN` is
  set, else an error (`png_chunk_benign_error`, `pngerror.c:459-472`; `png_benign_error`,
  `pngerror.c:307-335`, which also adds the chunk prefix when reading and
  `png_ptr->chunk_name != 0`). A read struct is created with `PNG_FLAG_BENIGN_ERRORS_WARN` set
  (`pngread.c:61-62`, under `PNG_BENIGN_READ_ERRORS_SUPPORTED`), so **in the default build every
  benign error while reading is a warning** unless the application calls
  `png_set_benign_errors(png_ptr, 0)`.
- `png_app_warning`: warning if `PNG_FLAG_APP_WARNINGS_WARN`, else error;
  `png_app_error`: warning if `PNG_FLAG_APP_ERRORS_WARN`, else error (`png_app_error`,
  `pngerror.c:350-361`). A read struct gets `PNG_FLAG_APP_WARNINGS_WARN` in release builds
  (`pngread.c:67-69`; 1.6.59 is a release build, `PNG_RELEASE_BUILD` at `pngpriv.h:446-448`) but
  not `PNG_FLAG_APP_ERRORS_WARN`, so **`png_app_error` is a `png_error` by default** and
  `png_app_warning` a warning. `png_set_benign_errors(png_ptr, 1)` sets all three flags
  (`png_set_benign_errors`, `pngset.c:1926-1943`); the simplified API does exactly that
  (`pngread.c:1284-1286`).
- The simplified API installs `png_safe_error` / `png_safe_warning` (`pngread.c:1134-1135`): an
  error copies the message into `image->message`, sets `PNG_IMAGE_ERROR` and longjmps back into
  `png_safe_execute`, which returns 0 (`png_safe_error`, `pngerror.c:763-796`;
  `png_safe_execute`, `pngerror.c:814-848`); a warning is recorded only if nothing was recorded
  before (`png_safe_warning`, `pngerror.c:799-811`).

## 1. The three ways to read

### 1.1 The sequential reader

`png_read_info`, then optionally transforms and `png_read_update_info` /
`png_start_read_image`, then rows with `png_read_row` / `png_read_rows` / `png_read_image`, then
`png_read_end` (`png_read_png` does all of it). libpng pulls bytes through `read_data_fn`
(`png_read_data`, `pngrio.c:30-40`), which must deliver exactly the bytes asked for or call
`png_error`.

- `png_read_info` reads the signature and every chunk up to the first `IDAT` header, and stops
  with `idat_size` set to that chunk's length (`pngread.c:158-162`).
- Rows inflate `IDAT` data on demand, one row (filter byte included) at a time
  (`pngread.c:447-448`), reading further `IDAT` headers as the data runs out
  (`pngrutil.c:4201-4211`).
- After the last row `png_read_finish_IDAT` drains the zlib stream and the CRC of the current
  `IDAT` (`pngrutil.c:4317-4359`); `png_read_end` then reads chunks up to and including `IEND`
  (`pngread.c:702-756`). Nothing after `IEND` is read.

### 1.2 The progressive reader

`png_set_progressive_read_fn` installs three callbacks; the application pushes arbitrary pieces
of the datastream with `png_process_data`. A state machine (`process_mode`,
`pngpread.c:18-25`) resumes where the previous call stopped: signature
(`png_push_read_sig`), chunk (`png_push_read_chunk`), `IDAT` (`png_push_read_IDAT`), done.
Non-`IDAT` chunks are processed only once the whole chunk plus CRC is buffered
(`PNG_PUSH_SAVE_BUFFER_IF_FULL`, `pngpread.c:27-29`); `IDAT` data is streamed to zlib as it
arrives (`png_push_read_IDAT`, `pngpread.c:403-494`). `info_fn` is called at the first `IDAT`
header (`pngpread.c:269-279`), and again, after the benign error "Too many IDATs found", for an
`IDAT` that follows some other chunk after the image data (`pngpread.c:203-230` lets such an
`IDAT` reach the same branch), `row_fn` for each row (`png_push_have_row`,
`pngpread.c:897-903`), `end_fn` after `IEND` (`pngpread.c:249-256`). The progressive reader
never calls `png_read_start_row` itself: `info_fn` must call `png_start_read_image` or
`png_read_update_info` (only those two call it, `pngread.c:171-217`), or the row buffer is never
allocated and the zlib stream never claimed for `IDAT`.

### 1.3 The simplified API

`png_image_begin_read_from_file` / `_stdio` / `_memory` create a read struct with
`png_safe_error`, run `png_read_info` (`png_image_read_header`, `pngread.c:1277-1335`) and fill
`png_image`; `png_image_finish_read` picks transforms for the requested `format`, calls
`png_read_update_info` and reads every row with `png_read_row` (`png_image_read_direct`,
`pngread.c:3620-4086`, or the colour-map path from `png_image_read_colormapped`,
`pngread.c:3004-3132`), then frees everything (`pngread.c:4175`). It is the sequential reader
underneath, with three differences: benign and app errors are warnings
(`pngread.c:1284-1286`); `png_read_end` is never called (it appears in `pngread.c` only in
`png_read_png`, `pngread.c:1068`); and errors become a 0 return with `image->message`.

### 1.4 Where they differ

| Input | Sequential | Progressive | Simplified |
|---|---|---|---|
| Input ends early (no more bytes) | whatever `read_data_fn` does; the stdio default calls `png_error("Read Error")` (`pngrio.c:61-62`) | nothing: `png_process_data` returns when its buffer is consumed (`pngpread.c:58-61`), the partial chunk is saved (`pngpread.c:333-391`); `end_fn` is simply never called | `png_error("read beyond end of data")` from memory (`pngread.c:1429`), `"Read Error"` from a file; returned as 0 |
| `IDAT` chunks end before the image (next chunk is not `IDAT`) | `png_error("Not enough image data")` (`pngrutil.c:4209-4210`) | `png_error("Not enough compressed data")` if the zlib stream has not ended (`pngpread.c:420-428`) | as sequential |
| zlib stream ends (`Z_STREAM_END`) before the last row | `png_error("Not enough image data")` (`pngrutil.c:4304-4310`) | no error: `PNG_FLAG_ZSTREAM_ENDED` is set (`pngpread.c:596-597`), later `IDAT` bytes are ignored (`pngpread.c:515-516`), the remaining rows are never delivered and `end_fn` is still called at `IEND` | as sequential |
| corrupt deflate data while rows remain | `png_chunk_error(zstream.msg)` (`pngrutil.c:4289-4294`) | `Z_DATA_ERROR`: `png_benign_error("IDAT: ADLER32 checksum mismatch")`, a warning by default, whatever the data error was; other zlib errors: `png_error("Decompression error in IDAT")` (`pngpread.c:544-566`); remaining rows are not delivered | as sequential |
| data error or truncation after the last row | benign error with the zlib message (`pngrutil.c:4296-4299`) | `png_warning("Truncated compressed data in IDAT")` (`pngpread.c:553-555`) | as sequential |
| extra deflate data / extra bytes after the stream | `png_chunk_benign_error("Extra compressed data")` (`pngrutil.c:4284-4285`), `"Too much image data"` (`pngrutil.c:4312-4313`) | `png_warning("Extra compressed data in IDAT")` (`pngpread.c:576-588`), `png_warning("Extra compression data in IDAT")` (`pngpread.c:604-605`) | as sequential |
| `IDAT` after a non-`IDAT` chunk that followed `IDAT` | `png_benign_error("..Too many IDATs found")` in `png_read_end` (`pngread.c:747-751`); `IDAT` chunks met in `png_read_end` before any other chunk are skipped silently, because the stream is already marked ended | `png_benign_error("Too many IDATs found")` (`pngpread.c:228-229`), and `info_fn` is called again (section 1.2) | not read |
| chunks after the image data | read only if the application calls `png_read_end` | always read, through `IEND` | never read: a bad CRC, an out-of-place or invalid chunk, a missing `IEND`, all go unnoticed |
| bad CRC | same `png_crc_finish` path for every reader (section 3.2): critical chunk `png_chunk_error("CRC error")`, ancillary chunk `png_chunk_warning("CRC error")` and the chunk dropped | same | same, but only for chunks up to the end of the image data |
| bytes after `IEND` | never read | discarded: `PNG_READ_DONE_MODE` empties the buffer (`pngpread.c:133-136`) | never read |
| out-of-range palette index | checked by default (section 4.6) | checked only when some transform is set (`pngpread.c:637-640`, compare `pngread.c:475-482`) | as sequential, but reported only by `png_read_end`, which is not called |
| filter method 64 (MNG) | rejected unless `png_permit_mng_features` and fewer than 3 signature bytes were pre-checked | the progressive reader never sets `PNG_HAVE_PNG_SIGNATURE`, so `png_check_IHDR` treats the stream as embedded (`png.c:2093-2109`) | as sequential |

Why: the sequential reader owns the input and can only fail when it ends; the progressive
reader cannot know the input has ended and treats deflate trouble more leniently because it
uses `Z_SYNC_FLUSH` on whatever arrived (`pngpread.c:534-541`); the simplified API stops at the
last row because it has what it needs.

## 2. The reader as a state machine

### 2.1 The `mode` bits

| Bit | Value | Set by |
|---|---|---|
| `PNG_HAVE_IHDR` | 0x01 (`png.h:642`) | `png_handle_IHDR`, before it reads the data (`pngrutil.c:919`) |
| `PNG_HAVE_PLTE` | 0x02 (`png.h:643`) | `png_handle_PLTE` on success (`pngrutil.c:1061`); also when `PLTE` is handled as unknown (`pngread.c:147-148`, `pngread.c:734-735`, `pngpread.c:264-265`) |
| `PNG_HAVE_IDAT` | 0x04 (`pngpriv.h:642`) | the sequential reader on an `IDAT` header (`pngread.c:127`), the progressive reader likewise (`pngpread.c:226`) |
| `PNG_AFTER_IDAT` | 0x08 (`png.h:644`) | first non-`IDAT` chunk after `IDAT` (`pngread.c:130-134`, `pngread.c:712`, `pngpread.c:232-238`); end of the zlib stream (`pngrutil.c:4281`, `pngrutil.c:4339`); end of each progressive `IDAT` chunk (`pngpread.c:491`); `png_handle_IEND` (`pngrutil.c:1096`); `png_handle_tIME` after `IDAT` (`pngrutil.c:2358-2359`) |
| `PNG_HAVE_IEND` | 0x10 (`pngpriv.h:644`) | `png_handle_IEND` (`pngrutil.c:1096`) |
| `PNG_HAVE_CHUNK_HEADER` | 0x100 (`pngpriv.h:648`) | progressive reader: a header has been read, the data not yet (`pngpread.c:198`, `pngpread.c:418`; cleared at `pngpread.c:287` and `pngpread.c:490`) |
| `PNG_BACKGROUND_IS_GRAY` | 0x800 (`pngpriv.h:651`) | `png_init_read_transformations` (`pngrtran.c:1540-1575`) |
| `PNG_HAVE_PNG_SIGNATURE` | 0x1000 (`pngpriv.h:652`) | `png_read_sig` (`pngrutil.c:143-144`), only if fewer than 3 signature bytes were declared already read (the application declares them with `png_set_sig_bytes`); never by the progressive reader |
| `PNG_HAVE_CHUNK_AFTER_IDAT` | 0x2000 (`pngpriv.h:653`) | any non-`IDAT` chunk after `IDAT` (`pngread.c:132`, `pngread.c:712`, `pngpread.c:237`); progressive also when an `IDAT` follows `PNG_AFTER_IDAT` (`pngpread.c:205-206`) |
| `PNG_IS_READ_STRUCT` | 0x8000 (`pngpriv.h:655`) | `png_create_read_struct_2` (`pngread.c:52`) |

The low bits are also recorded for each unknown chunk as `png_unknown_chunk::location`
(`pngrutil.c:2737`). Besides `mode`, the reader keeps `png_ptr->chunks`, one bit per known chunk
already handled (`png_file_has_chunk` / `png_file_add_chunk`, `pngstruct.h:114-120`). In
`pngrutil.c:3219-3223` a chunk is recorded only when its handler's result is "saved" or "ok", so
a chunk dropped for a bad CRC or a bad value does not make a later one a duplicate.

### 2.2 `flags` bits the reader sets

`PNG_FLAG_ZSTREAM_INITIALIZED` (zlib `inflateInit2` done, `pngrutil.c:499-500`),
`PNG_FLAG_ZSTREAM_ENDED` (`IDAT` stream finished, `pngrutil.c:4282`, `pngrutil.c:4340`,
`pngpread.c:547`, `pngpread.c:581`, `pngpread.c:597`), `PNG_FLAG_ROW_INIT` (rows initialised,
`pngrutil.c:4687`; it is what forbids further transform setters and a second
`png_read_update_info`), `PNG_FLAG_DETECT_UNINITIALIZED` (some transform setter ran,
`pngrtran.c:129`), the four CRC flags (`png_set_crc_action`), `PNG_FLAG_BENIGN_ERRORS_WARN` and
`PNG_FLAG_APP_WARNINGS_WARN` (creation, `pngread.c:61-69`), `PNG_FLAG_OPTIMIZE_ALPHA`
(`png_set_alpha_mode_fixed`). Values: `pngpriv.h:695-717`.

### 2.3 What is legal when

Calls (sequential reader):

1. Before `png_read_info`: `png_set_read_fn`, `png_set_sig_bytes`, limits, CRC action, unknown
   chunk handling, `png_set_read_status_fn`, and every transform setter except
   `png_set_rgb_to_gray*`, which needs the header to have been read: it calls
   `png_rtran_ok(png_ptr, 1)` (`pngrtran.c:1054`).
2. `png_read_info` reads the signature itself (`pngrutil.c:115-145`: a no-op once `sig_bytes`
   is 8, so a second call starts reading chunk headers where the first stopped, which is
   undefined territory and not guarded).
3. Between `png_read_info` and the first row: transform setters; `png_read_update_info` or
   `png_start_read_image` at most once in total. A second call is
   `png_app_error("png_read_update_info/png_start_read_image: duplicate call")` (or the
   symmetric message), an error by default (`pngread.c:189-192`, `pngread.c:212-215`).
4. Any transform setter after `PNG_FLAG_ROW_INIT` is
   `png_app_error("invalid after png_start_read_image or png_read_update_info")`
   (`png_rtran_ok`, `pngrtran.c:114-136`), an error by default. Exception:
   `png_set_read_user_transform_fn` does not check (`pngrtran.c:1132-1142`).
5. Rows: `png_read_row` initialises the rows itself if needed (`pngread.c:301-302`) and fails
   with `png_error("Invalid attempt to read row data")` if no `IDAT` has been seen
   (`pngread.c:443-444`), e.g. when called before `png_read_info`. Reading more rows than the
   image has goes on reading `IDAT` data past the end: `png_read_finish_IDAT` has already run, so
   the next `png_read_IDAT_data` reads a chunk header and fails with
   `png_error("Not enough image data")` (behaviour inferred from `pngrutil.c:4196-4211`, not
   exercised; uncertain).
6. `png_read_end` may be called after some of the rows: it drains the rest of the `IDAT`
   stream without decoding it (`pngread.c:685-693`, `pngrutil.c:4325-4341`). The source comment
   allows a call before row reading too, when the zlib stream has not been claimed for `IDAT`;
   what inflate then reports is not traced here (uncertain).

Chunks (both readers): the table in section 3.1 decides; in short, `IHDR` must come first
(any other known chunk before it is `png_chunk_error("missing IHDR")`, `pngrutil.c:3142-3144`,
and `IDAT` before it is `png_chunk_error("Missing IHDR before IDAT")`, `pngread.c:117-118`,
or `png_error` with the same text progressively, `pngpread.c:212-213`); a palette image needs
`PLTE` before `IDAT` (`pngread.c:120-122`, `pngpread.c:215-217`); `IEND` must follow `IDAT`.
An out-of-place, duplicated or wrong-length **critical** chunk is a `png_chunk_error`; an
ancillary one is skipped with a `png_chunk_benign_error` (`pngrutil.c:3207-3217`).
Unknown chunks are not position-checked at all: an unknown ancillary chunk before `IHDR` is
accepted (`pngrutil.c:3132-3137` runs before the `IHDR` check).

## 3. Chunks

### 3.1 Dispatch: `png_handle_chunk` and the rules table

Every reader reads a header with `png_read_chunk_header`, except that the progressive reader
reads the headers of continuation `IDAT` chunks itself, without the chunk-type check
(`pngpread.c:406-431`). Then:

1. `IDAT` is never given to a handler (`png_handle_IDAT` is `NULL`, `pngrutil.c:1089`); the
   readers process it themselves.
2. `IHDR` and `IEND` always go to `png_handle_chunk`.
3. Otherwise, if `png_chunk_unknown_handling` gives a non-zero keep value for the name
   (`png_set_keep_unknown_chunks` was called for it), `png_handle_unknown(..., keep)` handles it,
   even a known chunk (`pngread.c:142-155`, `pngread.c:724-736`, `pngpread.c:258-266`). A
   `PLTE` handled this way still sets `PNG_HAVE_PLTE`; an `IDAT` handled this way in
   `png_read_info` sets `idat_size` to 0 and ends `png_read_info` (`pngread.c:150-154`).
4. Otherwise `png_handle_chunk` (`pngrutil.c:3115-3226`), which, for a known chunk with a
   compiled-in handler, checks in this order and with these messages:
   - not `IHDR` and no `PNG_HAVE_IHDR`: `png_chunk_error("missing IHDR")`, whatever the chunk;
   - `mode & pos_before` non-zero, or not all of `pos_after` set: `"out of place"`;
   - `multiple` is 0 and the chunk is already recorded: `"duplicate"`;
   - `length < min_length`: `"too short"`;
   - `max_length` a number and `length` above it: `"too long"`; `Limit` and
     `length > png_chunk_max(png_ptr)`: `"length exceeds libpng limit"`; `NoCheck`: no check;
   - then the handler.
   A message from these checks is a `png_chunk_error` for a critical chunk, else the data is
   skipped with `png_crc_finish` (CRC still checked) and the message is a
   `png_chunk_benign_error` (`pngrutil.c:3207-3217`). Unknown chunks, and known chunks whose
   handler is compiled out (`PNG_READ_cHNK_SUPPORTED` undefined), go to
   `png_handle_unknown(..., PNG_HANDLE_CHUNK_AS_DEFAULT)` with no position check
   (`pngrutil.c:3132-3137`).

The table is `read_chunks` (`pngrutil.c:2995-3092`). `before` lists the `mode` bits that must
**not** be set, `after` the bits that must all be set; `hCOL` is
`PNG_HAVE_PLTE|PNG_HAVE_IDAT`, `aIDAT` is `PNG_AFTER_IDAT`. `NoCheck` = no maximum, `Limit` =
`png_chunk_max`, `LKMin` = 14 (3 + the 11-byte minimal zlib stream, `pngrutil.c:23`,
`pngrutil.c:3033`).

| Chunk | max | min | before | after | multiple | handler |
|---|---|---|---|---|---|---|
| `IHDR` | 13 | 13 | IHDR | | no | `png_handle_IHDR` |
| `PLTE` | NoCheck | 0 | | IHDR | yes (handler checks) | `png_handle_PLTE` |
| `IDAT` | NoCheck | 0 | AFTER_IDAT | IHDR | yes | none (reader) |
| `IEND` | NoCheck | 0 | | AFTER_IDAT | no | `png_handle_IEND` |
| `tRNS` | 256 | 0 | IDAT | IHDR | no | `png_handle_tRNS` |
| `cHRM` | 32 | 32 | PLTE, IDAT | IHDR | no | `png_handle_cHRM` |
| `gAMA` | 4 | 4 | PLTE, IDAT | IHDR | no | `png_handle_gAMA` |
| `iCCP` | NoCheck | 14 | PLTE, IDAT | IHDR | no | `png_handle_iCCP` |
| `sBIT` | 4 | 1 | PLTE, IDAT | IHDR | no | `png_handle_sBIT` |
| `sRGB` | 1 | 1 | PLTE, IDAT | IHDR | no | `png_handle_sRGB` |
| `cICP` | 4 | 4 | PLTE, IDAT | IHDR | no | `png_handle_cICP` |
| `mDCV` | 24 | 24 | PLTE, IDAT | IHDR | no | `png_handle_mDCV` |
| `eXIf` | Limit | 4 | | IHDR | no | `png_handle_eXIf` |
| `cLLI` | 8 | 8 | PLTE, IDAT | IHDR | no | `png_handle_cLLI` |
| `tEXt` | NoCheck | 2 | | IHDR | yes | `png_handle_tEXt` |
| `zTXt` | Limit | 14 | | IHDR | yes | `png_handle_zTXt` |
| `iTXt` | NoCheck | 6 | | IHDR | yes | `png_handle_iTXt` |
| `bKGD` | 6 | 1 | IDAT | IHDR | no | `png_handle_bKGD` |
| `hIST` | 1024 | 0 | IDAT | PLTE | no | `png_handle_hIST` |
| `pHYs` | 9 | 9 | IDAT | IHDR | no | `png_handle_pHYs` |
| `sPLT` | NoCheck | 3 | IDAT | IHDR | yes | `png_handle_sPLT` |
| `tIME` | 7 | 7 | | IHDR | no | `png_handle_tIME` |
| `acTL`, `fcTL`, `fdAT` | | | | | | none: always unknown (`pngrutil.c:2980-2982`) |
| `oFFs` | 9 | 9 | IDAT | IHDR | no | `png_handle_oFFs` |
| `pCAL` | NoCheck | 14 | IDAT | IHDR | no | `png_handle_pCAL` |
| `sCAL` | Limit | 4 | IDAT | IHDR | no | `png_handle_sCAL` |

Against the standard: the ordering rules are `png-3.md §5.6`, whose Table 7 is not rendered in
the vendored Markdown (it reads `[TABLE]`), so the per-chunk positions above cannot be checked
against `png-3.md` here except where a chunk's own section states them: `IHDR` first
(`png-3.md §11.2.1`), `IDAT` chunks consecutive (`png-3.md §11.2.3`), at most one `PLTE`
(`png-3.md §11.2.2`), `cICP` and `mDCV` before `PLTE` and `IDAT` (`png-3.md §11.3.2.6`,
`png-3.md §11.3.2.7`), one `eXIf` (`png-3.md §11.3.4.5`). libpng does not enforce "`IDAT`
chunks consecutive" as an error: a later `IDAT` is only a benign error (section 1.4).

`png_read_chunk_header` itself rejects, before any of this, a length with the top bit set and
an invalid chunk type (section 3.3). For known-length ancillary chunks a wrong length is a
benign error, as `png-3.md §13.2` recommends for ancillary chunks; for critical `IHDR` it is
fatal.

### 3.2 CRCs: `png_crc_finish` and `png_set_crc_action`

Every chunk's data goes through `png_crc_read`, which feeds the running CRC
(`pngrutil.c:225-233`); the header's type bytes were fed by `png_read_chunk_header`
(`pngrutil.c:200-202`). `png_crc_finish(png_ptr, skip)` reads and CRCs `skip` more bytes, reads
the 4-byte CRC and compares (`png_crc_finish_critical`, `pngrutil.c:311-357`;
`png_crc_error`, `pngrutil.c:238-299`). Outcomes by the four flags `png_set_crc_action` sets:

| Chunk class | Flags | On mismatch |
|---|---|---|
| critical | none (default, `PNG_CRC_DEFAULT`/`ERROR_QUIT`) | `png_chunk_error("CRC error")` |
| critical | `PNG_FLAG_CRC_CRITICAL_USE` (`PNG_CRC_WARN_USE`) | `png_chunk_warning("CRC error")`, returns 1 |
| critical | `USE|IGNORE` (`PNG_CRC_QUIET_USE`) | CRC not compared, returns 0 |
| ancillary | none (default, `PNG_CRC_DEFAULT`/`WARN_DISCARD`/`WARN_USE`) | `png_chunk_warning("CRC error")`, returns 1 |
| ancillary | `NOWARN` (`PNG_CRC_ERROR_QUIT`) | `png_chunk_error("CRC error")` |
| ancillary | `USE|NOWARN` (`PNG_CRC_QUIET_USE`) | CRC not compared, returns 0 |

A return of 1 makes nearly every ancillary handler drop the chunk (`return handled_error`). The
ones that ignore the return and use the data are `png_handle_IHDR` (`pngrutil.c:922`),
`png_handle_PLTE` (`pngrutil.c:1049`), `png_handle_IEND` (`pngrutil.c:1101`), the `IDAT`
readers, and `png_cache_unknown_chunk` (`pngrutil.c:2762`), so an unknown chunk with a bad CRC
is still stored or passed to the user callback, after the warning. `png_handle_PLTE` and
`png_handle_IEND` pass "handle as ancillary": `PLTE` of a non-palette image and `IEND` get the
ancillary treatment (a warning by default) although they are critical
(`pngrutil.c:1049-1051`, `pngrutil.c:1101`); this is consistent with `png-3.md §13.1`, which
allows ignoring an invalid `PLTE` in a truecolour image and an invalid `IEND`.

`PNG_CRC_WARN_USE` for ancillary chunks therefore discards the data, as `PNG_CRC_WARN_DISCARD`
does: `png.h:1504` and the manual say "warn/use data" (section 8).

### 3.3 Chunk header: length and type

`png_read_chunk_header` (`pngrutil.c:182-222`): reads 8 bytes; the length through
`png_get_uint_31`, so a length above `PNG_UINT_31_MAX` is
`png_error("PNG unsigned integer out of range")` (`pngrutil.c:197`, `pngrutil.c:45-46`; also
rechecked as `png_chunk_error("bad header (invalid length)")`, `pngrutil.c:210-211`, which
cannot fire after the first check). The type must pass `check_chunk_name`
(`pngrutil.c:152-177`), else `png_chunk_error("bad header (invalid type)")`
(`pngrutil.c:214-215`): bytes 1, 2 and 4 must be ASCII letters and byte 3 (the reserved-bit
byte) an **upper-case** letter. `png-3.md §5.3` restricts all four bytes to letters, and
`png-3.md §13.5` says decoders should not flag an error when the reserved bit is 1: a lower-case
third letter is a fatal error in libpng, a departure from the standard.

### 3.4 Critical chunks

#### `IHDR` (`png-3.md §11.2.1`)

`png_handle_IHDR` (`pngrutil.c:907-980`). Length exactly 13 (table; the progressive reader
checks first with `png_error("Invalid IHDR length")`, `pngpread.c:242-243`). Sets
`PNG_HAVE_IHDR` before reading; the CRC is checked before the values are used (critical: CRC
error is fatal). Width and height go through `png_get_uint_31`
(`png_error("PNG unsigned integer out of range")` above 2^31-1). Stores `width`, `height`,
`bit_depth`, `interlaced`, `color_type`, `filter_type` (with `PNG_MNG_FEATURES_SUPPORTED`),
`compression_type`, `channels`, `pixel_depth`, `rowbytes` in `png_ptr`
(`pngrutil.c:933-967`), then `png_set_IHDR` stores them in `info_ptr` and runs
`png_check_IHDR` (`png.c:1960-2122`), which warns once per problem and then calls
`png_error("Invalid IHDR data")` (`png.c:2120-2121`). The warnings:

- `"Image width is zero in IHDR"`, `"Image height is zero in IHDR"` (`png.c:1971`,
  `png.c:2023`): `png-3.md §11.2.1` says zero is invalid;
- `"Image width is too large for this architecture"` when the 8-aligned width exceeds
  `(PNG_SIZE_MAX - 48 - 1) / 8 - 1` (`png.c:1990-2009`; never on 64-bit hosts);
- `"Image width exceeds user limit in IHDR"`, `"Image height exceeds user limit in IHDR"`
  against `user_width_max` / `user_height_max` (`png.c:2012-2041`);
- `"Invalid bit depth in IHDR"`, `"Invalid color type in IHDR"`,
  `"Invalid color type/bit depth combination in IHDR"` (`png.c:2044-2065`): exactly
  `png-3.md §11.2.1` Table 12;
- `"Unknown interlace method in IHDR"` (interlace >= 2), `"Unknown compression method in IHDR"`
  (`png.c:2067-2077`);
- filter method: 0, or 64 (intrapixel differencing) only with `png_permit_mng_features`, an RGB
  or RGBA colour type, and no `PNG_HAVE_PNG_SIGNATURE`; otherwise
  `"Unknown filter method in IHDR"` / `"Invalid filter method in IHDR"`, plus
  `"MNG features are not allowed in a PNG datastream"` when MNG features are permitted and the
  signature was read (`png.c:2089-2109`).

A second `IHDR` is `"IHDR: out of place"`, fatal. Unknown/odd colour types: `channels` is 1 for
any invalid colour type (`pngrutil.c:946`), harmless because `png_check_IHDR` then errors.

#### `PLTE` (`png-3.md §11.2.2`)

`png_handle_PLTE` (`pngrutil.c:987-1084`), no table length check. Failing checks, in order:
`PNG_HAVE_PLTE` already: `"duplicate"`; `PNG_HAVE_IDAT`: `"out of place"`; grey colour type:
`"ignored in grayscale PNG"`; `length > 768` or not a multiple of 3: `"invalid"`; non-palette
image with `tRNS` or `bKGD` already handled: `"out of place"` (`pngrutil.c:999-1024`). On
failure: palette image, `png_chunk_error` after skipping the data; other colour types, the data
is skipped as ancillary and `png_chunk_benign_error` (`pngrutil.c:1067-1078`). On success: a
palette longer than `2^bit_depth` entries (palette image) is **silently truncated** to
`2^bit_depth` entries (`pngrutil.c:1028-1041`), where `png-3.md §11.2.2` says the count "shall
not exceed" that range; `PNG_HAVE_PLTE` is set, and `png_set_PLTE` stores the palette in both
`info_ptr->palette` and `png_ptr->palette` (each a 256-entry allocation). A zero-length `PLTE`
passes the handler's checks and then `png_set_PLTE` calls `png_error("Invalid palette")` for
**any** colour type unless `png_permit_mng_features` allowed an empty `PLTE`
(`pngset.c:776-785`); `png-3.md §13.1` would let a truecolour decoder ignore it.

#### `IDAT` (`png-3.md §11.2.3`, `png-3.md §10.2`)

No handler; see section 4.1. The reader checks at each `IDAT` header that `IHDR` and (palette
images) `PLTE` were seen (`pngread.c:115-128`, `pngpread.c:203-230`). Zero-length `IDAT`
chunks are accepted anywhere in the run.

#### `IEND` (`png-3.md §11.2.4`)

`png_handle_IEND` (`pngrutil.c:1091-1105`): sets `PNG_AFTER_IDAT|PNG_HAVE_IEND`; a non-zero
length is `png_chunk_benign_error("invalid")` and the data is skipped; the CRC is checked as
ancillary (a warning by default). Before `IDAT` it is `"IEND: out of place"`, fatal (table).
In `png_read_info` (sequential) an `IEND` before any `IDAT` therefore errors there.

### 3.5 Ancillary chunks

Unless stated, every handler reads the data with `png_crc_read`, drops the chunk if
`png_crc_finish` reports a CRC error, and reports a bad value with
`png_chunk_benign_error` (a warning by default; the chunk is then ignored, as
`png-3.md §13.2` recommends). Values go to `info_ptr` through the `png_set_*` function named,
which allocates through `png_ptr`'s `malloc_fn`.

- **`tRNS`** (`png-3.md §11.3.1.1`), `png_handle_tRNS` (`pngrutil.c:1695-1774`): grey needs
  length 2, RGB length 6, else `"invalid"`; palette needs `PNG_HAVE_PLTE` (`"out of place"`) and
  `1 <= length <= num_palette` (`"invalid"`); grey-alpha and RGBA: `"invalid with alpha
  channel"` (`png-3.md §11.3.1.1`: "shall not appear"). Sets `png_ptr->num_trans` and
  `png_ptr->trans_color` (reset to 0 on CRC error), then `png_set_tRNS`, which copies the alpha
  values into 256-byte arrays in both structs (missing entries 255) and only **warns**
  `"tRNS chunk has out-of-range samples for bit_depth"` when a grey/RGB sample exceeds the bit
  depth (`pngset.c:1240-1255`): the value is kept unmasked, where `png-3.md §11.3.1.1` says
  decoders must mask the unused high bits.
- **`cHRM`** (`png-3.md §11.3.2.1`), `png_handle_cHRM` (`pngrutil.c:1233-1282`): eight 4-byte
  values read as **signed** (`png_get_int_32_checked`, `pngrutil.c:1215-1231`); only
  0x80000000 is `"invalid"`, so values 0x80000001-0xFFFFFFFF, outside the standard's
  four-byte unsigned range, are stored as negative numbers by `png_set_cHRM_fixed` without
  further checks (`pngset.c:39-58`). Also copied to `png_ptr->chromaticities` unless `mDCV` was
  seen (with `PNG_READ_RGB_TO_GRAY_SUPPORTED`).
- **`gAMA`** (`png-3.md §11.3.2.2`), `png_handle_gAMA` (`pngrutil.c:1108-1141`): a value above
  `PNG_UINT_31_MAX` is `"invalid"`; 0 is accepted and stored. `png_set_gAMA_fixed`; with
  `PNG_READ_GAMMA_SUPPORTED` the value becomes `png_ptr->chunk_gamma` if that is still 0
  (`pngrutil.c:1131-1137`).
- **`iCCP`** (`png-3.md §11.3.2.3`), `png_handle_iCCP` (`pngrutil.c:1333-1553`): reads up to 81
  bytes of keyword; fewer than 11 bytes left: `"too short"`; keyword length outside 1-79:
  `"bad keyword"` (the Latin-1 and space rules of `png-3.md §11.3.2.3` are **not** checked);
  compression byte not 0: `"bad compression method"`. Then inflates in three steps, checking
  the 132-byte header (`png_icc_check_length`, `png_icc_check_header`), the tag table
  (`png_icc_check_tag_table`), then the rest; each check reports its own
  `png_chunk_benign_error("profile '<name>': <value>: <reason>")` (`png_icc_profile_error`,
  `png.c:1538-1574`), e.g. `"too short"` (profile < 132 bytes, `png.c:1584-1591`) or
  `"profile too long"` (above `png_chunk_max`, `png.c:1593-1611`). A truncated stream reports the zlib message (e.g.
  `"truncated"`). Data after the end of the zlib stream: with benign errors as warnings,
  `png_chunk_warning("extra compressed data")` and the profile is kept; otherwise
  `"extra compressed data"` as a benign error (`pngrutil.c:1450-1464`). On success the profile
  buffer is stolen into `info_ptr->iccp_profile` / `iccp_name` / `iccp_proflen` with
  `PNG_FREE_ICCP` and `PNG_INFO_iCCP` (`pngrutil.c:1469-1488`). `iCCP` and `sRGB` may coexist.
  `iCCP` does not set `chunk_gamma` (libpng does not use ICC profiles for gamma).
- **`sBIT`** (`png-3.md §11.3.2.4`), `png_handle_sBIT` (`pngrutil.c:1146-1209`): length must be
  3 for palette images and `channels` otherwise (`"bad length"`); each value must be in
  `1..sample_depth` (8 for palette images), else `"invalid"`, as `png-3.md §11.3.2.4` requires.
  Stored in `png_ptr->sig_bit` (grey copied to red/green/blue) and by `png_set_sBIT`.
- **`sRGB`** (`png-3.md §11.3.2.5`), `png_handle_sRGB` (`pngrutil.c:1287-1327`): intent above 3:
  `"invalid"`. `png_set_sRGB`; sets `chunk_gamma` to `PNG_GAMMA_sRGB_INVERSE` (45455) unless a
  `cICP` was seen and `chunk_gamma` is already set (`pngrutil.c:1316-1323`).
- **`cICP`** (`png-3.md §11.3.2.6`), `png_handle_cICP` (`pngrutil.c:1890-1924`): four bytes, no
  checks in the handler. `png_set_cICP` writes the four values into `info_ptr`, but when the
  matrix-coefficients byte is non-zero it warns `"Invalid cICP matrix coefficients"` and
  returns before setting `PNG_INFO_cICP` in `info_ptr->valid` (`pngset.c:140-156`), so the
  application is not told about the chunk. `png-3.md §11.3.2.6` says the byte "shall be set
  to 0". The handler still returns "ok", so the chunk counts as seen (duplicates, `sRGB` gamma
  precedence, the simplified API's colour-space test). It does not set `chunk_gamma` or the
  chromaticities: both are marked TODO in the source (`pngrutil.c:1905-1920`).
- **`mDCV`** (`png-3.md §11.3.2.7`), `png_handle_mDCV` (`pngrutil.c:1952-2001`): eight 2-byte
  chromaticities, shifted left by 1 to turn 50000ths into 100000ths (passed in cHRM order, white
  point first), and two 4-byte luminances. `png_set_mDCV_fixed` reports chromaticities it cannot
  represent, or a luminance above 0x7FFFFFFF, through `png_chunk_report` (a warning while
  reading) and then stores nothing (`pngset.c:243-272`). The handler sets
  `png_ptr->chromaticities` in any case.
- **`cLLI`** (`png-3.md §11.3.2.8`), `png_handle_cLLI` (`pngrutil.c:1929-1947`): two 4-byte
  values. `png_set_cLLI_fixed` reports a value above 0x7FFFFFFF as
  `"cLLI light level exceeds PNG limit"` through `png_chunk_report` (a warning while reading)
  and stores nothing (`pngset.c:174-185`).
- **`tEXt`** (`png-3.md §11.3.3.2`), `png_handle_tEXt` (`pngrutil.c:2381-2448`): counts against
  `user_chunk_cache_max` (section 5); buffer `length + 1` from `png_read_buffer` (`"out of
  memory"` if above `png_chunk_max`); keyword up to the first NUL, text the rest (no NUL:
  empty text). The keyword's length (1-79) and characters (`png-3.md §11.3.3.1`) are **not**
  checked. `png_set_text_2`; failure `"out of memory"`.
- **`zTXt`** (`png-3.md §11.3.3.3`), `png_handle_zTXt` (`pngrutil.c:2453-2564`): counts against
  the chunk cache; keyword length outside 1-79: `"bad keyword"`; fewer than keyword + 3 bytes:
  `"truncated"`; compression byte not 0: `"unknown compression type"`; then
  `png_decompress_chunk` (`pngrutil.c:686-834`), limited to `png_chunk_max` bytes in all,
  reporting the zlib message on failure and `"extra compressed data"` (benign) for data after
  the stream. Stored with `PNG_TEXT_COMPRESSION_zTXt`.
- **`iTXt`** (`png-3.md §11.3.3.4`), `png_handle_iTXt` (`pngrutil.c:2569-2713`): counts against
  the chunk cache; `"bad keyword"` as `zTXt`; fewer than keyword + 5 bytes: `"truncated"`;
  compression flag 0 (method byte ignored, as `png-3.md §11.3.3.4` says decoders shall), or flag
  1 with method 0, else `"bad compression info"`; missing NULs after language or translated
  keyword: `"truncated"`; compressed text decompressed as for `zTXt`. Language tag and UTF-8 are
  not validated.
- **`bKGD`** (`png-3.md §11.3.4.1`), `png_handle_bKGD` (`pngrutil.c:1779-1885`): palette image
  needs `PLTE` (`"out of place"`) and length 1; colour types with colour need 6, grey 2
  (`"invalid"`). Palette index at or beyond `info_ptr->num_palette`: `"invalid index"`; grey
  value above `2^bit_depth - 1` for depth <= 8: `"invalid gray level"`; RGB samples with a
  non-zero high byte at depth 8: `"invalid color"`. For palette images the RGB of the entry is
  filled in. `png_set_bKGD`.
- **`hIST`** (`png-3.md §11.3.4.2`), `png_handle_hIST` (`pngrutil.c:2050-2089`): needs
  `PNG_HAVE_PLTE` (table) and exactly `2 * num_palette` bytes (`"invalid"`); zero frequencies
  for used entries (the standard's "shall be nonzero") are not checked. `png_set_hIST`.
- **`pHYs`** (`png-3.md §11.3.4.3`), `png_handle_pHYs` (`pngrutil.c:2094-2115`): no value checks
  in the handler. `png_set_pHYs`.
- **`sPLT`** (`png-3.md §11.3.4.4`), `png_handle_sPLT` (`pngrutil.c:1558-1689`): counts against
  the chunk cache (the limit message here is `png_warning("No space in chunk cache for sPLT")`,
  not a benign error, `pngrutil.c:1584-1589`); no NUL leaving room for the depth byte:
  `png_warning("malformed sPLT chunk")`; entries not a multiple of the entry size:
  `png_warning("sPLT chunk has bad length")`; too many entries for memory:
  `png_warning("sPLT chunk too long")` / `"sPLT chunk requires too much memory"`
  (`pngrutil.c:1619-1657`). These are plain warnings, not benign errors. A sample depth other
  than 8 is read as 16 (`pngrutil.c:1626-1627`), where `png-3.md §11.3.4.4` says it shall be 8 or
  16; distinct palette names are not checked. `png_set_sPLT`.
- **`eXIf`** (`png-3.md §11.3.4.5`), `png_handle_eXIf` (`pngrutil.c:2006-2045`): length at least 4
  and at most `png_chunk_max` (table); the first four bytes must be `49 49 2A 00` or
  `4D 4D 00 2A`, else `"invalid"`. `png_set_eXIf_1`.
- **`tIME`** (`png-3.md §11.3.5.1`), `png_handle_tIME` (`pngrutil.c:2345-2376`): sets
  `PNG_AFTER_IDAT` when `PNG_HAVE_IDAT`; `png_set_tIME` ignores invalid dates with
  `png_warning("Ignoring invalid time value")` (`pngset.c:1165-1171`).
- **`oFFs`**, `png_handle_oFFs` (`pngrutil.c:2120-2141`), **`pCAL`**, `png_handle_pCAL`
  (`pngrutil.c:2146-2265`), **`sCAL`**, `png_handle_sCAL` (`pngrutil.c:2270-2340`): from the PNG
  extensions, not in `png-3.md`. `pCAL`: purpose string then at least 12 bytes (`"invalid"`),
  parameter count wrong for equation types 0-3 (`"invalid parameter count"`), type >= 4
  (`"unrecognized equation type"`, then the chunk is still stored), parameters running off the
  end (`"invalid data"`). `sCAL`: unit 1 or 2 (`"invalid unit"`), two positive floating-point
  strings filling the chunk exactly (`"bad width format"`, `"non-positive width"`,
  `"bad height format"`, `"non-positive height"`).
- **`acTL`, `fcTL`, `fdAT`** (`png-3.md §11.3.6`): no handler in 1.6.59; always handled as
  unknown chunks (`pngrutil.c:2971-2982`), so APNG data is kept only if the application asks to
  keep unknown chunks.

### 3.6 Unknown chunks: `png_handle_unknown`

What counts as critical: bit 5 of the first type byte is 0
(`PNG_CHUNK_CRITICAL`, `pngpriv.h:941-942`), `png-3.md §5.4`. An unknown chunk is either a type
libpng does not know, a known type whose handler is compiled out, or any type the application
named in a call to `png_set_keep_unknown_chunks`. `IHDR` and `IEND` are excepted; `IDAT` is
handled as unknown only in the special ways of `pngread.c:150-154` and `pngread.c:724-733`.

`png_handle_unknown(png_ptr, info_ptr, length, keep)` (`pngrutil.c:2769-2969`), default build:

1. If a user chunk callback is installed (`png_set_read_user_chunk_fn`), the chunk is cached
   (`png_cache_unknown_chunk`, `pngrutil.c:2720-2765`: length above `png_chunk_max` or no
   memory is `png_chunk_benign_error("unknown chunk exceeds memory limits")` and the chunk is
   skipped) and the callback called with `&png_ptr->unknown_chunk`. Negative return:
   `png_chunk_error("error in user chunk")`. Zero: if `keep` is below
   `PNG_HANDLE_CHUNK_IF_SAFE` it becomes `IF_SAFE`, with
   `png_chunk_warning("Saving unknown chunk:")` and
   `png_app_warning("forcing save of an unhandled chunk; please call png_set_keep_unknown_chunks")`
   when the global default is also below `IF_SAFE`. Positive: handled; `keep` becomes `NEVER`.
2. Otherwise `keep` `AS_DEFAULT` becomes the global default `unknown_default`; with
   `PNG_HANDLE_CHUNK_ALWAYS`, or `IF_SAFE` and an ancillary chunk, the chunk is cached; else
   skipped with `png_crc_finish`.
3. If `keep` is `ALWAYS`, or `IF_SAFE` and ancillary, the cached chunk is stored with
   `png_set_unknown_chunks` (result `handled_saved`), subject to `user_chunk_cache_max`
   (section 5).
4. The cache is freed. Then, if the chunk is critical and was neither saved nor handled by the
   callback: `png_chunk_error("unhandled critical chunk")` (`pngrutil.c:2964-2966`).

So an unknown critical chunk is fatal by default, as `png-3.md §13.1` requires of a decoder that
extracts the image, but is accepted when the application keeps it (`ALWAYS`) or its callback
returns a positive value. Keep values (`png.h:2583-2587`): `AS_DEFAULT` 0, `NEVER` 1, `IF_SAFE`
2, `ALWAYS` 3. Note that `IF_SAFE` tests the ancillary bit, not the safe-to-copy bit
(`pngrutil.c:2878-2880`).

## 4. Row decoding

### 4.1 `IDAT` to zlib

Rows start with `png_read_start_row` (section 7, `pngrutil.c:4412-4688`), which runs
`png_init_read_transformations`, sizes the row buffers from the maximum pixel depth the
transforms can produce, frees `read_buffer`, and claims the zlib stream for `IDAT`
(`png_inflate_claim`, `pngrutil.c:425-521`): `inflateInit2`/`inflateReset2` with window bits 0
(the window size is taken from the zlib header) unless the option
`PNG_MAXIMUM_INFLATE_WINDOW` is on. A failure there is `png_error(zstream.msg)`
(`pngrutil.c:4684-4685`). With zlib 1.2.4 or later every inflate goes through
`png_zlib_inflate` (`PNG_INFLATE`, `pngpriv.h:1725-1732`), which rejects a first byte whose CINFO
(high nibble) exceeds 7 with `Z_DATA_ERROR` and message `"invalid window size (libpng)"`
(`pngrutil.c:530-545`), i.e. a window above 32768 bytes (`png-3.md §10.1`).

Sequential: `png_read_IDAT_data(png_ptr, row_buf, rowbytes + 1)` (`pngrutil.c:4180-4315`) feeds
zlib from `read_buffer` in pieces of at most `IDAT_read_size` (8192) and `png_chunk_max`
bytes, crossing `IDAT` boundaries by finishing the CRC and reading the next header
(`pngrutil.c:4201-4211`), with `Z_NO_FLUSH`. Progressive: `png_process_IDAT_data`
(`pngpread.c:496-606`) inflates whatever arrived with `Z_SYNC_FLUSH` into `row_buf`, calling
`png_push_process_row` each time a whole row (filter byte included) is ready. The concatenation
of all `IDAT` data is one zlib stream (`png-3.md §10.2`) in both.

### 4.2 The row buffer

`big_row_buf` / `big_prev_row` hold `PNG_ROWBYTES(maximum_pixel_depth, width rounded up to 8)
+ 1 + (maximum_pixel_depth + 7) / 8` bytes plus 48 bytes of padding; `row_buf` and `prev_row`
point inside, 16-byte aligned at the first pixel (byte 0 is the filter type)
(`pngrutil.c:4593-4646`). `prev_row` is zeroed at the start and at each pass
(`pngrutil.c:4656`, `pngrutil.c:4376`), which gives the standard's "previous scanline is zero
for the first scanline of a pass" (`png-3.md §9.2`). Before transforms the row is
`PNG_ROWBYTES(pixel_depth, iwidth)` bytes, `iwidth` being the width of the current pass;
`PNG_ROWBYTES` is `width * (bits / 8)` for 8 bits or more, else `(width * bits + 7) / 8`
(`pngpriv.h:754-757`). After transforms the pixel depth is checked against the precomputed
maximum: `png_error("sequential row overflow")` / `"progressive row overflow"`, and, from the
second row on, against the first row's depth: `"internal sequential row size calculation
error"` / `"internal progressive row size calculation error"` (`pngread.c:485-493`,
`pngpread.c:643-651`).

### 4.3 Filters: `png_read_filter_row`

Filter byte 0 means none; 1-4 go to `png_read_filter_row` (`pngrutil.c:4162-4177`); 5 or more
is `png_error("bad adaptive filter value")` in both readers (`pngread.c:450-457`,
`pngpread.c:621-628`); `png-3.md §9.2` defines types 0-4. `bpp` is `(pixel_depth + 7) >> 3`
bytes (at least 1 for sub-byte pixels). All arithmetic is modulo 256 (`png-3.md §9.2`):

- Sub: `x += a`, from byte `bpp` on (`png_read_filter_row_sub`, `pngrutil.c:3962-3978`).
- Up: `x += b` (`png_read_filter_row_up`, `pngrutil.c:3980-3994`).
- Average: `x += floor((a + b) / 2)`, with `a = 0` for the first `bpp` bytes
  (`png_read_filter_row_avg`, `pngrutil.c:3996-4021`; `png-3.md §9.3`).
- Paeth: predictor chosen by `pa <= pb && pa <= pc` then `pb <= pc`, ties to a then b
  (`png_read_filter_row_paeth_1byte_pixel`, `pngrutil.c:4023-4072`, for `bpp` 1;
  `png_read_filter_row_paeth_multibyte_pixel`, `pngrutil.c:4074-4123`, otherwise), as
  `png-3.md §9.4`.

The functions are chosen once per image by `png_init_filter_functions`
(`pngrutil.c:4125-4160`); in this build no SIMD replacements (`PNG_FILTER_OPTIMIZATIONS`
undefined, `../README.md` explains `PNG_HARDWARE_OPTIMIZATIONS=OFF`). With MNG intrapixel
differencing permitted and filter method 64, the sequential reader then undoes it
(`png_do_read_intrapixel`, `pngread.c:225-284`); the progressive reader does not
(`pngread.c:222-223` says so; there is no call in `pngpread.c`).

### 4.4 Adam7

The pass tables (`pngrutil.c:28-35`, duplicated at `pngpread.c:37-44`): start column
{0,4,0,2,0,1,0}, column step {8,8,4,4,2,2,1}, start row {0,0,4,0,2,0,1}, row step
{8,8,8,4,4,2,2}, the pattern of `png-3.md §8.1`. Without `png_set_interlace_handling` the
application receives the reduced images, pass after pass, each `num_rows` rows of `iwidth`
pixels, empty passes skipped (`png_read_finish_row`, `pngrutil.c:4361-4409`). With it
(`PNG_INTERLACE`):

- Sequential: `num_rows` is the image height in every pass; `png_read_row` is called `height`
  times per pass and, for rows that are not in the pass, only combines `dsp_row` (when given)
  and returns (`pngread.c:361-440`). Rows in the pass are filtered, transformed, widened by
  `png_do_read_interlace` (each pixel repeated `png_pass_inc[pass]` times, passes 0-5;
  `pngrutil.c:3718-3959`) and merged with `png_combine_row`: into `row` only the pixels of this
  pass ("sparkle", `display` 0), into `dsp_row` the replicated block ("blocky", `display` 1)
  (`pngread.c:497-509`). The caller's rows must therefore hold the previous passes' pixels.
  `png_read_image` does all `7 * height` calls.
- Progressive: `row_fn` is called once per output row per pass; for rows the pass does not
  contain, `new_row` is `NULL` (`png_push_process_row`, `pngpread.c:654-828`). The application
  merges with `png_progressive_combine_row`. Narrow images skip passes 1, 3 and 5 when the
  width is below 5, 3 and 2 (`pngpread.c:854-857`).

`png_combine_row` (`pngrutil.c:3235-3716`) copies `row_buf + 1` into the destination at the
transformed pixel depth, preserving the bits after the last pixel of a partial last byte
(`pngrutil.c:3266-3285`, `pngrutil.c:3713-3715`).

### 4.5 Transforms, in the order applied

`png_do_read_transformations` (`pngrtran.c:4880-5177`) applies, to `row_buf + 1` and the local
`png_row_info`, in this order (each only when its flag is set and its `PNG_READ_*_SUPPORTED`
is defined):

1. `PNG_EXPAND`: palette to RGB/RGBA (`png_do_expand_palette`), grey < 8 bits to 8 bits and,
   with `PNG_EXPAND_tRNS`, `tRNS` to alpha (`png_do_expand`) (`pngrtran.c:4910-4942`);
2. `PNG_STRIP_ALPHA` without `PNG_COMPOSE` (`pngrtran.c:4944-4951`);
3. `PNG_RGB_TO_GRAY`: on a non-grey pixel, `png_warning` or `png_error("png_do_rgb_to_gray
   found nongray pixel")` depending on the error action (`pngrtran.c:4953-4972`);
4. `PNG_GRAY_TO_RGB` if the background is not grey (`pngrtran.c:5005-5012`);
5. `PNG_COMPOSE` (`png_do_compose`, `pngrtran.c:5014-5018`);
6. `PNG_GAMMA`, unless RGB-to-grey or compose with alpha already did it, never for palette
   images (corrected in the palette instead) (`pngrtran.c:5020-5040`);
7. `PNG_STRIP_ALPHA` with `PNG_COMPOSE` (`pngrtran.c:5042-5049`);
8. `PNG_ENCODE_ALPHA` (`pngrtran.c:5051-5055`);
9. `PNG_SCALE_16_TO_8` (`pngrtran.c:5057-5060`), 10. `PNG_16_TO_8` (`pngrtran.c:5062-5069`);
11. `PNG_QUANTIZE` (`pngrtran.c:5071-5075`), 12. `PNG_EXPAND_16` (`pngrtran.c:5077-5085`);
13. `PNG_GRAY_TO_RGB` if the background is grey (`pngrtran.c:5087-5092`);
14. `PNG_INVERT_MONO`, 15. `PNG_INVERT_ALPHA`, 16. `PNG_SHIFT`, 17. `PNG_PACK`
    (`pngrtran.c:5094-5113`);
18. the palette-index check (section 4.6, `pngrtran.c:5115-5120`);
19. `PNG_BGR`, 20. `PNG_PACKSWAP`, 21. `PNG_FILLER`, 22. `PNG_SWAP_ALPHA`, 23. `PNG_SWAP_BYTES`
    (`pngrtran.c:5122-5148`);
24. the user transform, last; the row's `bit_depth` and `channels` then become
    `png_ptr->user_transform_depth` / `user_transform_channels` where those are non-zero
    (`pngrtran.c:5150-5176`).

It first fails with `png_error("NULL row buffer")` and, if a transform setter was used but rows
were not initialised, `png_error("Uninitialized row")` (`pngrtran.c:4885-4908`). The comment at
`pngrtran.c:1466-1488` lists the same order. `png_read_transform_info` (`pngrtran.c:2069-2283`)
and `png_read_start_row` (`pngrutil.c:4444-4590`) compute the resulting format and the maximum
pixel depth separately; the source warns that all three must agree (`pngrutil.c:4446-4455`).
After transforms, the sequential reader widens interlaced rows (section 4.4) and copies them out.

### 4.6 Out-of-range palette indexes

With `PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED`, `num_palette_max` starts at 0 (the struct is
zeroed), so the check is on by default; `png_set_check_for_invalid_index(png_ptr, 0)` sets it to
-1 (off) (`pngset.c:1955-1965`). Each palette row records the largest index
(`png_do_check_palette_indexes`, called at `pngrtran.c:5115-5120`), and `png_read_end` reports
`png_benign_error("Read palette index exceeding num_palette")` (`pngread.c:695-700`), a warning
by default. The pixels themselves: `png_set_PLTE` allocates 256 zeroed entries, so an index
beyond the palette expands to black (`png-3.md §13.1` requires opaque black; with a short `tRNS`
the missing alpha values are 255, `pngset.c:1203-1210`).

## 5. Limits

| Limit | Default | Where enforced | Effect |
|---|---|---|---|
| chunk length <= `PNG_UINT_31_MAX` (0x7fffffff, `png.h:647`) | fixed | `png_read_chunk_header` via `png_get_uint_31` (`pngrutil.c:197`) | `png_error("PNG unsigned integer out of range")` |
| width, height <= 2^31-1 | fixed | `png_get_uint_31` in `png_handle_IHDR` (`pngrutil.c:924-925`) | `png_error`, same message |
| `user_width_max`, `user_height_max` | 1000000 each (`png.c:276-277`) | `png_check_IHDR` (`png.c:2012-2041`) | warning, then `png_error("Invalid IHDR data")`; set with `png_set_user_limits` |
| row size | `(PNG_SIZE_MAX - 49) / 8 - 1` pixels | `png_check_IHDR` (`png.c:1990-2009`); `png_read_start_row` (`pngrutil.c:4653-4654`) | `png_error("Row has too many bytes to allocate in memory")` |
| `user_chunk_malloc_max` (what `png_chunk_max` returns, `pngpriv.h:1125-1126`) | 8000000 (`png.c:283-284`); `png_set_chunk_malloc_max(png_ptr, 0)` means `PNG_SIZE_MAX` (`pngset.c:1897-1920`) | table `Limit` check (`pngrutil.c:3178-3187`); `png_read_buffer` (`pngrutil.c:380`), i.e. `tEXt`, `iTXt`, `pCAL`, `sCAL`, `sPLT`, `eXIf` buffers; `png_decompress_chunk` total output (`pngrutil.c:699-708`); ICC profile length (`png.c:1606-1608`); unknown chunks (`pngrutil.c:2723-2731`); `IDAT` read pieces (`pngrutil.c:4215-4216`) | the chunk is dropped with a benign error (`"out of memory"`, `"length exceeds libpng limit"`, `"insufficient memory"` from zlib, `"unknown chunk exceeds memory limits"`, `"profile too long"`) |
| `user_chunk_cache_max` | 1000 (`png.c:279-281`); 0 = no limit | `tEXt`, `zTXt`, `iTXt`, `sPLT` handlers decrement it (`pngrutil.c:2394-2410` and the like); stored unknown chunks (`pngrutil.c:2916-2943`) | one shared counter for the whole stream: at most 998 such chunks are kept (the one that brings the count to 1 fails with `"no space in chunk cache"`, benign, or the `sPLT` warning), later ones are silently skipped |
| `IDAT_read_size` | 8192 (`pngread.c:58`) | `png_read_IDAT_data` (`pngrutil.c:4213-4219`) | read granularity only; changed by `png_set_compression_buffer_size` (`pngset.c:1810`) |
| palette length | 256 entries, `2^bit_depth` for palette images | `png_handle_PLTE` (`pngrutil.c:1008`, `pngrutil.c:1033-1041`) | longer than 256: `"invalid"`; longer than `2^bit_depth`: truncated |
| keyword length | 1-79 | `iCCP`, `zTXt`, `iTXt` handlers only | `"bad keyword"`; `tEXt` and `sPLT` names unchecked |
| deflate window | 32768 (CINFO <= 7) | `png_zlib_inflate` (`pngrutil.c:535-539`) | `"invalid window size (libpng)"` |
| progressive save buffer | `PNG_SIZE_MAX` | `png_push_save_buffer` (`pngpread.c:358-373`) | a whole non-`IDAT` chunk is buffered before its handler runs, so `user_chunk_malloc_max` does not bound this buffer; `png_error("Potential overflow of save_buffer")` / `"Insufficient memory for save_buffer"` |
| `png_read_png` image height | `PNG_UINT_32_MAX / sizeof(png_bytep)` | `pngread.c:882-883` | `png_error("Image is too high to process with png_read_png()")` |
| simplified API row stride / buffer | width * channels <= 0x7fffffff; buffer <= 2^32-1 bytes | `png_image_finish_read` (`pngread.c:4107-4144`) | 0 return, `"row_stride too large"`, `"image too large"` |
| `PNG_MAX_MALLOC_64K` systems | rows <= 64 KiB | `pngrutil.c:4603-4606`, `pngrutil.c:4648-4651` | not in this build |

`user_width_max` and friends exist only with `PNG_SET_USER_LIMITS_SUPPORTED`; without it the
compile-time `PNG_USER_*` values apply (`png.c:2011-2016`, `pngpriv.h:1128-1129`).

## 6. Public functions

Each entry gives the prototype as `png.h` declares it (through `PNG_EXPORT`), where it is
declared and defined, and the rest. All take a `png_struct` created by
`png_create_read_struct*` unless stated; passing a write struct is not checked and is
undefined. "Returns after error" never applies to `png_error`: it longjmps. A `NULL` `png_ptr`
makes every function here return immediately unless stated otherwise.

### 6.1 Creating and destroying

#### `png_create_read_struct`

```c
png_structp png_create_read_struct(png_const_charp user_png_ver, png_voidp error_ptr,
    png_error_ptr error_fn, png_error_ptr warn_fn);
```

Declared `png.h:943`, defined `pngread.c:24-35`. Same as `png_create_read_struct_2` with
`NULL` memory functions.

#### `png_create_read_struct_2`

```c
png_structp png_create_read_struct_2(png_const_charp user_png_ver, png_voidp error_ptr,
    png_error_ptr error_fn, png_error_ptr warn_fn, png_voidp mem_ptr,
    png_malloc_ptr malloc_fn, png_free_ptr free_fn);
```

Declared `png.h:997` (under `PNG_USER_MEM_SUPPORTED`), defined `pngread.c:40-80`.

- `user_png_ver`: the application's `PNG_LIBPNG_VER_STRING`; must match the library's
  through the second `.` ("1.6."), else `png_warning("Application built with libpng-<v> but
  running with 1.6.59")` and `NULL` (`png_user_version_check`, `png.c:206-253`). `error_ptr`,
  `error_fn`, `warn_fn`: error handling (`NULL` functions: libpng's defaults, which print to
  stderr and longjmp). `mem_ptr`, `malloc_fn`, `free_fn`: allocator, used for every later
  allocation of this struct (`NULL`: `malloc`/`free`). Pointers are kept, not copied; they must
  stay valid until `png_destroy_read_struct`.
- Returns the new struct, or `NULL` on version mismatch or allocation failure
  (`png_create_png_struct`, `png.c:259-361`). Does not longjmp to the caller.
- Postconditions: struct zeroed except: `mode = PNG_IS_READ_STRUCT`;
  `IDAT_read_size = PNG_IDAT_READ_SIZE` (with `PNG_SEQUENTIAL_READ_SUPPORTED`);
  `flags` has `PNG_FLAG_BENIGN_ERRORS_WARN` and, in release builds, `PNG_FLAG_APP_WARNINGS_WARN`
  (`pngread.c:52-70`); the user limits are their defaults (section 5); `read_data_fn` is
  `png_default_read_data` with `io_ptr` `NULL` (`png_set_read_fn(png_ptr, NULL, NULL)`,
  `pngread.c:76`), so `png_init_io` or `png_set_read_fn` must follow before reading.
- Removed by: `PNG_READ_SUPPORTED`; the `_2` variant by `PNG_USER_MEM_SUPPORTED` too.

#### `png_destroy_read_struct`

```c
void png_destroy_read_struct(png_structpp png_ptr_ptr, png_infopp info_ptr_ptr,
    png_infopp end_info_ptr_ptr);
```

Declared `png.h:1480`, defined `pngread.c:831-855`. Frees `*end_info_ptr_ptr` and
`*info_ptr_ptr` (each may be `NULL` or point to `NULL`) with `png_destroy_info_struct` and sets
them to `NULL`; sets `*png_ptr_ptr` to `NULL`; frees every reader buffer (row buffers,
`read_buffer`, gamma tables, quantize tables, `png_ptr->palette`, `png_ptr->trans_alpha`,
`save_buffer`, the unknown-chunk cache and list) and calls `inflateEnd`
(`png_read_destroy`, `pngread.c:760-828`); then frees the struct with the user's `free_fn`
(`png_destroy_png_struct`). No errors. Does nothing if `png_ptr_ptr` or `*png_ptr_ptr` is
`NULL`.

### 6.2 Input

#### `png_set_read_fn`

```c
void png_set_read_fn(png_structrp png_ptr, png_voidp io_ptr, png_rw_ptr read_data_fn);
```

Declared `png.h:1664`, defined `pngrio.c:85-118`. Sets `io_ptr` (any pointer, owned by the
application, `NULL` allowed) and `read_data_fn`; a `NULL` function means
`png_default_read_data` (`fread` on `io_ptr` as a `FILE *`) with `PNG_STDIO_SUPPORTED`, else
stays `NULL` and the first read fails with `png_error("Call to NULL read function")`
(`pngrio.c:38-39`). If a write function was set, clears it with
`png_warning("Can't set both read_data_fn and write_data_fn in the same structure")`; clears
`output_flush_fn`. The callback receives `(png_ptr, data, length)` and must fill exactly
`length` bytes or call `png_error`; libpng asks for the signature, each header, CRC and data
piece separately (8, 8, 4, ... bytes). `png_set_progressive_read_fn` replaces it.

#### `png_set_read_status_fn`

```c
void png_set_read_status_fn(png_structrp png_ptr, png_read_status_ptr read_row_fn);
```

Declared `png.h:1672`, defined `pngread.c:857-864`. Sets `read_row_fn`, called by
`png_read_row` after every row it decodes, with the row number of the next row and the pass
(`pngread.c:522-523`). With interlace handling, the calls for rows that are not in the
current pass return early (`pngread.c:361-440`) and do not call it. `NULL` disables it.
Sequential reader only.

#### `png_set_crc_action`

```c
void png_set_crc_action(png_structrp png_ptr, int crit_action, int ancil_action);
```

Declared `png.h:1489`, defined `pngrtran.c:40-106`. Sets the CRC flags of section 3.2. Values
`PNG_CRC_DEFAULT` 0, `ERROR_QUIT` 1, `WARN_DISCARD` 2, `WARN_USE` 3, `QUIET_USE` 4,
`NO_CHANGE` 5 (`png.h:1501-1506`). For `crit_action`: `WARN_USE` sets
`PNG_FLAG_CRC_CRITICAL_USE`; `QUIET_USE` sets `USE|IGNORE`; `WARN_DISCARD` warns
`"Can't discard critical data on CRC error"` and acts as the default; anything else clears both.
For `ancil_action`: `WARN_USE` sets `PNG_FLAG_CRC_ANCILLARY_USE` (which by itself changes
nothing, section 3.2); `QUIET_USE` sets `USE|NOWARN`; `ERROR_QUIT` sets `NOWARN`; anything else
clears both. Callable at any time; it does not affect the zlib Adler-32 check (section 8).
Removed by `PNG_READ_SUPPORTED` only.

### 6.3 Sequential reader

All of this section is removed by `PNG_SEQUENTIAL_READ_SUPPORTED` except
`png_read_update_info` (which only needs `PNG_READ_SUPPORTED`).

#### `png_read_info`

```c
void png_read_info(png_structrp png_ptr, png_inforp info_ptr);
```

Declared `png.h:1053`, defined `pngread.c:92-167`.

- `info_ptr`: from `png_create_info_struct(png_ptr)`; returns at once if `NULL`.
- Reads the remaining signature bytes (`png_read_sig`) and all chunks before the first `IDAT`
  as described in sections 2 and 3, storing them in `info_ptr` and `png_ptr`. Returns with the
  first `IDAT`'s header consumed, `idat_size` its length, `PNG_HAVE_IDAT` set.
- Errors: signature (`"Not a PNG file"`, `"PNG file corrupted by ASCII conversion"`), every
  chunk error of section 3, `"Missing IHDR before IDAT"`, `"Missing PLTE before IDAT"`, read
  errors from `read_data_fn`; a stream with no `IDAT` reads on to its end and fails there
  (`IEND` before `IDAT` is `"IEND: out of place"`).
- I/O through `read_data_fn`; allocations through `malloc_fn` for chunk data.

#### `png_read_update_info`

```c
void png_read_update_info(png_structrp png_ptr, png_inforp info_ptr);
```

Declared `png.h:1427`, defined `pngread.c:171-194`. If rows are not initialised: runs
`png_read_start_row` (sets `PNG_FLAG_ROW_INIT`, allocates row buffers, claims zlib) and, with
`PNG_READ_TRANSFORMS_SUPPORTED`, `png_read_transform_info`, which rewrites `info_ptr`'s
`color_type`, `bit_depth`, `channels`, `pixel_depth`, `rowbytes` (and palette, `num_trans`,
background) to describe the transformed rows and caches `rowbytes` in `png_ptr->info_rowbytes`
(`pngrtran.c:2262-2277`). Otherwise `png_app_error("png_read_update_info/png_start_read_image:
duplicate call")`, an error by default. Must come after `png_read_info` (or in `info_fn`) and
after all transform setters. `info_ptr` is not checked for `NULL` when transforms are compiled
in. Errors: those of `png_read_start_row` and `png_init_read_transformations` (section 7) and
`png_error("Palette is NULL in indexed image")` (`pngrtran.c:2103-2104`).

#### `png_start_read_image`

```c
void png_start_read_image(png_structrp png_ptr);
```

Declared `png.h:1423`, defined `pngread.c:202-217`. `png_read_update_info` without updating
`info_ptr`; the same duplicate-call `png_app_error`. Optional: the first `png_read_row` does
it. Used by the progressive reader's `info_fn`.

#### `png_read_row`

```c
void png_read_row(png_structrp png_ptr, png_bytep row, png_bytep display_row);
```

Declared `png.h:1439`, defined `pngread.c:287-524`.

- `row`, `display_row`: application buffers of at least the transformed `rowbytes`
  (`png_get_rowbytes` after `png_read_update_info`), either may be `NULL`. Without interlace
  handling both receive the same row. With it, `row` gets this pass's pixels merged in place
  and `display_row` the blocky expansion (section 4.4); both must keep their contents between
  passes.
- Reads one row (or, interlaced with `PNG_INTERLACE`, one of the `height` rows of the current
  pass): initialises rows if needed, inflates, unfilters, undoes intrapixel differencing,
  transforms, widens, combines, then `png_read_finish_row` advances `row_number` / `pass` and,
  after the last row of the image, calls `png_read_finish_IDAT`. Then `read_row_fn`.
- Errors: `"Invalid attempt to read row data"`, `"Not enough image data"`, zlib errors as
  `png_chunk_error`, `"bad adaptive filter value"`, the row-size errors of section 4.2,
  `png_combine_row`'s internal errors, transform errors. Under `PNG_WARNINGS_SUPPORTED`, on the
  first row, warnings for write-only transforms set but compiled out of the reader
  (`pngread.c:312-352`, none in this build).

#### `png_read_rows`

```c
void png_read_rows(png_structrp png_ptr, png_bytepp row, png_bytepp display_row,
    png_uint_32 num_rows);
```

Declared `png.h:1432`, defined `pngread.c:552-591`. Calls `png_read_row` `num_rows` times with
successive `row[i]` and `display_row[i]`; either array may be `NULL` (then `NULL` is passed for
it); if both are `NULL` nothing is read.

#### `png_read_image`

```c
void png_read_image(png_structrp png_ptr, png_bytepp image);
```

Declared `png.h:1445`, defined `pngread.c:607-665`. `image`: `height` row pointers, each to a
buffer of the transformed `rowbytes`. Turns on interlace handling (`png_set_interlace_handling`)
and initialises rows if not yet done; if rows were initialised without it for an interlaced
image, warns `"Interlace handling should be turned on when using png_read_image"` and repairs
`num_rows` (`pngread.c:626-645`). Then reads `passes * height` rows (7 passes if interlaced).
Without `PNG_READ_INTERLACING_SUPPORTED` an interlaced image is
`png_error("Cannot read interlaced image -- interlace handler disabled")`. Does not read the
end: call `png_read_end`.

#### `png_read_end`

```c
void png_read_end(png_structrp png_ptr, png_inforp info_ptr);
```

Declared `png.h:1471`, defined `pngread.c:673-757`.

- `info_ptr`: where to store chunks after the image (often a second "end info" struct; the same
  `info_ptr` is fine); `NULL` means skip their data (only `IHDR` and `IEND` are still
  handled, `pngread.c:721-722`).
- Finishes the `IDAT` stream (`png_read_finish_IDAT`) unless `IDAT` is marked as an unknown
  chunk; reports invalid palette indexes (section 4.6); reads chunks until `PNG_HAVE_IEND`, with
  `PNG_HAVE_CHUNK_AFTER_IDAT | PNG_AFTER_IDAT` set for every non-`IDAT` chunk. `IDAT` chunks
  here are skipped (CRC still checked). Because `png_read_finish_IDAT` always marks the stream
  ended, the benign error `"..Too many IDATs found"` fires only for an `IDAT` after some other
  chunk (`".Too many IDATs found"` when `IDAT` is handled as unknown); `IDAT` chunks directly
  after the image data, of any length, pass silently (`pngread.c:724-752`).
- Errors: every chunk error of section 3 (e.g. a second `IHDR`, a `PLTE` in a palette image,
  `IEND` CRC handled as ancillary), and the end of input before `IEND` through `read_data_fn`.
  May be called after a partial read of the rows (the remaining `IDAT` data is drained without
  decoding).

#### `png_read_png`

```c
void png_read_png(png_structrp png_ptr, png_inforp info_ptr, int transforms,
    png_voidp params);
```

Declared `png.h:2557`, defined `pngread.c:869-1071`; also needs `PNG_INFO_IMAGE_SUPPORTED`.
`png_read_info`, then the transforms selected by `transforms` (`PNG_TRANSFORM_*` bits: scale
16, strip 16, strip alpha, packing, packswap, expand, invert mono, shift (only if `sBIT` was
read), BGR, swap alpha, swap endian, invert alpha, grey to RGB, expand 16; a bit whose transform
is compiled out is `png_app_error("PNG_TRANSFORM_<X> not supported")`), interlace handling,
`png_read_update_info`, allocation of `info_ptr->row_pointers` (`height` rows of
`info_ptr->rowbytes`, freed later by `png_free_data` / `png_destroy_*` through
`PNG_FREE_ROWS`) unless the application supplied them with `png_set_rows`,
`png_read_image`, `PNG_INFO_IDAT` in `info_ptr->valid`, and `png_read_end(png_ptr, info_ptr)`.
`params` is unused. Errors: those of the functions it calls and
`"Image is too high to process with png_read_png()"`.

### 6.4 Progressive reader

Removed by `PNG_PROGRESSIVE_READ_SUPPORTED`.

#### `png_set_progressive_read_fn`

```c
void png_set_progressive_read_fn(png_structrp png_ptr, png_voidp progressive_ptr,
    png_progressive_info_ptr info_fn, png_progressive_row_ptr row_fn,
    png_progressive_end_ptr end_fn);
```

Declared `png.h:1760`, defined `pngpread.c:922-935`. Stores the three callbacks (any may be
`NULL`) and calls `png_set_read_fn(png_ptr, progressive_ptr, png_push_fill_buffer)`, so
`progressive_ptr` becomes `io_ptr` (retrieve it with `png_get_progressive_ptr`).
`info_fn(png_ptr, info_ptr)`: at the first `IDAT`, must call `png_start_read_image` or
`png_read_update_info`; `row_fn(png_ptr, new_row, row_number, pass)`: `new_row` points into
libpng's row buffer, valid only during the call; `end_fn(png_ptr, info_ptr)`: after `IEND`.

#### `png_get_progressive_ptr`

```c
png_voidp png_get_progressive_ptr(png_const_structrp png_ptr);
```

Declared `png.h:1766`, defined `pngpread.c:937-944`. Returns `io_ptr` (`NULL` for a `NULL`
`png_ptr`).

#### `png_process_data`

```c
void png_process_data(png_structrp png_ptr, png_inforp info_ptr, png_bytep buffer,
    size_t buffer_size);
```

Declared `png.h:1770`, defined `pngpread.c:49-62`. `buffer`: the next `buffer_size` bytes of the
datastream, read only during the call (unconsumed bytes are copied to `save_buffer`).
Returns at once if `png_ptr` or `info_ptr` is `NULL`. Runs `png_process_some_data` until the
buffered byte count is 0, calling the callbacks synchronously. Errors: everything in sections 1-4
for the progressive reader, by `png_error`, longjmping out of `png_process_data`; after an
error the struct cannot be resumed. Data after `IEND` is discarded.

#### `png_process_data_pause`

```c
size_t png_process_data_pause(png_structrp, int save);
```

Declared `png.h:1781`, defined `pngpread.c:64-89`. For use from a callback to stop
`png_process_data`. `save` non-zero: unprocessed bytes of the current buffer are copied into
`save_buffer` (`png_push_save_buffer`) and 0 is returned. `save` 0: the buffered count is set
to 0 and the number of bytes of the application's buffer not yet consumed is returned; the
application must pass them again. Returns 0 for a `NULL` `png_ptr`.

#### `png_process_data_skip`

```c
png_uint_32 png_process_data_skip(png_structrp);
```

Declared `png.h:1790`, defined `pngpread.c:91-102`. Not implemented: calls
`png_app_warning("png_process_data_skip is not implemented in any current version of libpng")`
(a warning by default) and returns 0. It does not check `png_ptr` for `NULL` before that call,
which dereferences it (`pngerror.c:338-341`).

#### `png_progressive_combine_row`

```c
void png_progressive_combine_row(png_const_structrp png_ptr, png_bytep old_row,
    png_const_bytep new_row);
```

Declared `png.h:1798`, defined `pngpread.c:906-919` (needs `PNG_READ_INTERLACING_SUPPORTED`).
`new_row` is only a flag: if non-`NULL`, `png_combine_row(png_ptr, old_row, 1)` copies the
current row buffer into `old_row` in "blocky" mode; `NULL` (rows not in this pass) does
nothing. Call only from `row_fn` with its `new_row`. Errors: `png_combine_row`'s.

### 6.5 Simplified API

Removed by `PNG_SIMPLIFIED_READ_SUPPORTED`; the `_file` and `_stdio` variants also by
`PNG_STDIO_SUPPORTED`. All return 1 on success, 0 on failure with the reason in
`image->message` and `PNG_IMAGE_ERROR` in `image->warning_or_error`; on failure the internal
state is freed and `image->opaque` is `NULL`. They never longjmp to the caller. `image` must
have `version == PNG_IMAGE_VERSION` (1) and `opaque == NULL`; a `NULL` `image` returns 0.

#### `png_image_begin_read_from_file`

```c
int png_image_begin_read_from_file(png_imagep image, const char *file_name);
```

Declared `png.h:3227`, defined `pngread.c:1368-1404`. Opens `file_name` with `fopen(..., "rb")`
(failure: `strerror(errno)` as the message); the file is owned and closed by
`png_image_free`. Then as `png_image_begin_read_from_stdio`. Messages:
`"png_image_begin_read_from_file: invalid argument"` (`NULL` name), `"...: incorrect
PNG_IMAGE_VERSION"`.

#### `png_image_begin_read_from_stdio`

```c
int png_image_begin_read_from_stdio(png_imagep image, FILE *file);
```

Declared `png.h:3233`, defined `pngread.c:1338-1366`. `file`: open for binary reading, owned by
the caller, must stay open until `png_image_finish_read` or `png_image_free`. Creates the
internal read struct (`png_image_read_init`, `pngread.c:1129-1175`: zeroes `*image` except
`version`; messages `"png_image_read: out of memory"`, `"png_image_read: opaque pointer not
NULL"`), sets `io_ptr` to `file`, and runs `png_read_info` with benign errors as warnings. Fills
`image->width`, `height`, `format` (colour, alpha if alpha channel or `tRNS`, linear if 16-bit,
colour-map if palette), `flags` (`PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB` for a colour image
whose chromaticities differ from sRGB's when a `cICP` or `mDCV` chunk was seen, or when there
was no `sRGB` chunk and a `cHRM` chunk was seen, `pngread.c:1250-1305`), `colormap_entries`
(`2^bit_depth` for grey, the palette size for palette images, else 256, capped at 256,
`pngread.c:1310-1332`). Messages: `"png_image_begin_read_from_stdio:
invalid argument"`, `"...: incorrect PNG_IMAGE_VERSION"`, or any reader error.

#### `png_image_begin_read_from_memory`

```c
int png_image_begin_read_from_memory(png_imagep image, png_const_voidp memory, size_t size);
```

Declared `png.h:3238`, defined `pngread.c:1437-1469`. `memory`, `size > 0`: the whole PNG,
owned by the caller and read in place until `png_image_finish_read`; reading past `size` is
`png_error("read beyond end of data")` (`png_image_memory_read`, `pngread.c:1407-1435`).
Otherwise as the stdio variant; messages `"png_image_begin_read_from_memory: invalid argument"`
(`NULL` memory or size 0), `"...: incorrect PNG_IMAGE_VERSION"`.

#### `png_image_finish_read`

```c
int png_image_finish_read(png_imagep image, png_const_colorp background, void *buffer,
    png_int_32 row_stride, void *colormap);
```

Declared `png.h:3242`, defined `pngread.c:4089-4204`.

- `image`: after a successful `png_image_begin_read_*`; the application may change
  `image->format` (and for colour-map formats `colormap_entries`) first. `buffer`: at least
  `PNG_IMAGE_BUFFER_SIZE(*image, row_stride)` bytes, owned by the caller. `row_stride`: in
  components, 0 for the minimum, negative for bottom-up; its absolute value must be at least
  `width * channels`. `background`: the colour to composite on when the requested format drops
  the alpha channel; it may be `NULL`, and what is then used depends on the format (not traced
  here; uncertain). `colormap`: required for
  `PNG_FORMAT_FLAG_COLORMAP` formats, `colormap_entries` entries of the colour-map format.
- Sets the transforms the format needs (expansion, alpha mode, gamma, stripping alpha, BGR,
  swapping, 16-to-8 ...), calls `png_read_update_info` and reads every row; then frees the
  image (`pngread.c:4175`); the error returns free it too (`png_image_error`, `png.c:4033-4041`).
  It does **not** call `png_read_end`.
- Messages (`pngread.c:4093-4201`): `"png_image_finish_read: damaged PNG_IMAGE_VERSION"`,
  `"...: row_stride too large"` (`width * channels` above 0x7fffffff), `"...: invalid
  argument"` (no `opaque`, `NULL` buffer, stride smaller than `width * channels`), `"...: image
  too large"` (`height * component size * |row_stride|` above 0xffffffff),
  `"png_image_finish_read[color-map]: no color-map"`, internal errors such as
  `"png_read_image: unsupported transformation"` (`pngread.c:3926-3927`), and any reader
  error.

### 6.6 Transform setters

All in `pngrtran.c`, removed by `PNG_READ_TRANSFORMS_SUPPORTED` and their own
`PNG_READ_<X>_SUPPORTED`; the `double` variants also by `PNG_FLOATING_POINT_SUPPORTED`. Unless
said otherwise they first call `png_rtran_ok(png_ptr, 0)` (`pngrtran.c:114-136`): a `NULL`
`png_ptr` returns; after `PNG_FLAG_ROW_INIT` they fail with
`png_app_error("invalid after png_start_read_image or png_read_update_info")` (an error by
default; if made a warning, the call is ignored); else they set `PNG_FLAG_DETECT_UNINITIALIZED`.
They only set `transformations` bits and parameters; the work happens per row (section 4.5)
and in `png_init_read_transformations`. None allocates except `png_set_quantize`.

#### `png_set_expand`, `png_set_palette_to_rgb`, `png_set_tRNS_to_alpha`, `png_set_expand_gray_1_2_4_to_8`

```c
void png_set_expand(png_structrp png_ptr);
void png_set_palette_to_rgb(png_structrp png_ptr);
void png_set_tRNS_to_alpha(png_structrp png_ptr);
void png_set_expand_gray_1_2_4_to_8(png_structrp png_ptr);
```

Declared `png.h:1084-1090`, defined `pngrtran.c:948-1011` (`PNG_READ_EXPAND_SUPPORTED`). The
first three set `PNG_EXPAND | PNG_EXPAND_tRNS` (identical); `png_set_expand_gray_1_2_4_to_8`
sets only `PNG_EXPAND` (sample depth, no `tRNS` to alpha). Effect: palette to RGB(A), grey < 8
to 8 bits, `tRNS` to an alpha channel.

#### `png_set_expand_16`

```c
void png_set_expand_16(png_structrp png_ptr);
```

Declared `png.h:1098`, defined `pngrtran.c:1018-1027` (`PNG_READ_EXPAND_16_SUPPORTED`). Sets
`PNG_EXPAND_16 | PNG_EXPAND | PNG_EXPAND_tRNS`: samples below 16 bits become 16 bits.

#### `png_set_gray_to_rgb`

```c
void png_set_gray_to_rgb(png_structrp png_ptr);
```

Declared `png.h:1110`, defined `pngrtran.c:1031-1042`. Calls
`png_set_expand_gray_1_2_4_to_8` and sets `PNG_GRAY_TO_RGB`.

#### `png_set_rgb_to_gray`, `png_set_rgb_to_gray_fixed`

```c
void png_set_rgb_to_gray(png_structrp png_ptr, int error_action, double red, double green);
void png_set_rgb_to_gray_fixed(png_structrp png_ptr, int error_action,
    png_fixed_point red, png_fixed_point green);
```

Declared `png.h:1121`, `png.h:1124`; defined `pngrtran.c:1118-1125`, `pngrtran.c:1046-1111`
(`PNG_READ_RGB_TO_GRAY_SUPPORTED`). Needs `PNG_HAVE_IHDR` (`png_rtran_ok(png_ptr, 1)`: else
`png_app_error("invalid before the PNG header has been read")`). `error_action`:
`PNG_ERROR_ACTION_NONE` 1, `_WARN` 2, `_ERROR` 3 (`png.h:1116-1118`), what to do with a
non-grey pixel; other values `png_error("invalid error action to rgb_to_gray")`. Palette images
also get `PNG_EXPAND`. `red`, `green`: coefficients (fixed: times 100000); if both >= 0 and
their sum <= 1.0 they are stored as 15-bit values in `rgb_to_gray_red_coeff` /
`rgb_to_gray_green_coeff`; if both >= 0 but the sum is larger,
`png_app_warning("ignoring out of range rgb_to_gray coefficients")`; with a negative value
nothing is stored and `png_init_read_transformations` later picks the coefficients itself
(`png_set_rgb_coefficients`, called at `pngrtran.c:1530`; not traced further). The
`double` variant converts with `png_fixed`, which fails with `png_error("fixed point overflow in
rgb to gray red coefficient")` (or green) outside the `png_fixed_point` range.

#### `png_set_strip_alpha`

```c
void png_set_strip_alpha(png_structrp png_ptr);
```

Declared `png.h:1272`, defined `pngrtran.c:214-223`. Sets `PNG_STRIP_ALPHA`; without compose it
also discards `tRNS` (`num_trans = 0`) when rows are initialised (`pngrtran.c:1490-1512`).

#### `png_set_scale_16`, `png_set_strip_16`

```c
void png_set_scale_16(png_structrp png_ptr);
void png_set_strip_16(png_structrp png_ptr);
```

Declared `png.h:1367`, `png.h:1374`; defined `pngrtran.c:187-196`, `pngrtran.c:201-210`. Set
`PNG_SCALE_16_TO_8` (accurate rounding) / `PNG_16_TO_8` (drop the low byte). If both are set,
scaling happens first and stripping then finds 8-bit data.

#### `png_set_background`, `png_set_background_fixed`

```c
void png_set_background(png_structrp png_ptr, png_const_color_16p background_color,
    int background_gamma_code, int need_expand, double background_gamma);
void png_set_background_fixed(png_structrp png_ptr, png_const_color_16p background_color,
    int background_gamma_code, int need_expand, png_fixed_point background_gamma);
```

Declared `png.h:1349`, `png.h:1353`; defined `pngrtran.c:171-178`, `pngrtran.c:141-168`
(`PNG_READ_BACKGROUND_SUPPORTED`). `background_color`: copied (`NULL`: the call is ignored).
`background_gamma_code`: `PNG_BACKGROUND_GAMMA_SCREEN` 1, `_FILE` 2, `_UNIQUE` 3; `_UNKNOWN` 0
gives `png_warning("Application must supply a known background gamma")` and the call is ignored;
other values fail later with `png_error("invalid background gamma type")` (`pngrtran.c:1885-1886`).
`need_expand`: the colour is in the file's colour space (sets `PNG_BACKGROUND_EXPAND`). Sets
`PNG_COMPOSE | PNG_STRIP_ALPHA`, clears `PNG_ENCODE_ALPHA` and `PNG_FLAG_OPTIMIZE_ALPHA`.
The `double` variant converts with `png_fixed` (`"fixed point overflow in png_set_background"`).

#### `png_set_alpha_mode`, `png_set_alpha_mode_fixed`

```c
void png_set_alpha_mode(png_structrp png_ptr, int mode, double output_gamma);
void png_set_alpha_mode_fixed(png_structrp png_ptr, int mode, png_fixed_point output_gamma);
```

Declared `png.h:1179`, `png.h:1181`; defined `pngrtran.c:460-465`, `pngrtran.c:360-457`
(`PNG_READ_ALPHA_MODE_SUPPORTED`). `output_gamma`: `PNG_DEFAULT_sRGB` (-1) or `PNG_GAMMA_MAC_18`
(-2), or their reciprocals, select 2.2 / 1.51724 (`translate_gamma_flags`,
`pngrtran.c:278-305`); otherwise a gamma times 100000 (the `double` variant multiplies values in
(0, 128) by 100000 and rounds; outside the `png_fixed_point` range:
`png_error("fixed point overflow in gamma value")`, `pngrtran.c:307-328`). Outside
[1000, 10000000] (`PNG_LIB_GAMMA_MIN`, `PNG_LIB_GAMMA_MAX`, `pngpriv.h:1012-1013`):
`png_app_error("gamma out of supported range")` and the call is ignored (`pngrtran.c:331-356`).
Sets `default_gamma` to the reciprocal if not yet set. `mode`: `PNG_ALPHA_PNG` 0,
`PNG_ALPHA_ASSOCIATED` 1 (output linear), `PNG_ALPHA_OPTIMIZED` 2, `PNG_ALPHA_BROKEN` 3
(`png.h:1172-1177`); other values `png_error("invalid alpha mode")`. Sets `screen_gamma`; modes
1-3 set `PNG_COMPOSE` with a black background and fail with `png_error("conflicting calls to
set alpha mode and background")` if `PNG_COMPOSE` was already set (`pngrtran.c:443-456`).

#### `png_set_gamma`, `png_set_gamma_fixed`

```c
void png_set_gamma(png_structrp png_ptr, double screen_gamma, double override_file_gamma);
void png_set_gamma_fixed(png_structrp png_ptr, png_fixed_point screen_gamma,
    png_fixed_point override_file_gamma);
```

Declared `png.h:1405`, `png.h:1408`; defined `pngrtran.c:934-939`, `pngrtran.c:892-931`
(`PNG_READ_GAMMA_SUPPORTED`). Both values go through `translate_gamma_flags`; a value <= 0 is
`png_app_error("invalid file gamma in png_set_gamma")` / `"invalid screen gamma in
png_set_gamma"` (an error by default); a value outside [1000, 10000000] is
`png_app_warning("gamma out of supported range")` and the call is ignored. Stores
`file_gamma` and `screen_gamma`. `file_gamma` then overrides the file's chunks: the effective
file gamma is `png_resolve_file_gamma` (section 7).

#### `png_set_quantize`

```c
void png_set_quantize(png_structrp png_ptr, png_colorp palette, int num_palette,
    int maximum_colors, png_const_uint_16p histogram, int full_quantize);
```

Declared `png.h:1382`, defined `pngrtran.c:488-888` (`PNG_READ_QUANTIZE_SUPPORTED`). `palette`
(`NULL`: ignored), `num_palette` entries, read during the call and modified in place when
reduced; `maximum_colors`: target count; `histogram` (may be `NULL`): used to drop the least
used colours; `full_quantize`: build an RGB lookup cube (`PNG_QUANTIZE_*_BITS` = 5, a 32768-byte
table) for RGB input. Sets `PNG_QUANTIZE`; allocates `quantize_index` (256 bytes),
`palette_lookup`, and an owned copy of the palette in `png_ptr->palette` if none exists, with
`png_malloc`/`png_calloc` (`png_error` on out of memory). Callable more than once.

#### `png_set_read_user_transform_fn`

```c
void png_set_read_user_transform_fn(png_structrp png_ptr,
    png_user_transform_ptr read_user_transform_fn);
```

Declared `png.h:1689`, defined `pngrtran.c:1132-1142` (`PNG_READ_USER_TRANSFORM_SUPPORTED`).
Sets `PNG_USER_TRANSFORM` and the callback, called last for every row as
`fn(png_ptr, row_info, row_buf + 1)`. Unlike the other setters it neither checks
`png_rtran_ok` nor `png_ptr` for `NULL`: it dereferences `png_ptr`.

### 6.7 Integer readers

#### `png_get_uint_32`, `png_get_uint_16`, `png_get_int_32`

```c
png_uint_32 png_get_uint_32(png_const_bytep buf);
png_uint_16 png_get_uint_16(png_const_bytep buf);
png_int_32 png_get_int_32(png_const_bytep buf);
```

Declared `png.h:2785-2790`, defined `pngrutil.c:62-72`, `pngrutil.c:97-110`, `pngrutil.c:79-94`
(`PNG_READ_INT_FUNCTIONS_SUPPORTED`). Big-endian decode of 4 / 2 / 4 bytes at `buf` (not
checked for `NULL`); no errors. `png_get_int_32` decodes two's complement and returns 0 for
0x80000000, which has no positive counterpart. In the default build
`PNG_DEFAULT_READ_MACROS` is 1 (`pngconf.h:74-78`), so `png.h` replaces calls by the macros
`PNG_get_uint_32` and friends (`png.h:2817-2847`), which compute the same values; the exported
functions remain for callers that define `PNG_NO_USE_READ_MACROS`.

#### `png_get_uint_31`

```c
png_uint_32 png_get_uint_31(png_const_structrp png_ptr, png_const_bytep buf);
```

Declared `png.h:2793`, defined `pngrutil.c:40-49` (only `PNG_READ_SUPPORTED`). As
`png_get_uint_32`, then `png_error("PNG unsigned integer out of range")` above
`PNG_UINT_31_MAX`.

## 7. Exported internals

These are defined without `static` in the reader files and declared in `pngpriv.h`, but are
**not part of the public API**: `png.h` does not declare them, applications cannot include
`pngpriv.h`, and they may change in any release. They are listed because they are the
reader's structure and the oracle mirrors them. Signatures are as `pngpriv.h` declares them
(`PNG_INTERNAL_FUNCTION`).

#### `png_read_data`

`void png_read_data(png_structrp png_ptr, png_bytep data, size_t length);`, `pngpriv.h:1247`,
`pngrio.c:30-40`. Calls `read_data_fn(png_ptr, data, length)`;
`png_error("Call to NULL read function")` if none.

#### `png_default_read_data`

`void png_default_read_data(png_structp png_ptr, png_bytep data, size_t length);`,
`pngpriv.h:1204`, `pngrio.c:48-63` (`PNG_STDIO_SUPPORTED`). The default `read_data_fn`:
`fread` from `io_ptr` as `FILE *`; a short read is `png_error("Read Error")`.

#### `png_read_sig`

`void png_read_sig(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1237`,
`pngrutil.c:115-145`. Nothing if `sig_bytes >= 8`; else reads the remaining `8 - sig_bytes`
bytes into `info_ptr->signature` in one I/O call, sets `sig_bytes = 8`, compares with
`png_sig_cmp`: mismatch in the first 4 bytes (when fewer than 4 were pre-checked) is
`png_error("Not a PNG file")`, otherwise `png_error("PNG file corrupted by ASCII conversion")`;
sets `PNG_HAVE_PNG_SIGNATURE` if fewer than 3 bytes were pre-checked (`png-3.md §5.2`).

#### `png_read_chunk_header`

`png_uint_32 png_read_chunk_header(png_structrp png_ptr);`, `pngpriv.h:1242`,
`pngrutil.c:182-222`. Section 3.3. Sets `chunk_name`, resets the CRC and feeds it the type,
sets `io_state` (`PNG_IO_STATE_SUPPORTED`), returns the length.

#### `png_crc_read`

`void png_crc_read(png_structrp png_ptr, png_bytep buf, png_uint_32 length);`,
`pngpriv.h:1252`, `pngrutil.c:225-233`. Reads `length` bytes and adds them to the CRC. Nothing
for a `NULL` `png_ptr`.

#### `png_crc_finish`

`int png_crc_finish(png_structrp png_ptr, png_uint_32 skip);`, `pngpriv.h:1257`,
`pngrutil.c:359-363`. Section 3.2: skips `skip` bytes (in `PNG_INFLATE_BUF_SIZE` pieces,
CRC'd), checks the CRC; returns 1 after a reported (non-fatal) mismatch, else 0.

#### `png_handle_chunk`

`png_handle_result_code png_handle_chunk(png_structrp png_ptr, png_inforp info_ptr,
png_uint_32 length);`, `pngpriv.h:1803`, `pngrutil.c:3115-3226`. Section 3.1. Returns
`handled_error` 0, `handled_discarded` 1, `handled_saved` 2 or `handled_ok` 3
(`pngpriv.h:1788-1791`); records the chunk in `png_ptr->chunks` for results >= 2.

#### `png_handle_unknown`

`png_handle_result_code png_handle_unknown(png_structrp png_ptr, png_inforp info_ptr,
png_uint_32 length, int keep);`, `pngpriv.h:1794`, `pngrutil.c:2769-2969`. Section 3.6.
Returns `handled_discarded`, `handled_saved` or `handled_ok`.

#### `png_zlib_inflate`

`int png_zlib_inflate(png_structrp png_ptr, int flush);`, `pngpriv.h:1726`,
`pngrutil.c:530-545` (only when `ZLIB_VERNUM >= 0x1240`, i.e. zlib 1.2.4 or later). `inflate`
with the CINFO check of section 4.1 on the first byte after a claim; returns zlib's code.

#### `png_read_IDAT_data`

`void png_read_IDAT_data(png_structrp png_ptr, png_bytep output, png_alloc_size_t
avail_out);`, `pngpriv.h:1699`, `pngrutil.c:4180-4315` (`PNG_SEQUENTIAL_READ_SUPPORTED`).
Inflates exactly `avail_out` bytes into `output` (section 4.1), or, with `output` `NULL`,
drains the stream ("checking" mode, errors benign). Allocates `read_buffer`
(`png_chunk_error("out of memory")`).

#### `png_read_finish_IDAT`

`void png_read_finish_IDAT(png_structrp png_ptr);`, `pngpriv.h:1707`, `pngrutil.c:4317-4359`.
If the stream has not ended, drains it with `png_read_IDAT_data(png_ptr, NULL, 0)` and marks
it ended; releases the zlib stream and finishes the current `IDAT` (skipping its remaining
bytes and checking its CRC).

#### `png_read_finish_row`

`void png_read_finish_row(png_structrp png_ptr);`, `pngpriv.h:1714`, `pngrutil.c:4361-4409`.
Advances `row_number`, at the end of a pass moves to the next non-empty pass (recomputing
`iwidth`, `num_rows`, zeroing `prev_row`), and after the last row calls
`png_read_finish_IDAT`.

#### `png_read_start_row`

`void png_read_start_row(png_structrp png_ptr);`, `pngpriv.h:1721`, `pngrutil.c:4412-4688`.
Runs `png_init_read_transformations`; sets `num_rows`, `iwidth`; computes
`maximum_pixel_depth` from the transforms (`pngrutil.c:4444-4590`); (re)allocates
`big_row_buf` (zeroed if interlaced) and `big_prev_row` with `png_malloc`/`png_calloc`
(`png_error` on failure); errors `"Row has too many bytes to allocate in memory"`; frees
`read_buffer`; claims zlib for `IDAT` (`png_error(zstream.msg)` on failure); sets
`PNG_FLAG_ROW_INIT`.

#### `png_read_filter_row`

`void png_read_filter_row(png_structrp pp, png_row_infop row_info, png_bytep row,
png_const_bytep prev_row, int filter);`, `pngpriv.h:1523`, `pngrutil.c:4162-4177`. Section 4.3.
`row` and `prev_row` exclude the filter byte; values outside 1-4 do nothing.

#### `png_combine_row`

`void png_combine_row(png_const_structrp png_ptr, png_bytep row, int display);`,
`pngpriv.h:1494`, `pngrutil.c:3235-3716`. Section 4.4. `display`: 0 sparkle, 1 blocky (full
copy on passes 0, 2, 4), -1 or no interlace handling: full copy. Errors
`png_error("internal row logic error")` (no row transformed yet),
`"internal row size calculation error"` (pixel depth disagrees with `info_rowbytes`),
`"internal row width error"`.

#### `png_do_read_interlace`

`void png_do_read_interlace(png_row_infop row_info, png_bytep row, int pass, png_uint_32
transformations);`, `pngpriv.h:1505`, `pngrutil.c:3718-3959`
(`PNG_READ_INTERLACING_SUPPORTED`). Widens the pass row in place to `width *
png_pass_inc[pass]` pixels, honouring `PNG_PACKSWAP` for 1/2/4-bit pixels; updates
`row_info->width` and `rowbytes`. No errors; `NULL` arguments do nothing.

#### `png_init_read_transformations`

`void png_init_read_transformations(png_structrp png_ptr);`, `pngpriv.h:1833`,
`pngrtran.c:1424-2063`. Called once by `png_read_start_row`. Resolves gamma
(`png_init_gamma_values`, `pngrtran.c:1387-1420`: sets `PNG_GAMMA` when file and screen gamma
are not reciprocal within `PNG_GAMMA_THRESHOLD_FIXED`), resolves interactions between
transforms (strip alpha cancels `tRNS` expansion, `pngrtran.c:1490-1512`; grey backgrounds,
`pngrtran.c:1528-1576`), applies gamma/background to the palette for palette images, builds the
gamma tables (`png_build_gamma_table`, `pngrtran.c:1685`). Warnings: `"libpng does not support
gamma+background+rgb_to_gray"` (`pngrtran.c:1696-1698`). Errors: `"invalid background gamma
type"`, out of memory from the table builders.

#### `png_read_transform_info`

`void png_read_transform_info(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1736`,
`pngrtran.c:2069-2283`. Updates `info_ptr` to the transformed format (section 6.3,
`png_read_update_info`).

#### `png_do_read_transformations`

`void png_do_read_transformations(png_structrp png_ptr, png_row_infop row_info);`,
`pngpriv.h:1822`, `pngrtran.c:4880-5177`. Section 4.5.

#### `png_resolve_file_gamma`

`png_fixed_point png_resolve_file_gamma(png_const_structrp png_ptr);`, `pngpriv.h:2232`,
`pngrtran.c:1351-1385` (`PNG_READ_GAMMA_SUPPORTED`). The file gamma in force: `file_gamma`
(from `png_set_gamma`) if non-zero, else `chunk_gamma` (from `sRGB`, else `gAMA`; `cICP` and
`iCCP` do not set it), else `default_gamma` (from `png_set_alpha_mode`), else the reciprocal
of `screen_gamma`, else 0 (no gamma handling). Also used by the simplified API
(`pngread.c:1533`). `png-3.md §13.13` describes decoder gamma handling.

#### `png_process_some_data`

`void png_process_some_data(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1875`,
`pngpread.c:107-139`. One step of the progressive state machine by `process_mode`; in any other
mode (done) discards the buffer.

#### `png_push_read_sig`

`void png_push_read_sig(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1842`,
`pngpread.c:147-178`. Copies up to the missing signature bytes from the buffer and checks the
bytes received so far with the same two errors as `png_read_sig`; moves to chunk mode after 8
bytes. Does not set `PNG_HAVE_PNG_SIGNATURE`.

#### `png_push_read_chunk`

`void png_push_read_chunk(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1839`,
`pngpread.c:180-288`. Reads a header when 8 bytes are buffered, then waits until the whole
chunk plus CRC is buffered and dispatches as in section 3.1; for `IDAT`, checks `IHDR`/`PLTE`,
switches to `IDAT` mode, and on the first `IDAT` calls `info_fn` and points zlib's output at
`row_buf`. Errors include `"Invalid IHDR length"`.

#### `png_push_read_IDAT`

`void png_push_read_IDAT(png_structrp png_ptr);`, `pngpriv.h:1854`, `pngpread.c:403-494`.
Reads continuation `IDAT` headers (length via `png_get_uint_31`; a non-`IDAT` chunk returns to
chunk mode, `png_error("Not enough compressed data")` if the stream has not ended), feeds the
buffered `IDAT` bytes through the CRC and `png_process_IDAT_data`, and at the end of each chunk
checks the CRC and sets `PNG_AFTER_IDAT`.

#### `png_process_IDAT_data`

`void png_process_IDAT_data(png_structrp png_ptr, png_bytep buffer, size_t buffer_length);`,
`pngpriv.h:1857`, `pngpread.c:496-606`. Inflates `buffer` (`png_error("No IDAT data (internal
error)")` if empty or `NULL`) with the error handling of section 1.4, calling
`png_push_process_row` for each complete row.

#### `png_push_process_row`

`void png_push_process_row(png_structrp png_ptr);`, `pngpriv.h:1860`, `pngpread.c:608-836`.
Unfilters (`"bad adaptive filter value"`), transforms only if some transform is set, checks the
pixel depth, widens interlaced rows and calls `row_fn` the required number of times (section
4.4).

#### `png_read_push_finish_row`

`void png_read_push_finish_row(png_structrp png_ptr);`, `pngpriv.h:1878`, `pngpread.c:838-881`.
The progressive `png_read_finish_row`, without the `IDAT` finishing; skips passes 1/3/5 for
narrow images.

#### `png_push_fill_buffer`

`void png_push_fill_buffer(png_structp png_ptr, png_bytep buffer, size_t length);`,
`pngpriv.h:1209`, `pngpread.c:290-331`. The progressive `read_data_fn`: copies from
`save_buffer` first, then the current input buffer, decrementing the counts; never errors and
never blocks (callers check `buffer_size` first).

#### `png_push_save_buffer`

`void png_push_save_buffer(png_structrp png_ptr);`, `pngpriv.h:1848`, `pngpread.c:333-391`.
Moves unconsumed saved bytes to the front, grows `save_buffer` (`png_malloc_warn`) and appends
the rest of the current input buffer; sets `buffer_size` to 0 so `png_process_data` returns.
Errors: `"Potential overflow of save_buffer"`, `"Insufficient memory for save_buffer"`,
`"save_buffer error"`.

#### `png_push_restore_buffer`

`void png_push_restore_buffer(png_structrp png_ptr, png_bytep buffer, size_t
buffer_length);`, `pngpriv.h:1851`, `pngpread.c:393-401`. Installs the application's buffer as
the current input.

#### `png_push_have_info`, `png_push_have_row`, `png_push_have_end`

`void png_push_have_info(png_structrp png_ptr, png_inforp info_ptr);`,
`void png_push_have_row(png_structrp png_ptr, png_bytep row);`,
`void png_push_have_end(png_structrp png_ptr, png_inforp info_ptr);`, `pngpriv.h:1863-1869`,
`pngpread.c:883-903`. Call `info_fn`, `row_fn(png_ptr, row, row_number, pass)` and `end_fn`
when they are not `NULL`.

## 8. Discrepancies and departures

Between documentation and code (the code is what is described above):

1. `png.h:1504` and `libpng-manual.txt` (lines 483-489) describe `PNG_CRC_WARN_USE` as
   "warn/use data" for ancillary chunks; the ancillary handlers drop the chunk whenever
   `png_crc_finish` returns 1 (e.g. `pngrutil.c:1118-1119`), so only `PNG_CRC_QUIET_USE` uses
   the data (section 3.2). The same manual list gives `PNG_CRC_DEFAULT` for ancillary chunks as
   "error/quit"; `png.h:1501` and the code (section 3.2) make it warn/discard.
2. The manual (lines 472-473) says `png_set_crc_action` also governs Adler-32 errors in `IDAT` "since
   1.6.26"; `png_set_crc_action` (`pngrtran.c:40-106`) touches only the CRC flags, and the only
   Adler-32 switch is the `PNG_IGNORE_ADLER32` option under the undefined
   `PNG_DISABLE_ADLER32_CHECK_SUPPORTED` (`pngrutil.c:503-507`).
3. The manual (lines 679-689) says the chunk-cache limit of 1000 applies separately to
   `info_ptr` and `end_info_ptr` and that 0x7fffffff means unlimited; the code keeps one counter
   in `png_struct` for the whole stream, keeps at most 998 chunks with the default, and treats 0
   as unlimited (section 5).
4. `png_process_data_skip` is declared as an API (`png.h:1790`) but only warns and returns 0.
5. The handlers' comments give the gamma precedence as `cICP`, then `iCCP`, `sRGB`, `gAMA`
   (`pngrutil.c:1316-1319`), but `cICP` never sets `chunk_gamma` or the chromaticities: both are
   TODO (`pngrutil.c:1905-1920`). In this release a `cICP` chunk only stops `sRGB` from
   overriding a gamma that is already set.

Departures from `png-3.md` (behaviour a model of libpng's reader has to reproduce; section 1.4
says which reader where it matters):

1. Lower-case third chunk-type letter is fatal (section 3.3; `png-3.md §13.5`).
2. `PLTE` longer than the bit depth allows is truncated, not rejected; empty `PLTE` is fatal
   for every colour type (section 3.4; `png-3.md §11.2.2`, `png-3.md §13.1`).
3. `tRNS` grey/RGB samples are not masked to the bit depth (`png-3.md §11.3.1.1`).
4. `cHRM` values with the top bit set are accepted as negative (`png-3.md §11.3.2.1`).
5. A `cICP` chunk with non-zero matrix coefficients gets a warning and is left unmarked in
   `info_ptr->valid`, but still counts as seen (section 3.5; `png-3.md §11.3.2.6`).
6. `tEXt` keywords are not length- or character-checked; `iCCP`/`zTXt`/`iTXt` keywords only
   for length (`png-3.md §11.3.3.1`, `png-3.md §11.3.2.3`).
7. `sPLT` depth other than 8 is read as 16 (`png-3.md §11.3.4.4`).
8. Unknown ancillary chunks before `IHDR` are accepted (`png-3.md §11.2.1` requires `IHDR`
   first); a non-consecutive `IDAT` is a benign error (`png-3.md §11.2.3`).
9. The progressive reader accepts image data that ends before the last row and treats a
   corrupt deflate stream as a warning (section 1.4); the simplified API never reads past the
   image data.
10. An unknown critical chunk is accepted when the application keeps it or its callback claims
    it (section 3.6; `png-3.md §13.1`).

Uncertain (not verified by running the code): the behaviour of `png_read_row` called more often
than the image has rows; whether a second `png_read_info` call is harmless; what
`png_image_finish_read` does with a `NULL` `background` in every format; the exact number of
`row_fn` calls for very small interlaced images (the special cases of `pngpread.c:663-828`).
