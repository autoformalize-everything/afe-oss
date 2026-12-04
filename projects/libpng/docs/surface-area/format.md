# The PNG datastream as libpng reads it

Written by the task `libpng/surface-area/format`. Source: libpng 1.6.59 (`upstream/`,
commit `cd952f4`); standard: `standard/png-3.md` (W3C Third Edition). This part names no API for
its own sake: it is the bridge from the standard to the C code, for the tasks that write the
spec, the decoder, the quirks and the libpng mirror. Every claim about the code carries a
`file.c:LINE` citation to the line where the value is computed or the check is made.

## 0. Conventions

### 0.1 Which reader, which build

Three readers consume a datastream; the text says which one a behaviour belongs to.

- **[seq]**: the sequential reader: `png_read_info` (`pngread.c:93-164`), `png_read_row`
  (`pngread.c:288-520`), `png_read_end` (`pngread.c:674-757`). Needs `PNG_SEQUENTIAL_READ_SUPPORTED`.
- **[prog]**: the progressive reader: `png_process_data` (`pngpread.c:50-60`) and the
  `png_push_*` functions it drives. Needs `PNG_PROGRESSIVE_READ_SUPPORTED`.
- **[simple]**: the simplified API (`png_image_begin_read_from_*`, `png_image_finish_read`). It
  is [seq] underneath: `png_image_read_header` calls `png_read_info` (`pngread.c:1287`) and the
  finishing functions call `png_read_row` (e.g. `pngread.c:3125`). It never calls `png_read_end`
  (the only calls are `pngread.c:1068`, in `png_read_png`, which the simplified API does not
  use), so [simple] never reads a chunk after the last IDAT and never looks for IEND.

"[all]", or no label, means all three. Build configuration: the default one, that is
`scripts/pnglibconf.h.prebuilt` (the file `docs/README.md` says the inventory is generated
with); it is in a subdirectory, so it cannot be cited as `file.c:LINE`. It defines, among others,
`PNG_READ_SUPPORTED`, `PNG_SEQUENTIAL_READ_SUPPORTED`, `PNG_PROGRESSIVE_READ_SUPPORTED`,
`PNG_READ_<chunk>_SUPPORTED` for every chunk below, `PNG_READ_UNKNOWN_CHUNKS_SUPPORTED`,
`PNG_HANDLE_AS_UNKNOWN_SUPPORTED`, `PNG_SET_USER_LIMITS_SUPPORTED`, `PNG_USER_LIMITS_SUPPORTED`,
`PNG_BENIGN_READ_ERRORS_SUPPORTED`, `PNG_MNG_FEATURES_SUPPORTED`,
`PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED`, `PNG_ERROR_TEXT_SUPPORTED`,
`PNG_WARNINGS_SUPPORTED`, `PNG_SET_OPTION_SUPPORTED`, and the numbers `PNG_USER_WIDTH_MAX` =
`PNG_USER_HEIGHT_MAX` = 1000000, `PNG_USER_CHUNK_MALLOC_MAX` = 8000000,
`PNG_USER_CHUNK_CACHE_MAX` = 1000, `PNG_ZBUF_SIZE` = 8192, `PNG_IDAT_READ_SIZE` =
`PNG_ZBUF_SIZE`, `PNG_INFLATE_BUF_SIZE` = 1024. It does **not** define
`PNG_DISABLE_ADLER32_CHECK_SUPPORTED`, so the Adler-32 of the zlib stream is always checked
(`pngrutil.c:503-506` is compiled out). `PNG_RELEASE_BUILD` is true for this release
(`png.h:298-310`: build type `PNG_LIBPNG_BUILD_STABLE` (4) is at least `PNG_LIBPNG_BUILD_RC` (3)).
Turning a chunk off (`PNG_READ_gAMA_SUPPORTED` undefined, say) makes its handler `NULL`
(`pngrutil.c:1143` for gAMA) and the chunk is then handled as an unknown chunk (section 5.0).
The zlib behaviour below is that of zlib 1.2.4 or later (`ZLIB_VERNUM >= 0x1240`,
`pngrutil.c:455-487`), the one libpng is built with; what zlib itself checks (the two-byte
header, the Adler-32) is zlib's, not libpng's, and marked as such.

### 0.2 Kinds of failure

Every check below ends in one of these; the words are used exactly.

- **fatal**: `png_error` or `png_chunk_error`: control leaves libpng by the application's error
  function (`longjmp` by default); the reader cannot be used again. `png_chunk_error` prefixes the
  message with the chunk type and `": "` (`pngerror.c:380-421`, `pngerror.c:425-438`); a type
  byte that is not a letter is written `[xx]` in hex; the message is cut to
  `PNG_MAX_ERROR_TEXT` = 196 bytes (`pngerror.c:364`, `pngerror.c:415`).
- **benign**: `png_chunk_benign_error` / `png_benign_error`. A *warning* when the flag
  `PNG_FLAG_BENIGN_ERRORS_WARN` is set, else fatal (`pngerror.c:460-472`, `pngerror.c:308-330`).
  Read structures set the flag when created (`pngread.c:60-62`); `png_image_read_header` sets it
  again explicitly (`pngread.c:1285`); `png_set_benign_errors(png_ptr, 0)` clears it. **Unless the
  text says otherwise a benign error is a warning in the default configuration, and then reading
  goes on and the chunk is dropped** (it is not recorded as seen, `pngrutil.c:3219-3223`). The
  manual agrees (`libpng-manual.txt:4316`).
- **warning**: `png_warning` / `png_chunk_warning`: never stops anything.
- **png_chunk_report** (used by the `png_set_*` storage functions): with error level
  `PNG_CHUNK_WRITE_ERROR` (1) *on a read struct this is only a warning* (`pngerror.c:490-496`,
  `pngpriv.h:2053-2055`): the value is not stored, but the handler still returns `handled_ok`,
  so the chunk counts as seen.

The handlers return a `png_handle_result_code`: `handled_ok`, `handled_error`,
`handled_discarded`, `handled_saved`; only results at least `handled_saved` (that is `handled_ok`
and `handled_saved`) mark the chunk as seen (`pngrutil.c:3219-3223`).

### 0.3 Mode bits and the chunk table

`png_ptr->mode` records what has been read: `PNG_HAVE_IHDR` 0x01 and `PNG_HAVE_PLTE` 0x02
(`png.h:642-643`), `PNG_HAVE_IDAT` 0x04 (`pngpriv.h:642`), `PNG_AFTER_IDAT` 0x08 (`png.h:644`),
`PNG_HAVE_IEND` 0x10 (`pngpriv.h:644`). `PNG_HAVE_PLTE` is set only by a PLTE chunk that was
accepted (`pngrutil.c:1060-1063`). The per-chunk rules live in one table, `read_chunks`
(`pngrutil.c:3022-3101`): handler, maximum and minimum data length, the mode bits the chunk must
precede (`pos_before`) and follow (`pos_after`), and whether it may repeat. It is applied by
`png_handle_chunk` (`pngrutil.c:3116-3228`), section 2.

## 1. Signature, chunk layout, chunk names

Standard: `png-3.md §5.2` (signature `89 50 4E 47 0D 0A 1A 0A`), `png-3.md §5.3` (length, type,
data, CRC; length at most 2^31-1), `png-3.md §5.4` (naming), `png-3.md §5.5` (CRC), `png-3.md §13.5`
(decoders and unknown/reserved-bit chunk types).

### 1.1 The signature: `png_read_sig`, `png_push_read_sig`

`png_read_sig` (`pngrutil.c:116-145`) is called by `png_read_info` (`pngread.c:105`) and
therefore only by [seq] and [simple].

- If `png_ptr->sig_bytes >= 8` it returns at once (`pngrutil.c:121-122`): the application said, by
  `png_set_sig_bytes`, that it has already consumed and checked the signature, and libpng checks
  nothing.
- Otherwise it reads the remaining `8 - sig_bytes` bytes in a single `png_read_data` call
  (`pngrutil.c:132`) and compares them with `png_sig_cmp` (`pngrutil.c:135`; `png_sig_cmp` is
  `png.c:80-98`: returns 0 on equal; a `start` above 7 or a count below 1 compares nothing and
  returns -1).
- On a mismatch: fatal "Not a PNG file" if fewer than 4 bytes had been checked before and the
  first 4 bytes (those still unchecked among them) differ from the signature
  (`pngrutil.c:137-141`), else fatal "PNG file corrupted by ASCII conversion". Both are
  `png_error`, with no chunk prefix. The choice of message is exact here: the second
  `png_sig_cmp` is reached only when `num_checked < 4`, and then `num_to_check = 8 - num_checked
  >= 5` (`pngrutil.c:124-125`), so `num_to_check - 4` is `4 - num_checked >= 1`, does not wrap, and
  the call compares bytes `num_checked..3` (`pngrutil.c:137-138`).
- `PNG_HAVE_PNG_SIGNATURE` (0x1000) is set only when `sig_bytes` was below 3 on entry, that is
  when libpng itself read at least 6 of the 8 bytes, bytes `sig_bytes..7`
  (`pngrutil.c:143-144`). With `png_set_sig_bytes` of 3 or more (the manual's own example does
  this, `libpng-manual.txt:455`, `libpng-manual.txt:2830`) the flag stays clear. It matters only
  for MNG filter method 64 (section 3.1).

`png_push_read_sig` (`pngpread.c:148-181`) does the same on whatever the application has
supplied so far (it takes what is buffered, `pngpread.c:153-156`, so the signature may arrive in
pieces), with the same two messages (`pngpread.c:165-169`). It switches to chunk mode when 8
bytes have been seen (`pngpread.c:172-176`). **[prog] never sets `PNG_HAVE_PNG_SIGNATURE`**
(grep: the only assignment on a read struct is `pngrutil.c:144`).

Unlike `png_read_sig`, the message choice in `png_push_read_sig` is **not exact**, because
`num_to_check` is cut to `buffer_size` (`pngpread.c:153-156`) and so can be smaller than
`8 - num_checked`. When the first `png_sig_cmp` fails and `num_checked < 4` the second compare
counts `n - 4` bytes from `num_checked` (`n` = bytes supplied, `size_t`; `pngpread.c:165-167`):
for `n > 4` it covers only bytes `num_checked..num_checked+n-5` (so a mismatch in the bytes after
these but before byte 4 is reported as "PNG file corrupted by ASCII conversion"); for `n == 4`
the count is 0 and `png_sig_cmp` returns -1 (`png.c:87-88`), so the message is always "Not a PNG
file"; for `n < 4` the subtraction wraps, `png_sig_cmp` clamps the count to `8 - start`
(`png.c:84-95`) and also compares signature bytes that have not arrived, which are 0 in a fresh
info struct (`png.c:385`), so again "Not a PNG file". The outcome (an error) is the same; only the
message can differ from [seq]'s. Uncertain: derived by reading, not run.

### 1.2 The chunk header: `png_read_chunk_header`

`png_read_chunk_header` (`pngrutil.c:183-222`) reads 8 bytes in one `png_read_data` call
(`pngrutil.c:196`), sets `png_ptr->chunk_name` at once (`pngrutil.c:198`), resets the running
CRC and runs it over the 4 type bytes (`pngrutil.c:201-202`), and returns the length. Its
checks, in order:

1. **Length**: `png_get_uint_31` (`pngrutil.c:41-49`): a value above `PNG_UINT_31_MAX`
   (`png.h:647`) is fatal "PNG unsigned integer out of range" (`pngrutil.c:46`; `png_error`, so
   without a chunk prefix). Standard: the length shall not exceed 2^31-1 (`png-3.md §5.3`); same
   rule. The later test `buf[0] >= 0x80` with message "bad header (invalid length)"
   (`pngrutil.c:210-211`) is **unreachable**: a first length byte of 0x80 or more is exactly what
   `png_get_uint_31` has already rejected on line 197.
2. **Type**: `check_chunk_name` (`pngrutil.c:153-177`, static; there is no `png_check_chunk_name`
   in 1.6.59): the type is valid iff every byte is an ASCII letter (0x41-0x5A or 0x61-0x7A) **and
   the third byte (the reserved bit) is an upper-case letter**. It clears bit 5 of bytes 0, 1 and
   3 only (`pngrutil.c:161`), then tests that each byte is in 65-90 by subtraction
   (`pngrutil.c:162-176`). Failure: fatal "bad header (invalid type)" (`pngrutil.c:214-215`).
   Standard: bytes are letters (`png-3.md §5.3`) and the reserved bit is 0 in this edition
   (`png-3.md §5.4`), but a decoder "should not flag an error" if the reserved bit is 1 and should
   treat the chunk as unknown (`png-3.md §13.5`): this is departure 1.
3. There is **no per-type check of the length here**: lengths are checked per chunk type in
   `png_handle_chunk` (section 2.2; there is no `png_check_chunk_length` in 1.6.59).

The CRC is accumulated by `png_crc_read` (`pngrutil.c:226-233`) as the data is read. After the
data, `png_crc_finish` (`pngrutil.c:360-363`) / `png_crc_finish_critical` (`pngrutil.c:312-358`)
skip any unread data (still feeding the CRC), then `png_crc_error` (`pngrutil.c:239-299`) reads
the 4 CRC bytes in one call (`pngrutil.c:289`) and compares them (`pngrutil.c:293-294`); a
mismatch gives the action of the next paragraph. The CRC is therefore checked *after* the
handler has read the data, and a handler that reads before the check has its work thrown away
when the CRC fails.

**What a CRC mismatch does, by default** (flags all zero; `png_set_crc_action` can change it,
`pngrtran.c:41-104`): a **critical** chunk (the type's ancillary bit is 0, `PNG_CHUNK_ANCILLARY`,
`pngpriv.h:941`): fatal "CRC error" (`pngrutil.c:345-351`); an **ancillary** chunk: warning
"CRC error" and the handler returns `handled_error`: the chunk is dropped (`pngrutil.c:345-348`).
Two exceptions, where a critical chunk is "handled as ancillary" (warning only): PLTE in an image
that is not colour type 3, and IEND (`pngrutil.c:1049-1051`, `pngrutil.c:1076`,
`pngrutil.c:1101`). For PLTE the return value is ignored, so **the palette is stored even though
its CRC was wrong** (`pngrutil.c:1049-1063`). Manual discrepancy: `libpng-manual.txt:485` says
the default for ancillary chunks is "error/quit"; the code warns and discards: with neither
ancillary flag set, the condition at `pngrutil.c:345-347` selects `png_chunk_warning`
(`PNG_FLAG_CRC_ANCILLARY_NOWARN` is clear) and `png_crc_finish` returns 1. The comment inside
`png_crc_error` contradicts itself on this (`pngrutil.c:251-256`: "The default setting
where neither are set does the same thing [as NOWARN: png_chunk_error]", but lines 252-253 say
"else: png_chunk_warning on error ... This is the default"); the code at `pngrutil.c:345-352` is
what decides, and it warns. The manual also says `png_set_crc_action` governs the Adler-32
(`libpng-manual.txt:471-473`); no code does (the only Adler-32 switch is the one at
`pngrutil.c:503-506`, which tests `png_ptr->options`, not the CRC flags, and is compiled out here).

### 1.3 The I/O contract

Data is read with `png_read_data` (`pngrio.c:30-42`). The default stdio function raises fatal
"Read Error" when fewer bytes than asked come back (`pngrio.c:62`). So a datastream that ends
inside a header, a chunk, or a CRC is fatal [seq]/[simple]; a datastream that ends at a chunk
boundary is fatal as soon as libpng asks for the next header, which `png_read_end` does until IEND
(section 3.4). [prog] has no end-of-input: `png_process_data` simply returns when the supplied
data is used up (`pngpread.c:58-59`); a truncated stream produces no error, and no end callback.

## 2. Chunk ordering and the per-chunk rules

Standard: `png-3.md §5.6`, Table 7. (`png-3.md` has lost Table 7 in the conversion, the file
shows `[TABLE]`; the rows below are taken from the table in `standard/png-3.html`; the loss is reported in the
task result, not here.)

### 2.1 How the readers dispatch a chunk

**[seq] `png_read_info`** (`pngread.c:93-164`): reads the signature, then loops: header
(`pngread.c:107`), then:

- `IDAT`: `Missing IHDR before IDAT` fatal if no IHDR yet (`pngread.c:116-118`); `Missing PLTE
  before IDAT` fatal for colour type 3 without an accepted PLTE (`pngread.c:120-122`); "Too many
  IDATs found" benign if `PNG_AFTER_IDAT` is already set (`pngread.c:124-125`); sets
  `PNG_HAVE_IDAT` (`pngread.c:127`); records `idat_size = length` and **returns**
  (`pngread.c:158-161`): the IDAT data is read later by `png_read_row`.
- any other chunk after an IDAT: sets `PNG_HAVE_CHUNK_AFTER_IDAT | PNG_AFTER_IDAT`
  (`pngread.c:129-133`; unreachable in normal use since the function returns at the first IDAT).
- `IHDR` and `IEND`: `png_handle_chunk` (`pngread.c:136-140`).
- if `png_set_keep_unknown_chunks` has given the type a non-default handling
  (`PNG_HANDLE_AS_UNKNOWN_SUPPORTED`): `png_handle_unknown` (`pngread.c:143-155`); a PLTE handled
  this way still sets `PNG_HAVE_PLTE` (`pngread.c:148-149`).
- everything else: `png_handle_chunk` (`pngread.c:163-164`).

**[seq] `png_read_end`** (`pngread.c:674-757`): first finishes the IDAT data
(`png_read_finish_IDAT`, `pngread.c:690-692`, section 4.5); for colour type 3 reports "Read
palette index exceeding num_palette" as benign if an index at or above `num_palette` was seen
(`pngread.c:696-699`); then loops, reading headers, **until IEND has been handled**
(`pngread.c:756`). For every non-IDAT chunk it sets `PNG_HAVE_CHUNK_AFTER_IDAT | PNG_AFTER_IDAT`
(`pngread.c:709-713`); `IEND` and `IHDR` go to `png_handle_chunk` (`pngread.c:715-719`); with
`info_ptr == NULL` every other chunk, IDAT included, is only CRC-checked and skipped, with no
message (`pngread.c:721-722`). With `info_ptr != NULL`: a chunk type for which
`png_set_keep_unknown_chunks` set a non-default handling goes to `png_handle_unknown`
(`pngread.c:725-736`; an IDAT of that kind first gets the same test as below but with the message
".Too many IDATs found", one dot, `pngread.c:728-731`); an IDAT is never decoded here: it is
**benign** "..Too many IDATs found" (two dots; `png_benign_error`, so no chunk prefix) iff
`(length > 0 && !PNG_FLAG_ZSTREAM_ENDED) || PNG_HAVE_CHUNK_AFTER_IDAT` is set, and in every case its
data is then skipped by `png_crc_finish` (`pngread.c:738-751`). So an extra IDAT that follows
the ended stream with no non-IDAT chunk in between (`PNG_HAVE_CHUNK_AFTER_IDAT` clear, because the
flag is set at `pngread.c:709-713` only for non-IDAT chunks) is skipped **silently**, whatever its
length; one that has data while the zlib stream has not ended, or that follows a non-IDAT chunk, is
reported. Every other chunk goes to `png_handle_chunk` (`pngread.c:754`).

**[prog] `png_push_read_chunk`** (`pngpread.c:181-288`): waits for 8 bytes
(`pngpread.c:194-198`), reads the header with `png_read_chunk_header`, then:

- `IDAT`: sets `PNG_HAVE_CHUNK_AFTER_IDAT` if `PNG_AFTER_IDAT` is set (`pngpread.c:205-206`);
  fatal "Missing IHDR before IDAT" / "Missing PLTE before IDAT" (`pngpread.c:213-217`); switches to
  IDAT mode (`pngpread.c:219`); a zero-length IDAT after the first, with no other chunk in between,
  is skipped (`pngpread.c:221-224`); sets `PNG_HAVE_IDAT`; benign "Too many IDATs found" if
  `PNG_AFTER_IDAT` is set (`pngpread.c:227-229`).
- any other chunk after an IDAT: sets both flags (`pngpread.c:234-238`).
- `IHDR`: if the length is not 13, fatal "Invalid IHDR length" (`pngpread.c:241-243`), then
  `png_handle_chunk` (`pngpread.c:245-246`).
- `IEND`: `png_handle_chunk`, then the mode becomes `PNG_READ_DONE_MODE` and the end callback runs
  (`pngpread.c:249-255`); in that mode all further input is dropped (`pngpread.c:131-136`).
- the first IDAT of the image: the info callback runs (`png_push_have_info`, `pngpread.c:273`) and
  decompression starts.
- everything else: the generic handler, called at `pngpread.c:283-284`.

**Every non-IDAT chunk is buffered whole before it is handled**: `PNG_PUSH_SAVE_BUFFER_IF_FULL`
(`pngpread.c:27-30`) saves the input until `push_length + 4` bytes are available. There is no
`png_chunk_max` limit on this buffer (the limit applies later, inside the handlers), so a
declared length up to 2^31-1 makes [prog] buffer that much (uncertain: not run).

**[prog] chunk after the last IDAT**: `png_push_read_IDAT` (`pngpread.c:404-493`) reads the next
header itself (`pngpread.c:408-418`: 4 length bytes with `png_get_uint_31`, the type by
`PNG_CHUNK_FROM_STRING`), and if the type is not IDAT it goes back to chunk mode **with the header
already consumed and `PNG_HAVE_CHUNK_HEADER` set** (`pngpread.c:420-428`); `png_push_read_chunk`
then skips `png_read_chunk_header` (`pngpread.c:194`). So the first chunk after the IDATs is
**not** validated by `check_chunk_name` in [prog] (departure 2). It also errors fatally with "Not
enough compressed data" if the zlib stream has not ended at that point (`pngpread.c:422-426`).

### 2.2 `png_handle_chunk`: the table-driven check

`png_handle_chunk` (`pngrutil.c:3116-3228`), for chunk type `T`, in this order:

1. `T` unknown to libpng, or known but with a `NULL` handler (disabled in the build, or one of
   `IDAT`, `acTL`, `fcTL`, `fdAT`, `pngrutil.c:1089`, `pngrutil.c:2980-2982`): `png_handle_unknown`
   (`pngrutil.c:3132-3136`): **no position, duplicate or length checks at all** (section 5.0).
2. `T` is not IHDR and no IHDR has been read: fatal "missing IHDR" (`pngrutil.c:3142-3144`).
   **Chunk types that go through step 1 are exempt**: an unknown chunk, or `acTL`/`fcTL`/`fdAT`,
   may precede IHDR (departure 6).
3. Position: "out of place" if any `pos_before` bit is already set in `mode`, or not all
   `pos_after` bits are (`pngrutil.c:3147-3152`).
4. Duplicate: "duplicate" if the chunk may not repeat and its index is already recorded
   (`pngrutil.c:3157-3161`). The record is made only for chunks that were handled
   successfully (`pngrutil.c:3219-3223`): **a first chunk that was dropped as invalid does not
   block a second, valid one**; a repeated chunk is dropped, so the first valid copy wins.
5. Length: "too short" if `length < min_length` (`pngrutil.c:3163-3164`); then the maximum:
   `NoCheck` (0x801: no limit), `Limit` (0x802: at most `png_chunk_max`, else "length exceeds
   libpng limit", `pngrutil.c:3178-3187`), else "too long" if the length exceeds the number
   (`pngrutil.c:3189-3194`). `png_chunk_max` is `png_ptr->user_chunk_malloc_max`
   (`pngpriv.h:1126`), initialised to `PNG_USER_CHUNK_MALLOC_MAX` = 8000000 (`png.c:284`);
   `png_set_chunk_malloc_max` changes it.
6. Otherwise the handler runs (`pngrutil.c:3196-3200`, via `MeetsLimit`).

A failure in steps 3-5 sets `errmsg`; for a **critical** chunk it is fatal at once, without
skipping the data (`pngrutil.c:3209-3210`); for an **ancillary** chunk the data is skipped (CRC
still checked) and the error is benign (`pngrutil.c:3211-3217`).

### 2.3 The table

Columns: the standard's Table 7 (`png-3.md §5.6`); libpng's row of `read_chunks`
(`pngrutil.c:3022-3101`): max length, min length, must precede (`pos_before`), must follow
(`pos_after`), repeatable. `hCOL` is `PNG_HAVE_PLTE|PNG_HAVE_IDAT` (`pngrutil.c:3044`): the chunk
is "out of place" if a PLTE has been accepted *or* an IDAT seen. "DIFF" marks a place where the
two differ; the number is the departure in section 6.

| Chunk | Standard (Table 7) | libpng: max / min / before / after / repeat | |
|---|---|---|---|
| IHDR | first; once | 13 / 13 / IHDR / - / no (`pngrutil.c:3050`) | DIFF 6 (unknown chunks may precede it) |
| PLTE | before first IDAT; once; not for colour types 0, 4 | no limit / 0 / - / IHDR / yes (`pngrutil.c:3051`); the handler checks the rest, section 3.2 | DIFF 7, 8 |
| IDAT | consecutive; one or more | never dispatched through the table: `png_handle_IDAT` is `NULL` (`pngrutil.c:1089`); the readers handle it (section 4); the table row (`pngrutil.c:3055`) is unused | DIFF 9 |
| IEND | last; once | no limit / 0 / - / needs `PNG_AFTER_IDAT` / no (`pngrutil.c:3056`) | DIFF 10, 11 |
| acTL | before IDAT; once | table row `8 / 8 / IDAT / IHDR / no` (`pngrutil.c:3079`) but handler `NULL`: unknown chunk | DIFF 12 |
| fcTL | one before IDAT, others after | row `25 / 26 / - / IHDR / yes` (`pngrutil.c:3080`), a minimum above the maximum, never applied: handler `NULL` | DIFF 12 |
| fdAT | after IDAT; many | row `Limit / 4 / IDAT / IHDR / yes` (`pngrutil.c:3081`), handler `NULL` | DIFF 12 |
| cHRM | before PLTE and IDAT; once | 32 / 32 / hCOL / IHDR / no (`pngrutil.c:3059`) | |
| cICP | before PLTE and IDAT; once | 4 / 4 / hCOL / IHDR / no (`pngrutil.c:3064`) | |
| gAMA | before PLTE and IDAT; once | 4 / 4 / hCOL / IHDR / no (`pngrutil.c:3060`) | |
| iCCP | before PLTE and IDAT; once | no limit / 3+11=14 (`LKMin`, `pngrutil.c:3033`) / hCOL / IHDR / no (`pngrutil.c:3061`) | |
| mDCV | before PLTE and IDAT; once | 24 / 24 / hCOL / IHDR / no (`pngrutil.c:3065`) | |
| cLLI | before PLTE and IDAT; once | 8 / 8 / hCOL / IHDR / no (`pngrutil.c:3067`) | |
| sBIT | before PLTE and IDAT; once | 4 / 1 / hCOL / IHDR / no (`pngrutil.c:3062`) | |
| sRGB | before PLTE and IDAT; once | 1 / 1 / hCOL / IHDR / no (`pngrutil.c:3063`) | |
| bKGD | after PLTE; before IDAT; once | 6 / 1 / IDAT / IHDR / no (`pngrutil.c:3073`); only colour type 3 requires an accepted PLTE, in the handler (`pngrutil.c:1789-1796`) | DIFF 8 |
| hIST | after PLTE; before IDAT; once | 1024 / 0 / IDAT / PLTE / no (`pngrutil.c:3074`) | |
| tRNS | after PLTE; before IDAT; once | 256 / 0 / IDAT / IHDR / no (`pngrutil.c:3058`); only colour type 3 requires an accepted PLTE, in the handler (`pngrutil.c:1736-1743`) | DIFF 8 |
| eXIf | before IDAT; once | no limit (`Limit`: `png_chunk_max`) / 4 / **-** / IHDR / no (`pngrutil.c:3066`) | DIFF 13 |
| pHYs | before IDAT; once | 9 / 9 / IDAT / IHDR / no (`pngrutil.c:3075`) | |
| sPLT | before IDAT; many | no limit / 3 / IDAT / IHDR / yes (`pngrutil.c:3076`) | |
| tIME | none; once | 7 / 7 / - / IHDR / no (`pngrutil.c:3078`) | |
| iTXt | none; many | no limit / 6 / - / IHDR / yes (`pngrutil.c:3071`) | |
| tEXt | none; many | no limit / 2 / - / IHDR / yes (`pngrutil.c:3068`) | |
| zTXt | none; many | `Limit` / 14 / - / IHDR / yes (`pngrutil.c:3070`) | |
| oFFs, pCAL, sCAL | not in `png-3.md` (PNG extensions) | oFFs 9 / 9 / IDAT / IHDR / no (`pngrutil.c:3083`); pCAL no limit / 14 / IDAT / IHDR / no (`pngrutil.c:3084`); sCAL `Limit` / 4 / IDAT / IHDR / no (`pngrutil.c:3086`) | not in the standard |

Notes on the table.

- The index of a chunk is `png_index` (`pngstruct.h:92-100`), the 28 names of `PNG_KNOWN_CHUNKS`
  (`pngpriv.h:967-995`); "seen" is one bit per index in `png_ptr->chunks`
  (`pngstruct.h:114-120`). "Known" is not "supported": `acTL`, `fcTL` and `fdAT` have indices and
  table rows, but their handlers are `NULL`, so their rows are never consulted.
- `Limit`/`NoCheck` apply only after the minimum; "too long" is for chunks with a fixed
  maximum. PLTE, IDAT and IEND have no length limit in the table (`NoCheck`, minimum 0); IHDR must
  be exactly 13 (`pngrutil.c:3050`). A failing check on a critical chunk is fatal
  (`pngrutil.c:3209-3210`).
- sBIT and the others "after IHDR" are enforced by step 2 of section 2.2 (the `pos_after` of IHDR
  also makes a second IHDR "out of place": its `pos_before` is `PNG_HAVE_IHDR`).
- The standard says iCCP and sRGB should not both be present (`png-3.md §11.3.2.3`,
  `png-3.md §11.3.2.5`); libpng reads both (comment at `pngrutil.c:1342-1345`) and leaves the
  precedence (cICP, iCCP, sRGB, gAMA) to the gamma code; for gAMA and sRGB `chunk_gamma` is
  set by the first of the present chunks in that order (`pngrutil.c:1135-1136`,
  `pngrutil.c:1321-1322`).

## 3. The critical chunks and tRNS

Standard: `png-3.md §11.2` (IHDR §11.2.1, PLTE §11.2.2, IDAT §11.2.3, IEND §11.2.4) and
`png-3.md §11.3.1.1` (tRNS).

### 3.1 IHDR: `png_handle_IHDR` (`pngrutil.c:908-980`)

Called with length exactly 13 (the table, and for [prog] also `pngpread.c:241-243`; any other
length is fatal "too short" / "too long" or "Invalid IHDR length"). Order inside the handler:

1. `PNG_HAVE_IHDR` is set first (`pngrutil.c:919`), before anything can fail.
2. The 13 bytes are read and the CRC finished (`pngrutil.c:921-922`): a bad CRC is fatal here,
   before the values are examined.
3. `width` and `height` are read with `png_get_uint_31` (`pngrutil.c:924-925`): a value above
   2^31-1 is fatal "PNG unsigned integer out of range".
4. The values are stored in the png_struct (`pngrutil.c:932-941`), the channel count is derived
   (`pngrutil.c:944-965`: types 0 and 3: 1, type 2: 3, type 4: 2, type 6: 4; any other type: 1),
   `pixel_depth = bit_depth * channels` and `rowbytes = PNG_ROWBYTES(pixel_depth, width)`
   (`pngrutil.c:967-968`). `PNG_ROWBYTES` (`pngpriv.h:754-757`) is `width * (pixel_bits/8)` for
   8 bits or more and `(width * pixel_bits + 7) / 8` below. The filter method is stored only
   under `PNG_MNG_FEATURES_SUPPORTED` (`pngrutil.c:938-940`).
5. `png_set_IHDR` (`pngrutil.c:975`; `pngset.c:435-472`) runs `png_check_IHDR` (`png.c:1961-2122`).

`png_check_IHDR` does **all** its tests, warning for each failing one, and then raises one
fatal "Invalid IHDR data" (`png.c:2121`). The tests, with the standard's rule (`png-3.md §11.2.1`):

| Field | libpng accepts | Standard | libpng warning | cite |
|---|---|---|---|---|
| width | 1 to 2^31-1, and at most `user_width_max` (default 1,000,000); also `((width+7) & ~7) <= (PNG_SIZE_MAX - 49)/8 - 1` | 1 to 2^31-1 | "Image width is zero in IHDR", "Invalid image width in IHDR", "Image width exceeds user limit in IHDR", "Image width is too large for this architecture" | `png.c:1971-2014`; limits `png.c:2010-2015`, `png.c:276` |
| height | 1 to 2^31-1, at most `user_height_max` (default 1,000,000) | 1 to 2^31-1 | "Image height is zero in IHDR", "Invalid image height in IHDR", "Image height exceeds user limit in IHDR" | `png.c:2023-2040`, `png.c:277` |
| bit depth | 1, 2, 4, 8, 16 | same | "Invalid bit depth in IHDR" | `png.c:2045-2048` |
| colour type | 0, 2, 3, 4, 6 | same | "Invalid color type in IHDR" | `png.c:2051-2054` |
| combination | type 3 needs depth <= 8; types 2, 4, 6 need depth >= 8; type 0: all depths | Table 12: 0: 1,2,4,8,16; 2: 8,16; 3: 1,2,4,8; 4: 8,16; 6: 8,16 | "Invalid color type/bit depth combination in IHDR" | `png.c:2057-2064` |
| interlace | 0 or 1 (`>= PNG_INTERLACE_LAST` is 2, `png.h:687`, rejected) | 0 or 1 | "Unknown interlace method in IHDR" | `png.c:2067-2070` |
| compression | 0 | 0 | "Unknown compression method in IHDR" | `png.c:2073-2076` |
| filter method | 0 (default build; see MNG filter method 64 below) | 0 | "Unknown filter method in IHDR", and also "Invalid filter method in IHDR" when `PNG_HAVE_PNG_SIGNATURE` is set (a second warning for the same field) | `png.c:2093-2110` (the `PNG_MNG_FEATURES_SUPPORTED` branch, compiled in by default; the `#else` branch at `png.c:2113-2118` is not built) |

On a 64-bit host the architecture test (`png.c:1985-2008`) never fires for a 31-bit width; on a
32-bit host it limits the width to about 536870905. The two **user limits** are libpng
configuration (`png_set_user_limits`, `pngset.c:1869-1883`), not part of the standard (departure 5).

**MNG filter method 64** (`PNG_INTRAPIXEL_DIFFERENCING`, `png.h:681`;
`PNG_MNG_FEATURES_SUPPORTED`, on by default): `png_check_IHDR` accepts a filter method other than
0 only if all of these hold: the application called `png_permit_mng_features` with
`PNG_FLAG_MNG_FILTER_64` (0x04, `png.h:876`; `pngset.c:1557-1567`), the value is 64, the colour
type is 2 or 6, and `PNG_HAVE_PNG_SIGNATURE` is not set (`png.c:2086-2110`). It warns "MNG
features are not allowed in a PNG datastream" if a signature was read and any MNG feature is
permitted (`png.c:2089-2091`), and any other non-zero filter method is rejected as before. The
row transform that undoes it, `png_do_read_intrapixel` (`pngread.c:226-290`), is called only from
`png_read_row` (`pngread.c:468-472`), and **only the sequential reader applies it**
(the comment at `pngread.c:222-224` says so): [prog] accepts filter method 64 in IHDR but never
applies the transform (no call in `pngpread.c`). It is unreachable in a default run: the
application must opt in. [seq] refuses it only when libpng read the signature itself with
`sig_bytes < 3` (`pngrutil.c:121-122`, `pngrutil.c:143-144`), since only then is
`PNG_HAVE_PNG_SIGNATURE` set. If the application called `png_set_sig_bytes` with 3 or more and
permitted `PNG_FLAG_MNG_FILTER_64`, [seq] accepts filter method 64 in IHDR (`png.c:2093-2110`)
and `png_read_row` undoes the intrapixel differencing (`pngread.c:468-472`). [prog], which never
sets `PNG_HAVE_PNG_SIGNATURE`, accepts it for an opted-in application whatever the signature
handling, and never undoes it (departure 4).

### 3.2 PLTE: `png_handle_PLTE` (`pngrutil.c:988-1080`)

The handler does all the checks itself (the table row has no length limit), in this order of
`errmsg` (`pngrutil.c:1000-1026`):

1. "duplicate" if `PNG_HAVE_PLTE` is already set;
2. "out of place" if `PNG_HAVE_IDAT`;
3. "ignored in grayscale PNG" if the colour type has no colour bit, that is types 0 and 4;
4. "invalid" if `length > 3*256` or `length % 3 != 0` (note `length == 0` passes this test);
5. "out of place" if the colour type is not 3 and a tRNS or bKGD has already been seen
   (`pngrutil.c:1021-1025`): **the palette is dropped in favour of tRNS or bKGD**.

If `errmsg` is set: for **colour type 3** the chunk is skipped and the error is fatal
(`pngrutil.c:1068-1071`); for the other colour types the CRC is checked as for an ancillary
chunk and the error is benign (`pngrutil.c:1074-1077`).

Otherwise the palette is read. `max_palette_length` is `1 << bit_depth` for colour type 3 and 256
for 2 and 6 (`pngrutil.c:1033-1036`); `num = length/3`, **capped at `max_palette_length`**
(`pngrutil.c:1040-1041`): extra entries of a colour type 3 PLTE are read past and silently
dropped (comment `pngrutil.c:1028-1031`: "to preserve the behavior of previous libpng
versions"), departure 7. `png_set_PLTE` (`pngrutil.c:1063`; `pngset.c:750-831`) then:
a count above the maximum is fatal "Invalid palette length" for type 3 and a warning for the
others (`pngset.c:764-775`; unreachable for the former after the cap); **a count of 0 is fatal
"Invalid palette"** even for colour types 2 and 6, unless the application has permitted
`PNG_FLAG_MNG_EMPTY_PLTE` (`pngset.c:777-785`, `png.h:875`) (departure 8). It stores the palette
in `png_ptr->palette` and `info_ptr->palette`, both allocated for 256 entries and zero-filled
(`pngset.c:813-818`), and sets `num_palette` (`pngset.c:819`); entries beyond `num_palette` read
as black (0,0,0).

The standard (`png-3.md §11.2.2`): 1 to 256 entries; length divisible by 3; required for type 3,
optional for 2 and 6, **shall not** appear for 0 and 4; at most one; at most `2^bit_depth`
entries for type 3; for type 3 a pixel value beyond the palette is an error, and
`png-3.md §13.1` requires such a pixel to be displayed as opaque black. libpng's [seq] reader
does not alter an out-of-range index; it counts the largest index seen and reports it, as a
benign error, only in `png_read_end` ("Read palette index exceeding num_palette",
`pngread.c:696-699`; `PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED`). When the application asks
for the palette to be expanded, the lookup reads the zero-filled table, which is black, with
alpha 255 where a tRNS exists (`pngset.c:1230`); this matches `png-3.md §13.1` (uncertain: the
expansion code in `pngrtran.c` was not read line by line). [prog] and [simple]: no report.

### 3.3 IDAT

The data of all IDAT chunks, concatenated, is one zlib stream (`png-3.md §11.2.3`,
`png-3.md §10.2`). How the readers consume it is section 4. At chunk level: IDAT has no length
limit and no handler; a zero length is legal; the chunks must be consecutive, which the readers
enforce only partly (section 4.4, departure 9).

### 3.4 IEND: `png_handle_IEND` (`pngrutil.c:1092-1105`)

Sets `PNG_AFTER_IDAT | PNG_HAVE_IEND` (`pngrutil.c:1096`), reports benign "invalid" if the length
is not 0 (`pngrutil.c:1098-1099`: the data is accepted and skipped), and finishes the CRC "as
ancillary" (`pngrutil.c:1101`: a CRC error is only a warning). The table demands the after-IDAT mode bit
(`pngrutil.c:3056`), so an IEND before any image data is fatal "out of place".

Who reads it: **[seq] only if the application calls `png_read_end`**, which loops until IEND
(`pngread.c:756`); if the datastream ends first, "Read Error" is fatal (`pngrio.c:62`).
**[simple]**: never. **[prog]**: when IEND arrives (`pngpread.c:249-255`); if it never arrives, no
error, only no end callback. Whatever follows IEND is never read by any reader.

### 3.5 tRNS: `png_handle_tRNS` (`pngrutil.c:1696-1774`)

Colour type decides (benign errors skip the data first):

- 0 (grey): length must be 2 else benign "invalid" (`pngrutil.c:1706-1710`); `trans_color.gray` is
  the 16-bit value.
- 2 (RGB): length must be 6 (`pngrutil.c:1722-1728`); red, green, blue 16-bit.
- 3 (palette): benign "out of place" if no accepted PLTE (`pngrutil.c:1738-1743`); benign
  "invalid" if `length` is 0, above 256, or above `num_palette` (`pngrutil.c:1745-1752`); the
  alpha values are read and `num_trans = length`; the remaining entries are 255
  (`pngset.c:1226-1231`: the copy is filled with 0xff first).
- 4 and 6: benign "invalid with alpha channel" (`pngrutil.c:1758-1762`).

A CRC error sets `num_trans = 0` and drops the chunk (`pngrutil.c:1765-1769`). Stored by
`png_set_tRNS` (`pngset.c:1182-1270`), which only *warns* ("tRNS chunk has out-of-range samples
for bit_depth", `pngset.c:1242-1256`) when a grey or RGB sample value does not fit the bit depth
and keeps the value as read. Standard (`png-3.md §11.3.1.1`): the same lengths; palette entries
at most the palette count; for depth below 16 decoders must mask the unused high bits:
`png_do_expand` masks the value to the depth: grey 1, 2 and 4 bits
(`pngrtran.c:4544`, `pngrtran.c:4572`, `pngrtran.c:4597`), grey 8 bits (`pngrtran.c:4632`) and
each of red, green, blue at 8 bits (`pngrtran.c:4686-4688`); 16-bit values are compared whole
(`pngrtran.c:4706-4711`). So there is no departure when the application asks for expansion
(uncertain: other transform paths, such as `png_set_background`, compare the stored value
(`pngrtran.c:3374-3722`) and were not checked for masking).

## 4. The image data

Standard: `png-3.md §7.2` (scanlines), `png-3.md §7.3` and `png-3.md §9` (filtering),
`png-3.md §8` (Adam7), `png-3.md §10` (zlib).

### 4.1 Row geometry

For a pass with `iwidth` pixels the filtered row is `1 + PNG_ROWBYTES(pixel_depth, iwidth)` bytes:
one filter-type byte, then `ceil(iwidth * pixel_depth / 8)` bytes, high-order bits first, unused
low bits unspecified (`png-3.md §7.2`; `pngread.c:448`, `pngpriv.h:754-757`). The whole image
(not interlaced) is `height` such rows.

Adam7 tables (`pngrutil.c:26-35`, copied in `pngpread.c:34-43`): per pass 0..6,
`png_pass_start` {0,4,0,2,0,1,0} (first column), `png_pass_inc` {8,8,4,4,2,2,1},
`png_pass_ystart` {0,0,4,0,2,0,1}, `png_pass_yinc` {8,8,8,4,4,2,2}. Pass width is
`(width + inc - 1 - start) / inc` (`pngrutil.c:4385-4388`, `pngrutil.c:4432-4435`), its row count
`(height + yinc - 1 - ystart) / yinc` (`pngrutil.c:4392-4395`, `pngrutil.c:4426-4427`). This is
the 8x8 pattern of `png-3.md §8.1`. **A pass with zero width or zero rows has no data and no
filter bytes**, and is skipped: `png_read_finish_row` loops while `num_rows == 0 || iwidth == 0`
(`pngrutil.c:4401`) when `png_set_interlace_handling` has not been called (`PNG_INTERLACE`
clear, `pngrutil.c:4389-4394`); when it has, that loop breaks at once because libpng
deinterlacing "sees every row" (`pngrutil.c:4398-4399`) and the per-pass tests in `png_read_row`
do the skipping (`pngread.c:361-436`); [prog] does the same and also skips passes 1, 3, 5 outright for widths below
5, 3, 2 (`pngpread.c:854-857`), the same set (`png-3.md §9.1`: "No filter type bytes are present
in an empty pass"). The previous row is reset to all zero at the start of each pass
(`pngrutil.c:4376`, `pngpread.c:849`; `pngrutil.c:4656` for the first), as the standard requires
(`png-3.md §9.2`). The row buffers are sized from the widest case, 8-pixel aligned
(`pngrutil.c:4596-4601`); a row longer than `SIZE_MAX - 1` bytes is fatal "Row has too many bytes
to allocate in memory" (`pngrutil.c:4653-4654`), which only a 32-bit host reaches.

How the application sees the passes (`png_set_interlace_handling`, `PNG_INTERLACE` in
`transformations`) does not change what is read from the stream: libpng reads the passes in order
either way (`pngread.c:353-436` only decides which rows to hand back early).

### 4.2 The filters

After inflating a row, `png_read_row` reads the filter byte `row_buf[0]` (initialised to 255,
`pngread.c:447`): 0 is "none"; 1 to 4 call `png_read_filter_row` (`pngread.c:449-453`;
`pngrutil.c:4163-4175`); **5 or above is fatal "bad adaptive filter value"** (`pngread.c:455-456`;
[prog] `pngpread.c:624-627`). `PNG_FILTER_VALUE_NONE` 0 and `PNG_FILTER_VALUE_LAST` 5
(`png.h:1541`, `png.h:1546`). The filters work on bytes with `bpp = (pixel_depth + 7) >> 3`
(1 below 8 bits per pixel), everything modulo 256, the byte "left" of the row and the previous
row before the first row of a pass being 0, as in `png-3.md §9.2`:

- Sub (1), `png_read_filter_row_sub` (`pngrutil.c:3963-3978`): `x + a`.
- Up (2), `png_read_filter_row_up` (`pngrutil.c:3981-3994`): `x + b`.
- Average (3), `png_read_filter_row_avg` (`pngrutil.c:3997-4021`): `x + floor((a + b)/2)`, the sum
  taken in `int`, so no overflow (`png-3.md §9.3`); the first `bpp` bytes use `b/2` alone.
- Paeth (4): `png_read_filter_row_paeth_1byte_pixel` (`pngrutil.c:4024-4072`) and
  `png_read_filter_row_paeth_multibyte_pixel` (`pngrutil.c:4075-4123`): predictor `a`, `b`, `c`
  with ties resolved a, then b, then c: `if (pb < pa) {pa = pb; a = b}`, `if (pc < pa) a = c`
  (`pngrutil.c:4056-4063`), the order of `png-3.md §9.4`.

The filter type byte is checked **when the row is decoded**, not before: rows before it have been
delivered. `png_check_IHDR` has already guaranteed filter method 0 (section 3.1). The standard
(`png-3.md §13.1`) calls an invalid filter type a syntax error; libpng makes it fatal.

### 4.3 The zlib stream

The IDAT data is inflated with zlib's `inflate`, wrapped as `PNG_INFLATE`/`png_zlib_inflate`
(`pngrutil.c:531-546`). The stream is claimed for IDAT at `png_read_start_row`
(`pngrutil.c:4684-4685`: failure is fatal with zlib's message). Checks, whose owner is libpng
or zlib:

- libpng: the zlib CINFO (window size) field must be at most 7, else "invalid window size
  (libpng)", a data error (`pngrutil.c:531-546`, active because `png_inflate_claim` sets
  `zstream_start = 1` when the maximum-window option is off, `pngrutil.c:474`). `png-3.md §10.1`
  says the window shall be at most 32768, the same limit.
- zlib: method 8, the header check bits, no preset dictionary (`Z_NEED_DICT` becomes "missing LZ
  dictionary", `png.c:1003-1050`; `png-3.md §10.1`), the deflate blocks, the Adler-32 (message
  "incorrect data check"). libpng does not look at these itself.

The `png_zstream_error` messages are `png.c:1003-1050`: "unexpected zlib return code",
"unexpected end of LZ stream", "missing LZ dictionary", "zlib IO error", "bad parameters to
zlib", "damaged LZ stream", "insufficient memory", "truncated"; zlib's own `msg` takes priority.

### 4.4 [seq] and [simple]: `png_read_IDAT_data` (`pngrutil.c:4181-4315`)

`png_read_row` calls it with `row_buf` and `rowbytes + 1` (`pngread.c:448`). It feeds zlib from
the IDAT chunks, `NO_FLUSH` (`pngrutil.c:4265`), until the output is full:

- Input is taken `min(IDAT_read_size, png_chunk_max, idat_size)` bytes at a time
  (`pngrutil.c:4213-4219`), `IDAT_read_size` = 8192 (`pngread.c:58`).
- When the current IDAT's data is used up (`idat_size == 0`), the chunk's CRC is checked
  (fatal on mismatch: IDAT is critical; `pngrutil.c:4203`) and the **next chunk header is read**
  (`pngrutil.c:4205`; with the name check of section 1.2). **If it is not an IDAT: fatal "Not
  enough image data"** (`pngrutil.c:4207-4210`), "even in the 'check' case". A zero-length IDAT
  is simply passed over (the loop is `while (idat_size == 0)`, `pngrutil.c:4201`). So a non-IDAT
  chunk between two IDATs is fatal while rows are missing, whatever it is: the standard's
  consecutiveness rule is enforced by failing.
- zlib returns `Z_STREAM_END`: sets `PNG_AFTER_IDAT` and `PNG_FLAG_ZSTREAM_ENDED`, and benign
  "Extra compressed data" if input is left in the buffer or in the chunk
  (`pngrutil.c:4276-4287`).
- zlib returns anything other than `Z_OK`/`Z_STREAM_END`: with output wanted, fatal
  `png_chunk_error` with zlib's message (`pngrutil.c:4289-4294`); in the "checking" mode (no
  output, section 4.5) a benign error with the same message and a return (`pngrutil.c:4295-4298`).
- The loop ends when the wanted output is produced (`pngrutil.c:4302`). If the stream ended
  with output still wanted: fatal "Not enough image data" (`pngrutil.c:4304-4310`).

**Too little data**: either a non-IDAT chunk header appears (above) or the zlib stream ends: both
fatal "Not enough image data", at the `png_read_row` call for the first row that cannot be
filled. Rows already returned stay valid. A zlib stream that is truncated mid-row, with the IDAT
chunk ending cleanly, is the first case; one that is cut inside a chunk is "Read Error"
(section 1.3) or "CRC error".

**Too much data and the end of the stream**: after the last row of the last pass
`png_read_finish_row` (`pngrutil.c:4362-4408`) calls `png_read_finish_IDAT`
(`pngrutil.c:4407`; `pngrutil.c:4318-4359`). If the stream has not ended, it calls
`png_read_IDAT_data(png_ptr, NULL, 0)` (`pngrutil.c:4331`), which inflates into a 1024-byte
scratch buffer (`pngrutil.c:4247-4256`): extra decompressed bytes make the loop run on
(`avail_out` counts them) until `Z_STREAM_END`, and then benign "Too much image data"
(`pngrutil.c:4311-4313`); zlib errors in this mode are benign, not fatal (`pngrutil.c:4295-4298`).
If the zlib input runs out before the end of the stream while `idat_size` is 0 and the next
chunk is not IDAT, the check is fatal "Not enough image data" (`pngrutil.c:4207-4210`); if input
is still buffered, the missing end (end-of-block code, Adler-32) goes **unnoticed**: the loop
exits when no output was produced, the flags are set (`pngrutil.c:4337-4341`) and no error is
raised (uncertain: this depends on how much of the trailer zlib consumed in the last row's call;
not run). Then the owner of the zlib stream is released and the rest of the last IDAT chunk is
skipped and its CRC checked (`pngrutil.c:4349-4358`).

**Trailing zlib data**: bytes after the stream's end in the same IDAT chunk: benign "Extra
compressed data" (`pngrutil.c:4285`), the standard says a decoder should ignore them
(`png-3.md §11.2.3`); the chunk's remaining data is skipped by `png_read_finish_IDAT`
(`pngrutil.c:4357`). **More IDAT chunks after the stream's end** are met only by `png_read_end` (the reader never
looks at them before; [simple] never at all): such an IDAT is skipped, **silently** if no non-IDAT
chunk came between it and the last IDAT, and with benign "..Too many IDATs found" if one did
(`pngread.c:744-751`, section 2.1). The zero-length IDAT is never reported in the first case, and
the rule is the same whatever the length, because the stream has ended
(`PNG_FLAG_ZSTREAM_ENDED`, set at `pngrutil.c:4281` or `pngrutil.c:4337-4341`).

**Adler-32 mismatch**: `Z_DATA_ERROR` "incorrect data check": fatal if zlib reports it while
`png_read_IDAT_data` wants output (a stream whose trailer sits in the same input buffer as the
last row's data), benign if it is found in the end check (a trailer in the next IDAT chunk).
Which of the two happens depends on where the chunks are cut (uncertain: derived from the code,
not run).

**State** [seq]: `png_read_info` leaves `idat_size` = the first IDAT's length and the mode with
`PNG_HAVE_IDAT`; `png_read_row` before that is fatal "Invalid attempt to read row data"
(`pngread.c:443-444`); `png_read_row` needs the zlib stream and buffers set up by
`png_read_start_row` (`pngrutil.c:4413-4688`), which `png_read_row` calls itself if
`png_start_read_image` / `png_read_update_info` have not (`pngread.c:301-302`).

### 4.5 [prog]: `png_push_read_IDAT`, `png_process_IDAT_data`

Input arrives in application-sized pieces; each is handed to zlib with **`Z_SYNC_FLUSH`**
(`pngpread.c:541`), so output is produced as soon as it can be, and each completed row
(`avail_out == 0`) goes through `png_push_process_row` (`pngpread.c:609-760`: filter byte checked
as in 4.2, previous row saved, transforms, interlace expansion, row callback, then
`png_read_push_finish_row`, `pngpread.c:839-885`). Differences from [seq]:

- **Zlib error** (`ret` neither `Z_OK` nor `Z_STREAM_END`, `pngpread.c:544`): the stream is marked
  ended (`pngpread.c:546-547`), then: if every row has already been delivered
  (`row_number >= num_rows || pass > 6`): warning "Truncated compressed data in IDAT"
  (`pngpread.c:553-555`); else for `Z_DATA_ERROR` (which includes a bad Adler-32 and any invalid
  deflate data) benign "IDAT: ADLER32 checksum mismatch" (`pngpread.c:559-560`), so by default
  **the image silently stops where it is**; any other code: fatal "Decompression error in IDAT"
  (`pngpread.c:561-562`).
- **Extra data** after the last row: warning "Extra compressed data in IDAT"
  (`pngpread.c:570-581`); bytes left after the stream's end: warning "Extra compression data in
  IDAT" (`pngpread.c:603-605`).
- **A zlib stream that ends early** (all of `Z_STREAM_END` seen, rows still missing): no error:
  the remaining rows are simply never delivered, and the end callback still runs at IEND (no
  check of `row_number` exists in `pngpread.c`; uncertain: from reading, not run). **A stream with
  no end marker** followed by a non-IDAT chunk: fatal "Not enough compressed data"
  (`pngpread.c:420-426`). A bad CRC on the last IDAT: fatal (`pngpread.c:488-489`).
- The chunk after the IDATs is not name-checked (section 2.1, departure 2).

## 5. The ancillary chunks

All of these are dispatched by `png_handle_chunk` (section 2.2), so the table row's length,
position and duplicate rules come first; everything below is what the handler adds. "Benign"
means dropped with a warning (section 0.2); "stored" means copied to `info_ptr` and marked valid.
All handlers first check the CRC with `png_crc_finish(png_ptr, 0)`; a mismatch drops the chunk
(`handled_error`), see section 1.2.

### 5.0 Unknown chunks, and APNG

`png_handle_unknown` (`pngrutil.c:2770-2969`) is used for unknown types, for known types whose
handler is `NULL`, and for any type the application marked with `png_set_keep_unknown_chunks`
or handles with a read callback. In the default configuration (no callback, nothing set, so
`unknown_default` is 0 = `PNG_HANDLE_CHUNK_AS_DEFAULT`, which `pngrutil.c:2875-2876` turns into
the default 0): the chunk is skipped (`pngrutil.c:2886-2887` for the skipping branch,
`png_crc_finish`; the CRC is still checked, by default a warning for ancillary chunks), and a
**critical** unknown chunk is then fatal "unhandled critical chunk" (`pngrutil.c:2964-2966`). The
type decides: bit 5 of the first byte (`PNG_CHUNK_ANCILLARY`, `pngpriv.h:941`). That matches
`png-3.md §13.1` ("an unknown ancillary chunk is never an error; an unknown critical chunk is
fatal"). With `PNG_HANDLE_CHUNK_IF_SAFE`/`ALWAYS` set by the application the chunk (limited to
`png_chunk_max` bytes, `pngrutil.c:2721-2730`) is stored in `info_ptr` (counting against
`user_chunk_cache_max`, `pngrutil.c:2917-2935`), which is outside this document.

**APNG** (`png-3.md §4.9`, `png-3.md §11.3.6`): libpng 1.6.59 has no APNG support. `acTL`, `fcTL`
and `fdAT` are known to the table but have `NULL` handlers (`pngrutil.c:2975-2982`), so they are
unknown ancillary chunks, skipped by default, and the datastream decodes as its default image
(the IDAT data). The table rows kept for them are never consulted (they are inconsistent anyway:
`CDfcTL` has a minimum 26 above its maximum 25, `pngrutil.c:3080`). The standard's ordering rules
for them (`png-3.md §5.6`: acTL before IDAT, fdAT after IDAT, `png-3.md §13.1`: out-of-order APNG
chunks are an error) are not checked: departure 12.

### 5.1 Colour-space and display chunks

- **gAMA**, `png_handle_gAMA` (`pngrutil.c:1109-1140`): 4 bytes; benign "invalid" if the value
  exceeds 2^31-1 (`pngrutil.c:1123-1127`; the chunk is dropped); stored as `png_fixed_point` and, if no chunk of higher
  precedence has set `chunk_gamma`, used as the decoder gamma (`pngrutil.c:1135-1136`). The
  standard (`png-3.md §11.3.2.2`) encodes it as a PNG four-byte unsigned integer, limited to
  0..2^31-1 (`png-3.md §7.1`), so the rejection enforces the standard and is not a departure.
- **cHRM**, `png_handle_cHRM` (`pngrutil.c:1234-1285`): 32 bytes, eight values; each is read by
  `png_get_int_32_checked` (`pngrutil.c:1216-1232`) as a **signed** two's-complement integer; the
  only value rejected is 0x80000000 (benign "invalid", `pngrutil.c:1256-1259`); everything else
  is stored (`png_set_cHRM_fixed`, `pngset.c:39-62`: no range check), values with the top bit set
  becoming negative. The standard (`png-3.md §11.3.2.1`): PNG four-byte unsigned integers, so limited to 0..2^31-1
  (`png-3.md §7.1`), x 100000; libpng accepts the forbidden values: departure 15. They also set `png_ptr->chromaticities` for RGB-to-grey unless an mDCV was seen
  (`pngrutil.c:1269-1273`).
- **sRGB**, `png_handle_sRGB` (`pngrutil.c:1289-1331`): 1 byte; benign "invalid" if above 3
  (`pngrutil.c:1305-1309`), which is the range of the standard's table
  (`png-3.md §11.3.2.5`); sets `chunk_gamma` to 1/2.2 (`PNG_GAMMA_sRGB_INVERSE`) unless a cICP has
  already set it (`pngrutil.c:1321-1322`).
- **iCCP**, `png_handle_iCCP` (`pngrutil.c:1334-1552`): needs at least `LZ77Min` = 11 bytes after
  the keyword (`pngrutil.c:1360-1365`, table minimum 14); the keyword is the bytes up to the first
  0, at most 79, at least 1 (`pngrutil.c:1368-1372`, benign "bad keyword", `pngrutil.c:1542`);
  its characters are not checked (the standard requires printable Latin-1 without leading,
  trailing or doubled spaces, `png-3.md §11.3.2.3`: departure 17). The compression byte must
  be 0 ("bad compression method", `pngrutil.c:1379`, `pngrutil.c:1538`). The profile is inflated
  in stages: the 132-byte header, checked by `png_icc_check_length`/`png_icc_check_header`
  (`png.c:1594-1612`, `png.c:1614-1795`: length at least 132 and at most `png_chunk_max`; stated
  length equals the real length; tag count; rendering intent below 0xFFFF; signature `acsp`;
  colour space RGB for colour images and GRAY for grey images, as the standard requires; profile
  class not abstract or link; PCS XYZ or Lab; others are warnings), then the tag table
  (`png.c:1797-1882`), then the rest. **Every one of those messages, "warnings" included, goes
  through `png_chunk_benign_error`** (`png.c:1571`) and the profile is then dropped
  (`handled_error`). A stream with extra data after the profile is benign "extra compressed
  data" (`pngrutil.c:1450-1465`). Standard: `png-3.md §11.3.2.3`. Gamma is not taken from iCCP
  (the precedence comment at `pngrutil.c:1317-1320`).
- **sBIT**, `png_handle_sBIT` (`pngrutil.c:1148-1213`): the length must equal the channel count
  (3 for colour type 3, whose sample depth is taken as 8), else benign "bad length"
  (`pngrutil.c:1164-1176`); every value must be in `1..sample_depth`, else benign "invalid"
  (`pngrutil.c:1183-1187`); exactly `png-3.md §11.3.2.4`.
- **cICP**, `png_handle_cICP` (`pngrutil.c:1892-1925`): 4 bytes: primaries, transfer function,
  matrix coefficients, full-range flag, copied by `png_set_cICP` (`pngrutil.c:1903`;
  `pngset.c:136-157`). **A non-zero matrix coefficient** is a warning "Invalid cICP matrix
  coefficients" and the info is **not** marked valid, but the handler returns `handled_ok`, so
  the chunk counts as seen (`pngset.c:150-153`); the standard says it shall be 0
  (`png-3.md §11.3.2.6`). No other value is checked (not the primaries, not the transfer function,
  not that the full-range flag is 0 or 1, not the colour type): the standard defers those to
  ITU-T H.273. libpng does not use cICP for gamma (`TODO`, `pngrutil.c:1919-1923`), only records
  it, and it takes precedence over sRGB in `chunk_gamma` only in the sense of `pngrutil.c:1321`.
- **mDCV**, `png_handle_mDCV` (`pngrutil.c:1954-2005`): 24 bytes: eight 16-bit chromaticities
  in the order red x, y, green, blue, white (`pngrutil.c:1977-1984`, the order of
  `png-3.md §11.3.2.7`: R, G, B, then the white point), each stored **doubled** (`<< 1`: units of
  0.00001), then two 32-bit luminances (maximum, minimum, units 0.0001 cd/m2). `png_set_mDCV_fixed`
  (`pngset.c:225-286`) rejects, with a warning only (a `png_chunk_report`, section 0.2), a
  luminance above 0x7FFFFFFF (`pngset.c:261-271`); the chromaticity range check
  (`png_ITU_fixed_16`, `pngset.c:206-222`) cannot fail for 16-bit inputs. The standard
  encodes them as PNG four-byte unsigned integers, limited to 0..2^31-1 (`png-3.md §11.3.2.7`,
  `png-3.md §7.1`), so this rejection enforces the standard and is not a departure. A rejected
  chunk leaves the info invalid but still counts as seen (a libpng detail).
- **cLLI**, `png_handle_cLLI` (`pngrutil.c:1931-1951`): 8 bytes, MaxCLL and MaxFALL, units
  0.0001 cd/m2; `png_set_cLLI_fixed` (`pngset.c:162-190`) rejects either above 0x7FFFFFFF with a
  warning (`pngset.c:174-189`); the standard's values are PNG four-byte unsigned integers,
  limited to 0..2^31-1 (`png-3.md §11.3.2.8`, `png-3.md §7.1`), so this is not a departure; the
  chunk counts as seen all the same.

### 5.2 Image-related chunks

- **bKGD**, `png_handle_bKGD` (`pngrutil.c:1781-1890`): length must be 1 (colour type 3), 6 (types
  2 and 6) or 2 (types 0 and 4), benign "invalid" otherwise (`pngrutil.c:1787-1806`); colour type 3
  needs an accepted PLTE (benign "out of place") and an index below `num_palette` (benign
  "invalid index", `pngrutil.c:1830-1834`); for depth 8 or less, a grey value with a non-zero high
  byte or at or above `2^bit_depth` is benign "invalid gray level" (`pngrutil.c:1849-1854`), an RGB
  value with a non-zero high byte is benign "invalid color" (`pngrutil.c:1867-1872`). The
  standard (`png-3.md §11.3.4.1`) says decoders **must mask** the unused high bits: departure 14.
- **hIST**, `png_handle_hIST` (`pngrutil.c:2052-2090`): the length must be exactly twice the
  palette size, `num == num_palette`, else benign "invalid" (`pngrutil.c:2063-2072`);
  `png-3.md §11.3.4.2`.
- **pHYs**, `png_handle_pHYs` (`pngrutil.c:2096-2115`): two unsigned 32-bit values and a unit
  byte, stored as read by `png_set_pHYs` (`pngset.c:734-746`), with no 2^31-1 check on the values and the
  unit byte unchecked. The standard (`png-3.md §11.3.4.3`) makes the values PNG four-byte unsigned
  integers (0..2^31-1, `png-3.md §7.1`) and defines only units 0 and 1: departure 16.
- **sPLT**, `png_handle_sPLT` (`pngrutil.c:1560-1690`): the name is read up to the first 0
  (no length or character check; none of the standard's rules for the name,
  `png-3.md §11.3.4.4`, are enforced); fewer than 2 bytes remaining after the name, "malformed
  sPLT chunk", is a warning only (`pngrutil.c:1620-1622`); **a sample depth of 8 means 6-byte
  entries, any other value means 10-byte entries** (`pngrutil.c:1626`: 8 and 16 are not
  required); a data length not divisible by the entry size is a warning "sPLT chunk has bad
  length" (`pngrutil.c:1633-1636`). All these *warnings* drop the chunk without a benign error.
  Palette names may repeat. At most `user_chunk_cache_max` accounting: see 5.4.
- **eXIf**, `png_handle_eXIf` (`pngrutil.c:2008-2049`): at least 4 bytes; the first four must be
  `49 49 2A 00` or `4D 4D 00 2A` else benign "invalid" (`pngrutil.c:2030-2040`), as
  `png-3.md §11.3.4.5.2` recommends (it says "should"); the data is stored whole. The table gives
  eXIf no ordering constraint (departure 13).
- **tIME**, `png_handle_tIME` (`pngrutil.c:2347-2381`): 7 bytes; `png_set_tIME`
  (`pngset.c:1156-1180`) rejects month 0 or above 12, day 0 or above 31, hour above 23, minute
  above 59, second above 60 with a warning "Ignoring invalid time value" and leaves the info
  invalid, though the chunk counts as seen; the ranges are `png-3.md §11.3.5.1`'s. The handler
  sets `PNG_AFTER_IDAT` if an IDAT has been seen (`pngrutil.c:2358-2359`).
- **oFFs** (`pngrutil.c:2122-2141`): two signed 32-bit offsets and a unit byte, stored as read;
  **pCAL** (`pngrutil.c:2149-2270`): at least 13 bytes counting the purpose
  string's terminating 0 (`endptr - buf <= 12`, `buf` on that 0, is benign "invalid", `pngrutil.c:2190-2194`), parameter count matching the
  equation type for the four known types (benign "invalid parameter count",
  `pngrutil.c:2208-2213`), types above the known ones benign "unrecognized equation type"
  (`pngrutil.c:2217-2219`) but then *continues*, strings must fit (benign "invalid data");
  **sCAL** (`pngrutil.c:2273-2344`): unit byte 1 or 2 (benign "invalid unit"), then two
  positive floating-point ASCII numbers separated by a 0 that fill the chunk exactly (benign "bad
  width format", "non-positive width", "bad height format", "non-positive height"). These three are
  PNG-extensions chunks, not in `png-3.md`.

### 5.3 Text chunks

The three share `png_set_text_2` (`pngset.c:954-1150`), which allocates one block per chunk and
reports "too many text chunks" as a `png_chunk_report` warning (`pngset.c:1000-1003`), after
which the handler reports benign "out of memory" (`pngrutil.c:2441-2443`).

- **tEXt**, `png_handle_tEXt` (`pngrutil.c:2384-2449`): table minimum 2. The keyword is the
  bytes up to the first 0 or to the end of the chunk, with **no length or character check**
  (`pngrutil.c:2429-2433`); the text is the rest, cut at the first 0 by `strlen`
  (`pngrutil.c:2441`). `png-3.md §11.3.3.2` and `§11.3.3.1` require a keyword of 1 to 79 Latin-1
  characters: departure 17. A chunk with no 0 byte has an empty text.
- **zTXt**, `png_handle_zTXt` (`pngrutil.c:2456-2565`): keyword length 1 to 79 else benign "bad
  keyword" (`pngrutil.c:2506-2507`); at least keyword + 0 + method + one more byte else "truncated"
  (`pngrutil.c:2513-2514`); the method byte must be 0 ("unknown compression type",
  `pngrutil.c:2516-2517`); the text is inflated by `png_decompress_chunk` (`pngrutil.c:687-833`,
  `pngrutil.c:2527`), limited so that keyword plus text fit in `png_chunk_max`
  (`pngrutil.c:699-709`); a stream that does not end, or exceeds the limit, is dropped with zlib's
  message (`pngrutil.c:2556-2557`). Extra bytes after the stream: benign "extra compressed data"
  (`pngrutil.c:795`). Keyword characters are not checked.
- **iTXt**, `png_handle_iTXt` (`pngrutil.c:2572-2712`): keyword 1 to 79 else benign "bad
  keyword" (`pngrutil.c:2619-2620`); at least keyword + 5 bytes else "truncated"
  (`pngrutil.c:2626-2627`); the compression flag must be 0, or 1 followed by method 0, else
  benign "bad compression info" (`pngrutil.c:2629-2631`, `pngrutil.c:2708`); the method byte is
  ignored for uncompressed text, as the standard says (`png-3.md §11.3.3.4`); the language tag and
  translated keyword are read up to their 0 bytes and not validated (no BCP 47 or UTF-8 check);
  a compressed text goes through `png_decompress_chunk` as for zTXt (`pngrutil.c:2670`).

### 5.4 Limits on ancillary chunks

All of these are dropped (a benign error or a warning), and none of them is in the standard
(departure 18):

- Chunk data above `png_chunk_max` (8,000,000 by default): for the `Limit` rows (eXIf, zTXt,
  sCAL, fdAT) "length exceeds libpng limit" (`pngrutil.c:3178-3187`); for the buffered `NoCheck`
  chunks (PLTE, tEXt, iTXt, sPLT, pCAL, iCCP) `png_read_buffer` returns `NULL` and the handler
  reports benign "out of memory" (`pngrutil.c:376-381`, e.g. `pngrutil.c:2416-2421`).
- Decompressed text or profile above that size minus the prefix (`pngrutil.c:699-709`).
- Number of text chunks and sPLT chunks: `user_chunk_cache_max` (default 1000, `png.c:280`)
  counts down, one per chunk that reaches the handler; the chunk that brings it to 1 is rejected
  with a warning or benign "no space in chunk cache", and every later one is skipped silently
  (`pngrutil.c:2395-2410` for tEXt, the same shape for zTXt `pngrutil.c:2465-2480`, iTXt
  `pngrutil.c:2581-2596`, sPLT `pngrutil.c:1576-1590`): so the first 998 are kept. A value of 0
  means no limit. The counter is shared by those four types (and by stored unknown chunks,
  `pngrutil.c:2917-2935`).

## 6. Departures

A departure is a place where libpng accepts what the standard forbids, rejects what it allows,
or decodes differently. Each lists the standard, the code, the reader(s), and **how sure** the
entry is: "sure" = read in the code and compared with the standard's text; "uncertain" says why.
These seed `Png.Spec.Quirks`. Where the standard only *recommends*, the entry says so.

1. **Chunk type with reserved bit set is a fatal error.** The standard says decoders should not
   flag it, but treat the chunk as an unknown chunk (`png-3.md §13.5`; the bit is 0 in this
   edition, `png-3.md §5.4`). libpng: `check_chunk_name` demands an upper-case third letter and
   every chunk, known or not, fails with "bad header (invalid type)" (`pngrutil.c:153-176`,
   `pngrutil.c:214-215`). Rejects what the standard allows. [seq] [simple] [prog] (for [prog]
   except the chunk after the IDATs, departure 2). Sure.
2. **[prog] does not validate the type of the chunk that follows the last IDAT.**
   `png_push_read_IDAT` reads the header itself and `png_push_read_chunk` then skips
   `png_read_chunk_header` (`pngpread.c:408-428`, `pngpread.c:194-198`), so `check_chunk_name`
   is not applied (`pngrutil.c:214`). `png-3.md §5.3` requires letters. [prog] only; accepts. Sure
   about the code path; not run.
3. **Chunk length above 2^31-1** is fatal "PNG unsigned integer out of range"
   (`pngrutil.c:46`); the standard also forbids it (`png-3.md §5.3`): same rule, listed because
   the message the code means ("bad header (invalid length)", `pngrutil.c:211`) is unreachable.
   Sure.
4. **MNG filter method 64** is accepted in IHDR, but only if the application has called
   `png_permit_mng_features` with `PNG_FLAG_MNG_FILTER_64` and the colour type is 2 or 6
   (`png.c:2093-2110`). [prog] accepts it always under that opt-in, because `png_push_read_sig`
   (`pngpread.c:148-181`) never sets the signature flag, and **never undoes the intrapixel
   differencing** (no call in `pngpread.c`), so it decodes the samples differently. [seq]
   accepts it under the same opt-in only when the application called `png_set_sig_bytes`
   with 3 or more, so that libpng did not set `PNG_HAVE_PNG_SIGNATURE` (`pngrutil.c:121-122`,
   `pngrutil.c:143-144`); they then undo it with `png_do_read_intrapixel` (`pngread.c:468-472`).
   When libpng reads the signature itself, [seq] refuses it ("Unknown filter method in IHDR" /
   "Invalid filter method in IHDR", `png.c:2105-2110`). The standard defines only filter method 0
   (`png-3.md §11.2.1`). [seq] [prog]; opt-in only. Sure. ([simple] never calls
   `png_permit_mng_features` or `png_set_sig_bytes`: no occurrence in `pngread.c` outside the
   `png_read_row` test at `pngread.c:467`, so the opt-in cannot happen there.)
5. **Dimensions are limited to 1,000,000 by default.** The standard allows up to 2^31-1
   (`png-3.md §11.2.1`). libpng: fatal "Invalid IHDR data" after "Image width exceeds user limit
   in IHDR" (`png.c:2010-2015`, `png.c:2034-2040`, `png.c:276-277`). Rejects what the standard
   allows; configurable (`png_set_user_limits`). All readers. Sure. (A 32-bit host also limits the
   width by memory, `png.c:1985-2008`.)
6. **A chunk before IHDR is accepted if libpng treats it as unknown**: an unknown ancillary
   chunk, or `acTL`/`fcTL`/`fdAT` (`pngrutil.c:3132-3136` runs before the "missing IHDR" test
   at `pngrutil.c:3142-3144`). `png-3.md §11.2.1` and `§5.6`: IHDR shall be first. Accepts. [seq]
   [prog]; [simple] too (header phase). Sure.
7. **PLTE entries beyond `2^bit_depth` in a colour type 3 image are dropped silently** instead of
   being an error (`pngrutil.c:1033-1041`; standard `png-3.md §11.2.2`). Accepts. All. Sure.
8. **Empty or odd PLTE and tRNS/bKGD before PLTE.** (a) A zero-length PLTE is fatal "Invalid
   palette" for every colour type (`pngset.c:777-785`); for colour types 2 and 6 the standard lets
   a decoder ignore an invalid PLTE (`png-3.md §13.1`). Rejects. (b) A PLTE in a grey or
   grey-alpha image is a benign error and ignored (`pngrutil.c:1004-1006`, `pngrutil.c:1074-1077`),
   so the image decodes; the standard says it shall not appear (`png-3.md §11.2.2`). Accepts.
   (c) A tRNS or bKGD *before* PLTE in a colour type 2 or 6 image is accepted, and then **the later
   PLTE is dropped** (`pngrutil.c:1021-1025`) although the standard puts both after PLTE
   (`png-3.md §5.6`). Accepts, and the order decides which chunk survives. (d) PLTE with a bad CRC
   in a colour type 2/6 image is **used** after a warning (`pngrutil.c:1049-1063`). Accepts. All.
   Sure.
9. **IDAT chunks that are not consecutive.** The standard requires the IDAT chunks to be
   consecutive (`png-3.md §11.2.3`). What each reader does with a non-IDAT chunk between IDATs
   (call the chunks after it "late IDATs"):
   - [seq] and [simple], rows still missing: fatal "Not enough image data" at the `png_read_row`
     that needs more input (`pngrutil.c:4201-4210`), whatever the intervening chunk is.
   - [seq], all rows read, then `png_read_end`: the intervening chunk, and the late
     IDAT, are met by `png_read_end` (after `png_read_finish_IDAT` has set
     `PNG_FLAG_ZSTREAM_ENDED`, `pngread.c:690-692`, `pngrutil.c:4337-4341`, unless the
     application set IDAT's handling to unknown, `pngread.c:690-691`). The intervening chunk sets
     `PNG_HAVE_CHUNK_AFTER_IDAT` (`pngread.c:709-713`); the late IDAT is then **benign** "..Too many
     IDATs found" (`pngread.c:744-749`, the flag is set) and its data is skipped
     (`pngread.c:751`). So with the default benign-as-warning the file decodes, the late IDAT
     being ignored. A **consecutive extra IDAT** (no chunk between it and the last IDAT, stream
     ended) is skipped with **no message at all** (`length > 0 && !ZSTREAM_ENDED` is false and
     the flag is clear). An IDAT with data that meets a stream that has **not** ended is reported
     ("..Too many IDATs found") only if `png_read_finish_IDAT` did not run, that is when the
     application gave IDAT a non-default handling (`pngread.c:690-691`); that branch uses the
     one-dot message ".Too many IDATs found" (`pngread.c:725-731`).
   - [prog]: a consecutive extra IDAT never reaches `png_push_read_chunk`: `png_push_read_IDAT`
     reads the next header itself and keeps going in IDAT mode when it is an IDAT
     (`pngpread.c:408-431`), so its data goes to `png_process_IDAT_data`; with the stream ended
     the loop does not run and the whole chunk gives warning "Extra compression data in IDAT"
     (`pngpread.c:603-605`). No benign error. A **late IDAT after a non-IDAT chunk** does reach
     `png_push_read_chunk` (`pngpread.c:181-288`), since the non-IDAT header was handed over
     (`pngpread.c:420-428`): it sets `PNG_HAVE_CHUNK_AFTER_IDAT` since `PNG_AFTER_IDAT` is set (`pngpread.c:205-206`), so it
     is not skipped even when empty (`pngpread.c:221-224`), and `PNG_AFTER_IDAT` makes it
     **benign** "Too many IDATs found" (`pngpread.c:227-229`: unconditional in this case, one
     dot less than [seq]'s message, no `..`). It then re-enters IDAT mode, **calls the info
     callback a second time** (`pngpread.c:273`; `png_push_have_info` has no once-only guard,
     `pngpread.c:884-888`) and resets `zstream.avail_out`/`next_out` (`pngpread.c:274-277`); its
     data is then dropped with "Extra compression data in IDAT" (the stream has ended,
     `pngpread.c:603-605`). Uncertain: not run.
   - [simple]: never reads after the last row (`pngread.c:3125`), so late IDATs are never seen.
   Rejects what the standard forbids in the missing-rows case, accepts (and ignores) the late
   IDAT otherwise. Sure about the conditions, which are read from the code; not run.
10. **IEND with data and IEND CRC.** IEND with a non-empty data field is a benign error (accepted,
    `pngrutil.c:1098-1099`); `png-3.md §11.2.4` says the field is empty. A bad IEND CRC is a warning
    only (`pngrutil.c:1101`); the standard allows a fatal error (`png-3.md §13.1`). Accepts. All
    that read IEND. Sure.
11. **Data after IEND, and a missing IEND.** Nothing after IEND is read (`pngread.c:756`,
    `pngpread.c:131-136`): the standard says IEND is the last chunk (`png-3.md §5.6`), a decoder may
    ignore the rest, so accepted. A datastream that ends before IEND: [seq] with `png_read_end`:
    fatal "Read Error" (`pngrio.c:62`); [seq] without `png_read_end` and [simple]: no error;
    [prog]: no error, no end callback. Accepts (`png-3.md §11.2`: a valid stream ends with IEND).
    Sure.
12. **APNG chunks are unknown chunks.** `acTL`, `fcTL`, `fdAT` are skipped, never validated
    (`pngrutil.c:2975-2982`); `png-3.md §11.3.6`, `png-3.md §13.1` ("decoders shall treat
    out-of-order APNG chunks as an error") do not apply to libpng, which decodes the default image.
    Accepts, and decodes the static image only. All. Sure.
13. **eXIf may follow the IDATs.** Table 7 puts eXIf before IDAT (`png-3.md §5.6`); the row has
    no `pos_before` (`pngrutil.c:3066`), so [seq] accepts it in `png_read_end`. Accepts. All that
    read past the IDATs. Sure.
14. **bKGD values with unused high bits are rejected, not masked.** The standard: decoders must
    mask them (`png-3.md §11.3.4.1`). libpng: benign "invalid gray level" or "invalid color"
    for depth 8 or less (`pngrutil.c:1849-1872`); the chunk is dropped. Rejects what the standard
    allows. All. Sure.
15. **cHRM values above 2^31-1 are accepted.** cHRM values are PNG four-byte unsigned integers
    (`png-3.md §11.3.2.1`), limited to 0..2^31-1 (`png-3.md §7.1`). libpng reads each with
    `png_get_int_32_checked`, which accepts every top-bit-set value but 0x80000000
    (`pngrutil.c:1216-1232`, `pngrutil.c:1256-1259`), and `png_set_cHRM_fixed` stores them as
    negative `png_fixed_point`s with no range check (`pngset.c:39-62`). Accepts what the standard
    forbids; valid values are decoded as the standard says. All readers. Sure.
16. **pHYs values and unit are not checked.** `png_handle_pHYs` stores `res_x` and `res_y` from
    `png_get_uint_32` with no 2^31-1 check and any unit byte (`pngrutil.c:2096-2115`,
    `pngset.c:734-746`). `png-3.md §11.3.4.3` makes the values PNG four-byte unsigned integers
    (0..2^31-1, `png-3.md §7.1`) and defines only units 0 and 1. Accepts what the standard
    forbids. All readers. Sure.
17. **Keywords and names are not validated.** tEXt keywords have no length or character check
    (`pngrutil.c:2429-2433`); zTXt, iTXt, iCCP keywords are checked only for length 1-79
    (`pngrutil.c:2506`, `pngrutil.c:2619`, `pngrutil.c:1368-1372`); sPLT names, language tags and
    translated keywords not at all (`pngrutil.c:1612-1618`, `pngrutil.c:2637-2660`). The standard:
    printable Latin-1 and single inner spaces, 1-79 bytes, sPLT names unique, sPLT sample depth 8
    or 16, BCP 47 tags (`png-3.md §11.3.3.1`, `png-3.md §11.3.4.4`, `png-3.md §11.3.3.4`). Accepts.
    All. Sure. (Writing does check keywords, `pngwutil.c:1151`; out of scope.)
18. **Memory limits that the standard does not have**: ancillary chunk data over 8,000,000 bytes
    and decompressed text or profiles over that, and more than 998 text and sPLT chunks, are
    dropped (section 5.4). Rejects what the standard allows. All. Sure for the default numbers
    (`pnglibconf.h.prebuilt`, uncitable subdirectory); the values change with
    `png_set_chunk_malloc_max` and `png_set_chunk_cache_max`.
19. **zTXt/iCCP etc. trailing data**: `png-3.md §10.3` says compressed text streams are not split
    across chunks; libpng accepts extra bytes after the zlib stream as a warning (benign) and
    stores the text (`pngrutil.c:795`): Accepts. Sure.
20. **Image data too long or too short.** Too much compressed or decompressed data after the last
    row is benign / a warning, the image is kept ("Extra compressed data", "Too much image data",
    `pngrutil.c:4285`, `pngrutil.c:4311-4313`; [prog] `pngpread.c:570-581`). Too little: fatal
    in [seq] "Not enough image data" (`pngrutil.c:4210`, `pngrutil.c:4310`) but **silent in
    [prog]** when the zlib stream ends early (section 4.5): the standard calls missing data an
    error (`png-3.md §13.1`, "unexpected end-of-stream"). [prog]: accepts; [seq]: consistent.
    Sure about the code; the [prog] case not run.
21. **zlib trailer and truncated streams.** A zlib stream without its end marker and Adler-32:
    [seq] error only if no input is left (`pngrutil.c:4207-4210`), otherwise accepted; [prog]
    fatal "Not enough compressed data" if the next chunk is not IDAT (`pngpread.c:422-426`), or
    accepted if the application stops there. `png-3.md §10.1` requires the check value. Accepts.
    Uncertain: depends on zlib's consumption; not run.
22. **[prog] turns invalid deflate data into a benign "ADLER32 mismatch" and stops silently**
    (`pngpread.c:559-560`), while [seq] is fatal (`pngrutil.c:4294`). Accepts the corrupt image
    in [prog]. Sure.
23. **Out-of-range palette indexes** are not altered; libpng counts and reports them only at
    `png_read_end` ([seq], benign; `pngread.c:696-699`), never in [prog] or [simple].
    `png-3.md §11.2.2` calls it an error and `png-3.md §13.1` requires opaque black. The
    expansion code reads a zero-filled table, which is black (`pngset.c:813-818`), so the
    displayed result is as required when the application asks for expansion. Uncertain (see
    section 3.2).
24. **Ancillary CRC errors are warnings by default** and the chunk is dropped
    (`pngrutil.c:345-348`); the standard allows a decoder to treat a CRC mismatch as fatal or not
    (`png-3.md §13.1`): consistent. Listed because the manual states the opposite
    (`libpng-manual.txt:485`).

## 7. Notes on the task's own wording, and sources that disagree

- `png_check_chunk_name` and `png_check_chunk_length` (named by the task) do not exist in 1.6.59:
  the name check is the static `check_chunk_name` (`pngrutil.c:153-177`, called at
  `pngrutil.c:214`), the length check is split between `png_get_uint_31` (`pngrutil.c:197`) and
  the `read_chunks` table in `png_handle_chunk` (section 2.2).
- `libpng-manual.txt:485-486` (ancillary default is error/quit) and `libpng-manual.txt:471-473`
  (CRC action also governs Adler-32) disagree with the code: section 1.2.
- `png.h` calls the `PNG_HAVE_*` modes application-visible (`png.h:638-644`) for
  `png_set_unknown_chunk_location`; the others are in `pngpriv.h:640-653`.
- `png-3.md` has lost Table 6 and Table 7 (`[TABLE]`) and the bodies of a few other tables
  (tRNS, sBIT, bKGD): the ordering table of section 2.3 was read from `standard/png-3.html`.
- Lines I could not verify by reading are marked "uncertain"; none was run.
