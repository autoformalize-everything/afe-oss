# libpng 1.6.59: the writing API

Maintained by the task `libpng/surface-area/write`. It documents everything defined in
`pngwrite.c`, `pngwtran.c`, `pngwutil.c` and `pngwio.c` (the writer), as the C code in
`upstream/` (libpng v1.6.59, commit `cd952f4`) behaves, not as `png.h` or
`libpng-manual.txt` describe it: where they disagree the code wins and the difference is noted
("Discrepancy"). Citations are `file.c:LINE` of `upstream/`; `png-3.md` section citations (as in `png-3.md §11.2.1`) are into
`standard/png-3.md`. Anything not read or not run is marked **uncertain**.

The names of this part are in the inventory `docs/surface-area.json`: 75 functions, of which 40
are public (declared in `png.h`) and 35 are *exported internals* (non-`static`, declared in
`pngpriv.h`, not part of the public API, not callable from a program linked against a shared
libpng; they are documented because the Lean mirror of the writer follows their structure).
`static` functions are documented in "Static helpers" where they matter.

Where this document says "the reader" it means `read.md`; `core.md` documents `png.c`,
`pngset.c`, `pngget.c`, `pngmem.c`, `pngerror.c`, `pngtrans.c` (the setters `png_set_IHDR`,
`png_set_text`, `png_set_packing`, ... that fill `png_info` and `png_struct` before writing), and
`types.md` the types and macros (`png_struct`, `png_info`, `png_color`, ...).

## 0. Conventions and the default build

### 0.1 Error kinds

All errors below are raised through `png_ptr`'s handlers. None of them returns to the caller
except warnings and the "app" kinds when they are configured as warnings.

| Kind | Call | Effect |
|---|---|---|
| fatal error | `png_error(png_ptr, msg)` | calls `png_ptr->error_fn(png_ptr, msg)`; if that is NULL or returns, `png_default_error`, which prints to `stderr` and calls `png_longjmp(png_ptr, 1)` (`pngerror.c:39-47`, `pngerror.c:657-669`). It never returns. With the default handler and no `setjmp` armed the program aborts. |
| warning | `png_warning(png_ptr, msg)` | calls `png_ptr->warning_fn` if set, else `png_default_warning`; returns (`pngerror.c:177-186`). Compiled out with `PNG_WARNINGS_SUPPORTED` off. |
| benign error | `png_benign_error` | warning if `PNG_FLAG_BENIGN_ERRORS_WARN` is set in `png_ptr->flags`, else `png_error` (`pngerror.c:307-335`). **The write struct does not set the flag by default**: `png_create_write_struct_2` sets it only under `PNG_BENIGN_WRITE_ERRORS_SUPPORTED` (`pngwrite.c:596-601`), which is *off* in the default build (`scripts/pnglibconf.h.prebuilt:24`). So in the default build a benign error raised by the writer is a **fatal error**, unless the application calls `png_set_benign_errors(png_ptr, 1)` (`pngset.c:1926-1943`). The only writer use is `png_write_end` (`pngwrite.c:405`). |
| app warning | `png_app_warning` | warning if `PNG_FLAG_APP_WARNINGS_WARN`, else `png_error` (`pngerror.c:338-348`). `png_create_write_struct_2` sets that flag when `PNG_RELEASE_BUILD` (`pngwrite.c:606-608`); `PNG_RELEASE_BUILD` is true because `PNG_LIBPNG_BUILD_BASE_TYPE` is `PNG_LIBPNG_BUILD_STABLE` (4) which is `>= PNG_LIBPNG_BUILD_RC` (3) (`pngpriv.h:446-448`, `png.h:310`). So in the default build an app warning is a **warning**. |
| app error | `png_app_error` | warning if `PNG_FLAG_APP_ERRORS_WARN`, else `png_error` (`pngerror.c:351-361`). Nothing in the write struct sets that flag except `png_set_benign_errors(png_ptr, 1)` (`pngset.c:1937-1938`), so an app error is a **fatal error** in the default build. |
| chunk error | `png_chunk_error` etc. | the writer calls none of the `png_chunk_*` functions (searched `pngwrite.c`, `pngwutil.c`, `pngwtran.c`, `pngwio.c`); they are documented in `core.md`. |

`png_set_benign_errors(png_ptr, allowed)` toggles all three flags together (`pngset.c:1937-1942`).
The simplified write API calls `png_set_benign_errors(png_ptr, 0)` when `PNG_BENIGN_ERRORS_SUPPORTED`
is defined (`pngwrite.c:2013-2016`), which *clears* `PNG_FLAG_APP_WARNINGS_WARN`: inside
`png_image_write_*` every app warning is therefore a fatal error (reported through `png_safe_error`).

"Returns after an error?": `png_error` never returns. A function documented as "warns and
returns" returns normally and writes nothing for that chunk.

### 0.2 Build configuration

The default build (CMake with `scripts/pnglibconf.h.prebuilt`, `docs/README.md`) defines every
`PNG_WRITE_*_SUPPORTED` macro listed in `scripts/pnglibconf.h.prebuilt:135-182`, plus
`PNG_STDIO_SUPPORTED`, `PNG_USER_MEM_SUPPORTED`, `PNG_IO_STATE_SUPPORTED`,
`PNG_MNG_FEATURES_SUPPORTED`, `PNG_SET_UNKNOWN_CHUNKS_SUPPORTED`,
`PNG_SIMPLIFIED_WRITE_SUPPORTED` (with `_STDIO`, `_AFIRST`, `_BGR`), `PNG_INFO_IMAGE_SUPPORTED`,
`PNG_FIXED_POINT_SUPPORTED`, `PNG_FLOATING_POINT_SUPPORTED`, `PNG_CONVERT_tIME_SUPPORTED`,
`PNG_BENIGN_ERRORS_SUPPORTED`, `PNG_WARNINGS_SUPPORTED`. Not defined by default:
`PNG_BENIGN_WRITE_ERRORS_SUPPORTED` (`pnglibconf.h.prebuilt:24`, commented out) and
`PNG_WRITE_FLUSH_AFTER_IEND_SUPPORTED` (absent). Everything below describes the default build;
the macro that removes each function is given in its entry (a function whose file-level guard is
only `PNG_WRITE_SUPPORTED` is removed by turning writing off, which removes the whole writer).

Defaults of the compression parameters: `PNG_ZBUF_SIZE` 8192, `PNG_Z_DEFAULT_COMPRESSION` -1,
`PNG_Z_DEFAULT_STRATEGY` 1 (`Z_FILTERED`), `PNG_Z_DEFAULT_NOFILTER_STRATEGY` 0
(`Z_DEFAULT_STRATEGY`), `PNG_TEXT_Z_DEFAULT_COMPRESSION` -1, `PNG_TEXT_Z_DEFAULT_STRATEGY` 0
(`pnglibconf.h.prebuilt:219-229`).

### 0.3 The `png_struct` / `png_info` fields the writer uses

`png_struct` fields set by `png_write_IHDR`: `width`, `height`, `bit_depth`, `color_type`,
`interlaced`, `filter_type` (under `PNG_MNG_FEATURES_SUPPORTED`), `compression_type`, `channels`,
`pixel_depth`, `rowbytes`, `usr_width`, `usr_bit_depth`, `usr_channels` (`pngwutil.c:812-827`).
Writer-private state: `mode`, `flags`, `row_number`, `pass`, `num_rows`, `row_buf`, `prev_row`,
`try_row`, `tst_row`, `do_filter`, `zstream`, `zowner`, `zbuffer_list`, `zbuffer_size`,
`zlib_level`, `zlib_method`, `zlib_window_bits`, `zlib_mem_level`, `zlib_strategy`,
`zlib_text_*` (same five), `zlib_set_*` (same five), `flush_dist`, `flush_rows`, `write_row_fn`,
`write_user_transform_fn`, `write_data_fn`, `output_flush_fn`, `io_ptr`, `io_state`, `crc`,
`chunk_name`, `num_palette`, `num_palette_max`, `transformations`, `shift`, `mng_features_permitted`,
`sig_bytes`. The writer reads from `png_info`: `width`, `height`, `bit_depth`, `color_type`,
`compression_type`, `filter_type`, `interlace_type`, `valid`, `palette`, `num_palette`,
`trans_alpha`, `num_trans`, `trans_color`, `background`, `sig_bit`, `gamma`, `cHRM`,
`rendering_intent`, `iccp_name`, `iccp_profile`, `iccp_proflen`, `cicp_*`, `maxCLL`, `maxFALL`,
`mastering_*`, `exif`, `num_exif`, `hist`, `x_offset`, `y_offset`, `offset_unit_type`, `pcal_*`,
`scal_*`, `x_pixels_per_unit`, `y_pixels_per_unit`, `phys_unit_type`, `mod_time`, `splt_palettes`,
`splt_palettes_num`, `text`, `num_text`, `unknown_chunks`, `unknown_chunks_num`, `row_pointers`.

**The writer modifies the `png_info` it is given**, although `png_write_info` takes a
`png_const_inforp`: `png_write_info` rewrites `trans_alpha[j]` in place when `PNG_INVERT_ALPHA` is
set (`pngwrite.c:246-261`) and rewrites `text[i].compression` to `PNG_TEXT_COMPRESSION_NONE_WR`
(-3) or `PNG_TEXT_COMPRESSION_zTXt_WR` (-2) as each text chunk is written
(`pngwrite.c:340-344`, `pngwrite.c:357-358`, `pngwrite.c:371-372`); `png_write_end` does the
same (`pngwrite.c:438-444`, `pngwrite.c:454-455`, `pngwrite.c:467-468`). Both are possible only
because the pointees (`trans_alpha`, `text`) are reached through non-const pointers.

## 1. The writing sequence

### 1.1 The `mode` bits

`png_ptr->mode` bits the writer reads or sets (`png.h:642-644`, `pngpriv.h:640-655`):

| Bit | Value | Set by | Meaning |
|---|---|---|---|
| `PNG_HAVE_IHDR` | 0x01 | `png_write_IHDR` (`pngwutil.c:851`, by *assignment*, see below) | IHDR written |
| `PNG_HAVE_PLTE` | 0x02 | `png_write_PLTE` (`pngwutil.c:911`) | PLTE written |
| `PNG_HAVE_IDAT` | 0x04 | `png_compress_IDAT` when the first IDAT chunk goes out (`pngwutil.c:1008`, `pngwutil.c:1057`) | at least one IDAT written |
| `PNG_AFTER_IDAT` | 0x08 | `png_compress_IDAT` at `Z_FINISH` (`pngwutil.c:1057`); `png_write_end` (`pngwrite.c:487`) | all IDAT written |
| `PNG_HAVE_IEND` | 0x10 | `png_write_IEND` (`pngwutil.c:1079`) | IEND written |
| `PNG_WROTE_tIME` | 0x200 | `png_write_info` (`pngwrite.c:313`) | tIME already written (so `png_write_end` skips it) |
| `PNG_WROTE_INFO_BEFORE_PLTE` | 0x400 | `png_write_info_before_PLTE` (`pngwrite.c:218`) | signature + IHDR + pre-PLTE chunks written |
| `PNG_HAVE_PNG_SIGNATURE` | 0x1000 | `png_write_sig` when `sig_bytes < 3` (`pngwutil.c:81-82`) | the signature (its first bytes) was written |
| `PNG_WROTE_eXIf` | 0x4000 | `png_write_info` (`pngwrite.c:275`) | eXIf already written |
| `PNG_IS_READ_STRUCT` | 0x8000 | never in the writer | stays 0 on a write struct |

`png_write_IHDR` sets `png_ptr->mode = PNG_HAVE_IHDR` (`pngwutil.c:851`): an assignment, not
`|=`, so it clears `PNG_HAVE_PNG_SIGNATURE` that `png_write_sig` had just set, and any other bit
(the comment there says "not READY_FOR_ZTXT"). The filter-64 test inside `png_write_IHDR` runs
before that assignment, so it still sees the signature bit (`pngwutil.c:786-798`).
`PNG_HAVE_CHUNK_HEADER`, `PNG_HAVE_CHUNK_AFTER_IDAT` are reader bits and are not used by the writer.

### 1.2 Legal order of calls

```
png_create_write_struct[_2]            -> png_ptr  (mode 0)
png_create_info_struct                 -> info_ptr (core.md)
png_set_write_fn | png_init_io         (I/O must be set before the first byte is written)
[ png_set_filter, png_set_compression_*, png_set_text_compression_*, png_set_flush,
  png_set_write_status_fn, png_set_write_user_transform_fn, png_set_sig_bytes,
  png_permit_mng_features, png_set_unknown_chunk_location ... ]
png_set_IHDR, png_set_PLTE, png_set_tRNS, png_set_text, ...     (fill info_ptr; core.md)
png_write_info(png_ptr, info_ptr)      -> signature, IHDR, chunks before IDAT
[ png_set_packing, png_set_shift, png_set_swap, png_set_bgr, png_set_swap_alpha,
  png_set_invert_alpha, png_set_filler, png_set_invert_mono, png_set_packswap,
  png_set_interlace_handling ]         (after png_write_info; see 1.5)
png_write_row ...  (or png_write_rows, or png_write_image)
png_write_end(png_ptr, info_ptr)       -> trailing chunks, IEND
png_destroy_write_struct(&png_ptr, &info_ptr)
```

What the code enforces (everything else is *not* checked):

* `png_write_row`, on a call that finds `row_number == 0 && pass == 0` (the first call), raises
  `png_error(png_ptr, "png_write_info was never called before png_write_row")` unless
  `PNG_WROTE_INFO_BEFORE_PLTE` is set (`pngwrite.c:758-763`); otherwise it calls
  `png_write_start_row` (`pngwrite.c:802`). It performs no other state check.
* `png_write_end` raises `png_error(png_ptr, "No IDATs written into file")` if `PNG_HAVE_IDAT` is
  not set (`pngwrite.c:399-400`). `PNG_HAVE_IDAT` is set as soon as the *first IDAT chunk is
  emitted* (`pngwutil.c:1008`), which happens when `zbuffer_size` (default 8192) bytes of
  compressed data are ready or at `Z_FINISH` (`pngwutil.c:992-1008`, `pngwutil.c:1039-1060`). So the
  error catches a missing row only for images small enough that nothing was emitted before the last
  row; for a larger image that is short of rows `png_write_end` succeeds and writes `IEND` after an
  unfinished zlib stream (read from the code, not run).
* `png_write_info` raises `"Valid palette required for paletted images"` when `color_type` is
  `PNG_COLOR_TYPE_PALETTE` and `PNG_INFO_PLTE` is not in `info_ptr->valid`
  (`pngwrite.c:240-241`).
* There is **no check** that `png_write_info` is called once, that it is not called after rows,
  that `png_write_row` is called exactly `height` times (verified by running: two extra rows after
  the image was complete each produced a further one-chunk IDAT stream, no warning, no error), or
  that `png_write_end` is not called twice. `png_write_info` called twice writes nothing the second
  time because of `PNG_WROTE_INFO_BEFORE_PLTE` for the part before PLTE (`pngwrite.c:90`), but
  writes PLTE and everything after it again (`pngwrite.c:236-383`).

A longjmp out of any call (via `png_error`) leaves `png_ptr` in an undefined state: the only
valid next call is `png_destroy_write_struct`.

### 1.3 What the sequence writes, in order

`png_write_info_before_PLTE` (`pngwrite.c:82-220`), then `png_write_info` (`pngwrite.c:222-384`),
then IDAT chunks as rows are written, then `png_write_end` (`pngwrite.c:391-504`). The chunk order
of a datastream written with everything set (run against a build of this tree, a palette image
with these in `info_ptr`; `iCCP` and the part after IDAT are from the code, not from the run):

```
signature
IHDR
unknown chunks with location PNG_HAVE_IHDR          (pngwrite.c:140)
sBIT  cLLI  mDCV  cICP  iCCP  sRGB  gAMA  cHRM      (pngwrite.c:152-216)
PLTE                                                (pngwrite.c:236-238)
tRNS  bKGD  eXIf  hIST  oFFs  pCAL  sCAL  pHYs  tIME  sPLT   (pngwrite.c:243-321)
tEXt/zTXt/iTXt, in the order of info_ptr->text[]   (pngwrite.c:323-379)
unknown chunks with location PNG_HAVE_PLTE         (pngwrite.c:382)
IDAT ...                                            (png_write_row / png_compress_IDAT)
[tIME if not already written]  [text chunks not yet written]  [eXIf if not yet written]
unknown chunks with location PNG_AFTER_IDAT         (pngwrite.c:414-484)
IEND                                                (pngwrite.c:490)
```

Each chunk is written only if its flag is in `info_ptr->valid` (`PNG_INFO_*`, `png.h:730-761`)
(text chunks: if `num_text > 0`; unknown chunks: if `unknown_chunks_num != 0`), and only if the
corresponding `PNG_WRITE_<chunk>_SUPPORTED` is defined. Chunk order against the standard:
`png-3.md §5.6` gives the ordering constraints as lattice diagrams (figures, not text; this
document does not restate them). The writer puts `sBIT`, `cLLI`, `mDCV`, `cICP`, `iCCP`, `sRGB`,
`gAMA`, `cHRM` before `PLTE`, the others after `PLTE` and before `IDAT`, and `tIME`, text, `eXIf`
may follow `IDAT` (an `eXIf` after `IDAT` does not conform: the standard places it before `IDAT`,
see 8.16). Note that `iCCP` and `sRGB` are both written if both are valid in `info_ptr`
(the colour-space setters in `core.md`, not the writer, decide whether both can be valid); the
comments call the order "priority 4..1" (`pngwrite.c:156-165`).

### 1.4 `mode` after each step

| After | `mode` (default build, no signature suppression) |
|---|---|
| `png_create_write_struct` | 0 |
| `png_write_sig` | `PNG_HAVE_PNG_SIGNATURE` |
| `png_write_IHDR` | `PNG_HAVE_IHDR` |
| `png_write_info_before_PLTE` | `PNG_HAVE_IHDR \| PNG_WROTE_INFO_BEFORE_PLTE` |
| `png_write_PLTE` | `\| PNG_HAVE_PLTE` |
| `png_write_info` | `\| PNG_WROTE_eXIf`, `\| PNG_WROTE_tIME` if those chunks were in `valid` |
| first IDAT chunk out (inside some `png_write_row`) | `\| PNG_HAVE_IDAT` |
| last row of the last pass done | `\| PNG_AFTER_IDAT` (set also by `png_write_end`) |
| `png_write_IEND` | `\| PNG_HAVE_IEND` |

`png_write_flush` and `png_write_row` do not otherwise touch `mode`.

### 1.5 Transforms must be requested after `png_write_info`

The `png_set_*` transforms (section 9) are normally called **after** `png_write_info`, which is
the reverse of the reader: `png_write_info` writes the IHDR from `info_ptr`, the transforms
change what the *application* supplies, not what is written (`pngwrite.c:2083-2087` says so).
`png_write_png` (`pngwrite.c:1406-1527`) and the simplified API do the same. A transform set before
`png_write_info` is not lost, but `png_write_info` itself looks at `PNG_INVERT_ALPHA` to invert
`trans_alpha` (`pngwrite.c:246-261`); a transform requested after it is therefore *not* applied to
the tRNS chunk (observable consequence: `png_write_png` with `PNG_TRANSFORM_INVERT_ALPHA` does not
invert the palette alpha, because the transform is set at `pngwrite.c:1511-1513`, after
`png_write_info` at `pngwrite.c:1422`).

## 2. Output callbacks (`pngwio.c`)

### `png_set_write_fn`

```c
void png_set_write_fn(png_structrp png_ptr, png_voidp io_ptr,
    png_rw_ptr write_data_fn, png_flush_ptr output_flush_fn);
```

Defined `pngwio.c:120-166`. Installs the output callbacks. Public. Removed with writing
(`PNG_WRITE_SUPPORTED`); the flush half only exists under `PNG_WRITE_FLUSH_SUPPORTED`.

* `png_ptr`: a write struct; NULL returns silently (`pngwio.c:124-125`).
* `io_ptr`: stored in `png_ptr->io_ptr` (`pngwio.c:127`); may be NULL; libpng never dereferences it
  except through the default callbacks and never frees it (the application owns it, and it must
  stay valid until `png_destroy_write_struct`/`png_write_end` has finished).
* `write_data_fn` (`png_rw_ptr` = `void (*)(png_structp, png_bytep, size_t)`, `png.h:790-791`):
  called with the data, which it **must not change** (`pngwio.c:34`; the const is cast away) and a
  length that may be tiny (a chunk header is 8 bytes, a CRC 4). It must `png_error` on failure; it
  has no return value. NULL means `png_default_write_data` (an `fwrite` to `io_ptr` as `FILE *`)
  when `PNG_STDIO_SUPPORTED` (default), else the field is set to NULL and the first write raises
  `"Call to NULL write function"` (`pngwio.c:129-137`).
* `output_flush_fn` (`png_flush_ptr` = `void (*)(png_structp)`): NULL means `png_default_flush`
  (`fflush(io_ptr)`) under `PNG_WRITE_FLUSH_SUPPORTED` and `PNG_STDIO_SUPPORTED`
  (`pngwio.c:139-153`); not an error. If `PNG_WRITE_FLUSH_SUPPORTED` is off the argument is
  ignored (`PNG_UNUSED`).
* **Warning**: if `png_ptr->read_data_fn != NULL` (only possible if the struct was also used with
  `png_set_read_fn`) it is set to NULL and `png_warning("Can't set both read_data_fn and
  write_data_fn in the same structure")` is raised (`pngwio.c:155-164`, `PNG_READ_SUPPORTED`).
* Never raises `png_error`. Returns nothing. Reads/writes `io_ptr`, `write_data_fn`,
  `output_flush_fn`, `read_data_fn`.
* `png_create_write_struct_2` calls it with `(NULL, NULL, NULL)` (`pngwrite.c:614`), so after
  creation the default callbacks are installed with `io_ptr == NULL`; an application using
  `FILE *` must call `png_init_io` (`png.c:708`, `core.md`) which stores `io_ptr`. Calling
  `png_write_info` with the default callback and `io_ptr == NULL` is `fwrite(…, NULL)`:
  undefined behaviour in C (uncertain how the C library reacts; typically a crash).

### `png_write_data` (exported internal)

```c
void png_write_data(png_structrp png_ptr, png_const_bytep data, size_t length);
```

`pngwio.c:31-41`. **Not public API** (declared in `pngpriv.h`). The only path by which bytes leave
the writer. Calls `png_ptr->write_data_fn(png_ptr, (png_bytep)data, length)`; if the pointer is
NULL, `png_error(png_ptr, "Call to NULL write function")` (`pngwio.c:35-40`). `png_ptr` is not
checked for NULL. Does not itself compute CRCs or set `io_state` (its callers do).

### `png_default_write_data` (exported internal)

```c
void PNGCBAPI png_default_write_data(png_structp png_ptr, png_bytep data, size_t length);
```

`pngwio.c:49-61`, under `PNG_STDIO_SUPPORTED`. Not public API (a callback value, not declared in
`png.h`). Returns silently if `png_ptr == NULL`; otherwise `fwrite(data, 1, length, (FILE *)io_ptr)`
and, if fewer than `length` bytes were written, `png_error(png_ptr, "Write Error")`
(`pngwio.c:54-60`). `length == 0` is a no-op that succeeds.

### `png_flush` (exported internal)

```c
void png_flush(png_structrp png_ptr);
```

`pngwio.c:69-74`, under `PNG_WRITE_FLUSH_SUPPORTED`. Not public API. Calls `output_flush_fn` if it
is not NULL. Called by `png_write_flush` (`pngwrite.c:967-982`), and by `png_write_end` only when
`PNG_WRITE_FLUSH_AFTER_IEND_SUPPORTED` is defined, which it is not by default
(`pngwrite.c:499-503`).

### `png_default_flush` (exported internal)

```c
void PNGCBAPI png_default_flush(png_structp png_ptr);
```

`pngwio.c:77-87`, under `PNG_WRITE_FLUSH_SUPPORTED` and `PNG_STDIO_SUPPORTED`. Not public API. NULL
`png_ptr`: returns. Otherwise `fflush((FILE *)io_ptr)`; the result is ignored, never an error.

## 3. Creating and destroying a write struct (`pngwrite.c`)

### `png_create_write_struct`

```c
png_structp png_create_write_struct(png_const_charp user_png_ver, png_voidp error_ptr,
    png_error_ptr error_fn, png_error_ptr warn_fn);
```

`pngwrite.c:543-554`. Public. With `PNG_USER_MEM_SUPPORTED` (default) it is exactly
`png_create_write_struct_2(user_png_ver, error_ptr, error_fn, warn_fn, NULL, NULL, NULL)`
(`pngwrite.c:552-553`); without it, it calls `png_create_png_struct` directly and the rest of the
body is shared (`pngwrite.c:548-550`). Parameters and results as below.

### `png_create_write_struct_2`

```c
png_structp png_create_write_struct_2(png_const_charp user_png_ver, png_voidp error_ptr,
    png_error_ptr error_fn, png_error_ptr warn_fn, png_voidp mem_ptr,
    png_malloc_ptr malloc_fn, png_free_ptr free_fn);
```

`pngwrite.c:557-618`; only with `PNG_USER_MEM_SUPPORTED`. Public.

* `user_png_ver`: the application's `PNG_LIBPNG_VER_STRING`. The first two dot-separated fields
  are compared with the library's (`png_user_version_check`, `png.c:206-253`); NULL or a mismatch
  makes `png_create_png_struct` issue a warning ("Application built with libpng-X but running with
  Y", through `warn_fn` if given) and return NULL.
* `error_ptr`: stored for the handlers (`png_get_error_ptr`); not interpreted, not freed.
* `error_fn`, `warn_fn`: `void (*)(png_structp, png_const_charp)`; either may be NULL (defaults:
  print to `stderr`; the default error handler longjmps). An error handler must not return;
  if it does, `png_default_error` runs (`pngerror.c:39-47`).
* `mem_ptr`, `malloc_fn`, `free_fn`: user allocator. When `malloc_fn` is NULL the C `malloc`/`free`
  are used. `malloc_fn(png_ptr, size)` is called for every allocation made *through this struct*
  (`png_malloc`, `png_malloc_base`, `png_calloc`: the rows, `zbuffer_list`, `try_row`,
  `tst_row`, `prev_row`, the `png_control` of the simplified API, pCAL scratch); zlib's own
  allocation goes through `png_zalloc`/`png_zfree`, which use the same allocator
  (`png.c:339-340`); `png_create_info_struct` allocates the `png_info` through it too.
* Returns the new `png_structp`, owned by the application until `png_destroy_write_struct`, or
  NULL on: version mismatch, or allocation failure of the struct (`png.c:259-361`). No
  `png_error` can escape: during creation errors longjmp to a local buffer and the function
  returns NULL (`png.c:314-361`).
* Initial state (when not NULL; `png_struct` is zeroed first, `png.c:273`): `mode == 0`,
  `zbuffer_size = PNG_ZBUF_SIZE` (8192); `zlib_strategy = PNG_Z_DEFAULT_STRATEGY` (1);
  `zlib_level = PNG_Z_DEFAULT_COMPRESSION` (-1); `zlib_mem_level = 8`; `zlib_window_bits = 15`;
  `zlib_method = 8`; under `PNG_WRITE_COMPRESSED_TEXT_SUPPORTED` the five `zlib_text_*` fields get
  `PNG_TEXT_Z_DEFAULT_STRATEGY` (0), `PNG_TEXT_Z_DEFAULT_COMPRESSION` (-1), 8, 15, 8
  (`pngwrite.c:571-589`); `flags |= PNG_FLAG_APP_WARNINGS_WARN` if `PNG_RELEASE_BUILD`, which is
  true in the default build (`pngwrite.c:606-608`); `flags |= PNG_FLAG_BENIGN_ERRORS_WARN` only
  under `PNG_BENIGN_WRITE_ERRORS_SUPPORTED`, off by default (`pngwrite.c:596-601`);
  `png_set_write_fn(png_ptr, NULL, NULL, NULL)` is called (`pngwrite.c:614`). `do_filter` is 0
  (see 5.1), `transformations` 0, `usr_*` 0 until `png_write_IHDR`, `sig_bytes` 0,
  `user_width_max`/`user_height_max` are 1000000 (`png.c:276-277`); `png_write_IHDR` does not check them, `png_set_IHDR` does, through `png_check_IHDR` (`png.c:2012`, `png.c:2034`; `core.md`).
* Side effects: allocation of the `png_struct` through `malloc_fn` (`png_malloc_warn`).

The comment at `pngwrite.c:573-576` says `zlib_strategy` is "irrelevant because png_default_claim
… defaults it": the function is `png_deflate_claim` (`pngwutil.c:308-452`) and the field is
honoured only after `png_set_compression_strategy` (see 5.3).

### `png_destroy_write_struct`

```c
void png_destroy_write_struct(png_structpp png_ptr_ptr, png_infopp info_ptr_ptr);
```

`pngwrite.c:1036-1054`. Public.

* `png_ptr_ptr`: address of the application's `png_structp`; NULL, or `*png_ptr_ptr == NULL`,
  does nothing at all (silently: there is no `png_ptr` to report with; `pngwrite.c:1041-1045`,
  the comment at 1030-1034 explains).
* `info_ptr_ptr`: address of the application's `png_infop`, or NULL (then no info is freed); if
  `*info_ptr_ptr` is non-NULL it is freed with all data it owns (`png_free_data(…, PNG_FREE_ALL,
  -1)`, then zeroed and freed; `png.c:399-420`) and set to NULL.
* Then sets `*png_ptr_ptr = NULL` *before* freeing (`pngwrite.c:1049`), calls the static
  `png_write_destroy` (below) and `png_destroy_png_struct` (`pngmem.c:24-40`), which frees the
  struct and the jmp_buf. Never returns an error; frees only through `free_fn`.
* Not freed: `io_ptr`, `error_ptr`, `mem_ptr`, the `FILE`, data the application attached to the
  info with `png_data_freer` set to "don't free".
* May be called at any point, including after an error longjmp.

`png_write_destroy` (static, `pngwrite.c:986-1027`): `deflateEnd(&zstream)` if
`PNG_FLAG_ZSTREAM_INITIALIZED`; `png_free_buffer_list(zbuffer_list)`; frees `row_buf`; under
`PNG_WRITE_FILTER_SUPPORTED` frees `prev_row`, `try_row`, `tst_row`; under
`PNG_SET_UNKNOWN_CHUNKS_SUPPORTED` frees `chunk_list`; under `PNG_tRNS_SUPPORTED` frees the
`trans_alpha` copy; frees `palette`; leaves the error and memory handler fields alone.

### `png_free_buffer_list` (exported internal)

```c
void png_free_buffer_list(png_structrp png_ptr, png_compression_bufferp *list);
```

`pngwutil.c:455-473`. Not public API. Frees the linked list `*list` of compression buffers
(`png_compression_buffer`: `next` + `zbuffer_size` bytes, `pngstruct.h:58-65`) through
`png_free` and sets `*list = NULL`; `*list == NULL` is a no-op. `*list` itself (the pointer to the
head) is read unconditionally, so `list` must not be NULL.

## 4. The writing calls

### `png_write_info_before_PLTE`

```c
void png_write_info_before_PLTE(png_structrp png_ptr, png_const_inforp info_ptr);
```

`pngwrite.c:82-220`. Public. Writes the signature, IHDR and the chunks that must precede PLTE.

* NULL `png_ptr` or `info_ptr`: returns silently (`pngwrite.c:87-88`).
* If `PNG_WROTE_INFO_BEFORE_PLTE` is already set: does nothing (`pngwrite.c:90`). Otherwise, in
  order (details of each chunk in section 8):
  1. `png_write_sig` (`pngwrite.c:93`);
  2. under `PNG_MNG_FEATURES_SUPPORTED`: if the signature bit is set and
     `mng_features_permitted != 0`, `png_warning("MNG features are not allowed in a PNG
     datastream")` and `mng_features_permitted = 0` (`pngwrite.c:95-103`). This makes the MNG
     feature of filter 64 / empty PLTE unreachable unless `sig_bytes >= 3`;
  3. `png_write_IHDR(png_ptr, info_ptr->width, height, bit_depth, color_type,
     compression_type, filter_type, interlace_type)`; the last argument is `0` when
     `PNG_WRITE_INTERLACING_SUPPORTED` is off (`pngwrite.c:106-114`);
  4. unknown chunks whose `location & PNG_HAVE_IHDR` (`pngwrite.c:140`);
  5. `sBIT` if `PNG_INFO_sBIT`; `cLLI`, `mDCV`, `cICP`, `iCCP`, `sRGB`, `gAMA`, `cHRM` each if its
     `PNG_INFO_*` flag is in `valid` (`pngwrite.c:152-216`);
  6. `mode |= PNG_WROTE_INFO_BEFORE_PLTE` (`pngwrite.c:218`).
* Errors: those of the chunk writers (IHDR: invalid bit depth/colour type; iCCP: profile errors;
  see section 8). The `png_info` is not modified. I/O through `write_data_fn`.
* Precondition: write callbacks set; `info_ptr` filled by `png_set_IHDR` (the IHDR values are *not*
  validated here beyond bit depth / colour type; `png_set_IHDR` is what rejects zero or too large
  dimensions and interlace types, `core.md`).
* Postcondition: `mode` as in 1.4. An application may call it directly, add chunks of its own
  with `png_write_chunk`, and then call `png_write_info`, which skips what was done
  (`pngwrite.c:90`) and continues with PLTE.

### `png_write_info`

```c
void png_write_info(png_structrp png_ptr, png_const_inforp info_ptr);
```

`pngwrite.c:222-384`. Public. Writes everything before the first IDAT.

* NULL `png_ptr` or `info_ptr`: returns silently (`pngwrite.c:231-232`).
* Calls `png_write_info_before_PLTE` (`pngwrite.c:234`) then, in order:
  1. if `PNG_INFO_PLTE` is valid: `png_write_PLTE(info_ptr->palette, (png_uint_32)num_palette)`;
     else if `color_type == PNG_COLOR_TYPE_PALETTE`: `png_error("Valid palette required for
     paletted images")` (`pngwrite.c:236-241`);
  2. under `PNG_WRITE_tRNS_SUPPORTED`, if `PNG_INFO_tRNS`: if `PNG_INVERT_ALPHA` is set in
     `png_ptr->transformations` and `color_type` is palette, replace `trans_alpha[j]` with
     `255 - trans_alpha[j]` for `j < min(num_trans, 256)` **in place in the application's
     array** (`pngwrite.c:246-261`; every call inverts again), then `png_write_tRNS`
     (`pngwrite.c:262-263`);
  3. `bKGD`, `eXIf` (sets `PNG_WROTE_eXIf`), `hIST` (with `info_ptr->num_palette` entries),
     `oFFs`, `pCAL`, `sCAL`, `pHYs`, `tIME` (sets `PNG_WROTE_tIME`), `sPLT` (every one of
     `splt_palettes_num`), each guarded by its `PNG_INFO_*` flag (`pngwrite.c:266-321`);
  4. every `info_ptr->text[i]` for `i < num_text`: `compression > 0` (iTXt) via `png_write_iTXt`
     (if `PNG_WRITE_iTXt_SUPPORTED` is off: `png_warning("Unable to write international text")`);
     `== PNG_TEXT_COMPRESSION_zTXt` (0) via `png_write_zTXt` (off: `"Unable to write compressed
     text"`); `== PNG_TEXT_COMPRESSION_NONE` (-1) via `png_write_tEXt(…, 0)` (`pngwrite.c:323-379`).
     Entries already written have the negative `_WR` values and match none of the branches.
     After writing, `compression` is set to `PNG_TEXT_COMPRESSION_NONE_WR` for tEXt and, in the
     `> 0` branch, to `PNG_TEXT_COMPRESSION_zTXt_WR` — *always*, because the
     `== PNG_TEXT_COMPRESSION_NONE` test inside the `> 0` branch can never be true
     (`pngwrite.c:341-344`);
  5. unknown chunks whose `location & PNG_HAVE_PLTE` (`pngwrite.c:381-383`).
* Errors: the chunk writers' `png_error`s; a text entry whose keyword is invalid is a fatal error
  (`"tEXt: invalid keyword"` etc.); `png_error` leaves earlier chunks already written.
* Side effects: I/O; `png_info` modified as stated (`trans_alpha`, `text[].compression`).
  Allocation: compressed text goes through `zbuffer_list` (allocated through `malloc_fn`).
  Sets mode bits per 1.4.
* Preconditions: callbacks set; compression parameters (`png_set_compression_*`,
  `png_set_text_compression_*`) set *before* this call to affect the text chunks.

### `png_write_row`

```c
void png_write_row(png_structrp png_ptr, png_const_bytep row);
```

`pngwrite.c:745-951`. Public. Writes one row of image data.

* `png_ptr` is dereferenced by `png_debug` *before* the NULL test (`pngwrite.c:751-755`); with
  `PNG_DEBUG` off (the default) `png_debug` expands to nothing, so NULL returns silently.
* `row`: a buffer of at least `PNG_ROWBYTES(usr_pixel_depth, usr_width)` bytes (see below);
  read only (`memcpy`, `pngwrite.c:890`); not retained. **Not checked**: a short buffer is an
  over-read.
* Steps, in order:
  1. first call (`row_number == 0 && pass == 0`): the "never called" check (1.2); under the
     `#if !defined(PNG_WRITE_x_SUPPORTED) && defined(PNG_READ_x_SUPPORTED)` guards, a
     `png_warning("PNG_WRITE_<x>_SUPPORTED is not defined")` for each of INVERT_MONO, FILLER,
     PACKSWAP, PACK, SHIFT, BGR, SWAP whose transform bit was set (compiled out by default,
     `pngwrite.c:765-800`); `png_write_start_row` (`pngwrite.c:802`);
  2. interlaced and `PNG_INTERLACE` set (`png_set_interlace_handling` was called): rows not
     belonging to the current pass are *skipped* (`png_write_finish_row` and return): pass 0 keeps
     rows with `row_number & 7 == 0`; pass 1 `& 7 == 0` and `width >= 5`; pass 2 `& 7 == 4`; pass 3
     `& 3 == 0` and `width >= 3`; pass 4 `& 3 == 2`; pass 5 `& 1 == 0` and `width >= 2`; pass 6
     `& 1 == 1` (`pngwrite.c:805-872`). So the application passes **every** row of the full image
     once per pass (`png_set_interlace_handling` returns 7);
  3. `row_info` is set from `png_ptr->usr_width`, `usr_channels`, `usr_bit_depth`, `color_type`;
     `pixel_depth = bit_depth * channels`; `rowbytes = PNG_ROWBYTES` (`pngwrite.c:875-880`);
  4. `memcpy(row_buf + 1, row, rowbytes)` (`pngwrite.c:890`);
  5. if interlaced, `PNG_INTERLACE`, `pass < 6`: `png_do_write_interlace` extracts the pass's
     pixels; if the resulting `width == 0`, `png_write_finish_row` and return
     (`pngwrite.c:892-905`);
  6. if `transformations != 0`: `png_do_write_transformations` (section 9);
  7. if `row_info.pixel_depth` differs from `png_ptr->pixel_depth` or `transformed_pixel_depth`:
     `png_error("internal write transform logic error")` (`pngwrite.c:916-918`) — the symptom of
     a transform combination that does not produce the IHDR's pixel depth;
  8. under `PNG_MNG_FEATURES_SUPPORTED`, when `mng_features_permitted` has
     `PNG_FLAG_MNG_FILTER_64` and `filter_type == PNG_INTRAPIXEL_DIFFERENCING`:
     the static `png_do_write_intrapixel` (`pngwrite.c:681-741`; RGB/RGBA, 8 or 16 bit: red and blue
     replaced by `red - green`, `blue - green` modulo the sample size);
  9. under `PNG_WRITE_CHECK_FOR_INVALID_INDEX_SUPPORTED`, palette images with
     `num_palette_max >= 0`: `png_do_check_palette_indexes` (`pngtrans.c:728-826`, core) which raises the
     maximum index seen (`png_set_check_for_invalid_index`, `pngset.c:1956-1965`);
  10. `png_write_find_filter(png_ptr, &row_info)` filters, compresses and (when a buffer fills)
      emits IDAT chunks (section 5.2);
  11. `write_row_fn(png_ptr, row_number, pass)` if set (`pngwrite.c:949-950`), with the values of
      `row_number` and `pass` *after* the row was counted.
* `png_write_row` returns nothing. Errors: those listed; I/O errors from the callback; memory
  errors (`"Out of memory"` from `png_malloc` for `row_buf` etc. at the first row).
* Dimensions: with `png_set_packing` (`png_set_packing` sets `usr_bit_depth = 8` when
  `bit_depth < 8`, `pngtrans.c:49-63`) the application row is one byte per pixel; with
  `png_set_filler` on RGB/Gray the application row has 4/2 channels (`pngtrans.c:177-221`).
* **Extra rows**: nothing stops the application from writing more than `height` rows (or more
  passes). After the image is complete each further call compresses a row and, because the zlib
  stream was released (`zowner = 0`), starts a *new* zlib stream emitted as additional IDAT
  chunks (verified by running). The result is an invalid PNG; no error or warning is raised.

### `png_write_rows`

```c
void png_write_rows(png_structrp png_ptr, png_bytepp row, png_uint_32 num_rows);
```

`pngwrite.c:626-643`. Public. Calls `png_write_row(png_ptr, *rp)` for `rp = row[0..num_rows-1]`
(`pngwrite.c:639-642`). NULL `png_ptr` returns. `row` is an array of `num_rows` row pointers (not
modified; the `png_bytepp` type is non-const only for compatibility). For interlaced images with
`png_set_interlace_handling` it must be called once per pass with all rows. Errors are those of
`png_write_row`; `num_rows == 0` does nothing.

### `png_write_image`

```c
void png_write_image(png_structrp png_ptr, png_bytepp image);
```

`pngwrite.c:648-677`. Public. `num_pass = png_set_interlace_handling(png_ptr)` (7 for an
interlaced image — and it then *sets* `PNG_INTERLACE` — else 1; `1` without
`PNG_WRITE_INTERLACING_SUPPORTED`), then for each pass calls `png_write_row(png_ptr, image[i])` for
`i < png_ptr->height` (`pngwrite.c:664-676`). NULL `png_ptr` returns. `image` is an array of
`height` row pointers (the full image height, in every pass). Uses `png_ptr->height`, not
`usr_height`. It does **not** call `png_write_info` or `png_write_end`.

### `png_write_end`

```c
void png_write_end(png_structrp png_ptr, png_inforp info_ptr);
```

`pngwrite.c:391-504`. Public. Writes the chunks after IDAT and IEND.

* NULL `png_ptr`: returns. `info_ptr` may be NULL: then only the checks, `PNG_AFTER_IDAT` and IEND
  happen (`pngwrite.c:409`).
* Errors: `png_error("No IDATs written into file")` if `PNG_HAVE_IDAT` is clear
  (`pngwrite.c:399-400`; see 1.2 for when this fires). Under
  `PNG_WRITE_CHECK_FOR_INVALID_INDEX_SUPPORTED`, for a palette image with
  `num_palette_max >= num_palette`: `png_benign_error("Wrote palette index exceeding
  num_palette")` (`pngwrite.c:402-406`). **Benign errors are fatal in the default build** (see 0.1),
  so this longjmps before IEND is written; `png_set_benign_errors(png_ptr, 1)` or
  `png_set_check_for_invalid_index(png_ptr, 0)` (which sets `num_palette_max = -1`) avoids it.
* With `info_ptr`: `tIME` if valid and not `PNG_WROTE_tIME` (`pngwrite.c:416-418`); every
  not-yet-written text entry (those with a negative `compression` are skipped): `compression > 0`
  iTXt, `== PNG_TEXT_COMPRESSION_zTXt` zTXt, `== PNG_TEXT_COMPRESSION_NONE` tEXt, with the same
  marking as in the info call (`pngwrite.c:421-474`; the test is `>= PNG_TEXT_COMPRESSION_zTXt`
  after the `> 0` branch, i.e. `== 0`); `eXIf` if valid and not `PNG_WROTE_eXIf`
  (`pngwrite.c:477-479`); unknown chunks with `location & PNG_AFTER_IDAT` (`pngwrite.c:483`).
* Then `mode |= PNG_AFTER_IDAT`, `png_write_IEND` (`pngwrite.c:487-490`), and, only if
  `PNG_WRITE_FLUSH_AFTER_IEND_SUPPORTED` (off), `png_flush`.
* Does not flush or close the output; does not free anything.
* Discrepancy: the comment says "If you already wrote these in png_write_info(), do not write them
  again here" (`pngwrite.c:386-390`); the code does that itself via the `_WR` marking and the
  `PNG_WROTE_*` bits.

### `png_write_png`

```c
void png_write_png(png_structrp png_ptr, png_inforp info_ptr, int transforms, png_voidp params);
```

`pngwrite.c:1406-1527`, under `PNG_INFO_IMAGE_SUPPORTED`. Public. The high-level writer: info,
transforms, rows, end.

* NULL `png_ptr` or `info_ptr`: returns silently (`pngwrite.c:1412-1413`).
* If `PNG_INFO_IDAT` is not in `info_ptr->valid` (`png_set_rows` was not called):
  `png_app_error("no rows for png_write_image to write")` and returns (`pngwrite.c:1415-1419`) —
  fatal in the default build (so it does not return there).
* Then `png_write_info` (`pngwrite.c:1422`), then, for each bit of `transforms`
  (`png.h:850-871`), *after* the info is written (so `PNG_INVERT_ALPHA` does not reach the tRNS
  inversion, 1.5):
  `PNG_TRANSFORM_INVERT_MONO` `png_set_invert_mono`; `PNG_TRANSFORM_SHIFT` `png_set_shift(&sig_bit)`
  only if `PNG_INFO_sBIT` is valid (otherwise silently nothing, `pngwrite.c:1437-1440`);
  `PNG_TRANSFORM_PACKING` `png_set_packing`; `PNG_TRANSFORM_SWAP_ALPHA` `png_set_swap_alpha`;
  `PNG_TRANSFORM_STRIP_FILLER_AFTER` `png_set_filler(png_ptr, 0, PNG_FILLER_AFTER)`, and if
  `STRIP_FILLER_BEFORE` is also set `png_app_error("PNG_TRANSFORM_STRIP_FILLER: BEFORE+AFTER not
  supported")` first (pre-1.6.10 behaviour continues: AFTER wins, `pngwrite.c:1469-1477`);
  `PNG_TRANSFORM_STRIP_FILLER_BEFORE` (= `PNG_TRANSFORM_STRIP_FILLER`, 0x0800) `png_set_filler(…,
  PNG_FILLER_BEFORE)`; `PNG_TRANSFORM_BGR` `png_set_bgr`; `PNG_TRANSFORM_SWAP_ENDIAN` `png_set_swap`;
  `PNG_TRANSFORM_PACKSWAP` `png_set_packswap`; `PNG_TRANSFORM_INVERT_ALPHA` `png_set_invert_alpha`.
  Each requested transform whose `PNG_WRITE_*_SUPPORTED` is off raises `png_app_error("PNG_TRANSFORM_x
  not supported")` (not in the default build). Read-only flags (`STRIP_16`, `STRIP_ALPHA`, `EXPAND`,
  `GRAY_TO_RGB`, `EXPAND_16`, `SCALE_16`) are ignored silently.
* Then `png_write_image(png_ptr, info_ptr->row_pointers)` (`pngwrite.c:1521`) and
  `png_write_end(png_ptr, info_ptr)` (`pngwrite.c:1524`). `params` is unused (`PNG_UNUSED`).
* So the order of the effects is: info, the transforms' `png_set_*` side effects, rows, end.
  `row_pointers` must hold `height` valid pointers. Interlaced images are handled by
  `png_write_image` (all passes).

### `png_set_flush`

```c
void png_set_flush(png_structrp png_ptr, int nrows);
```

`pngwrite.c:955-964`, under `PNG_WRITE_FLUSH_SUPPORTED`. Public. Sets `png_ptr->flush_dist` to
`nrows` (negative → 0); 0 means never flush automatically. NULL `png_ptr` returns. After every
row's filtering, `png_write_filtered_row` increments `flush_rows` and calls `png_write_flush` when
`flush_dist > 0 && flush_rows >= flush_dist` (`pngwutil.c:2770-2778`). No errors.

### `png_write_flush`

```c
void png_write_flush(png_structrp png_ptr);
```

`pngwrite.c:967-982`, under `PNG_WRITE_FLUSH_SUPPORTED`. Public. If `row_number >= num_rows`
(all rows of the *current pass* written; `pngwrite.c:976-977`) it returns without doing anything.
Otherwise `png_compress_IDAT(png_ptr, NULL, 0, Z_SYNC_FLUSH)` (forces out whatever zlib holds as
IDAT chunks), `flush_rows = 0`, `png_flush(png_ptr)` (`pngwrite.c:979-981`). Errors are those of
`png_compress_IDAT`. Before the first `png_write_row`, `num_rows` is still 0 (it is set by `png_write_start_row`), so
`row_number >= num_rows` holds and the call does nothing.

### `png_set_write_status_fn`

```c
void png_set_write_status_fn(png_structrp png_ptr, png_write_status_ptr write_row_fn);
```

`pngwrite.c:1378-1387`. Public. Stores `write_row_fn` (`void (*)(png_structp, png_uint_32 row,
int pass)`, `png.h:796-797`) in `png_ptr->write_row_fn`; NULL disables it. NULL `png_ptr` returns.
Called at the end of each *written* `png_write_row` (not for skipped interlace rows), with the
`row_number` and `pass` of the next row to write (`pngwrite.c:949-950`).

### `png_set_write_user_transform_fn`

```c
void png_set_write_user_transform_fn(png_structrp png_ptr, png_user_transform_ptr write_user_transform_fn);
```

`pngwrite.c:1390-1401`, under `PNG_WRITE_USER_TRANSFORM_SUPPORTED`. Public. Sets
`transformations |= PNG_USER_TRANSFORM` and stores the function
(`void (*)(png_structp, png_row_infop, png_bytep)`, `png.h:821-823`) (`pngwrite.c:1399-1400`);
passing NULL still sets the bit but the call is skipped (`pngwtran.c:508-509`). It is the *first*
transform applied (section 9); it may change `row_info` (width, channels, depth, rowbytes) but the
result must equal the IHDR's pixel depth or `png_write_row` raises `"internal write transform
logic error"`. The user data pointer, if any, is set with `png_set_user_transform_info`
(`pngtrans.c:833`, core).

## 5. Filter selection and compression settings

### 5.1 `png_set_filter`

```c
void png_set_filter(png_structrp png_ptr, int method, int filters);
```

`pngwrite.c:1057-1181`. Public. Chooses which of the five filter types the writer may use
(`png_ptr->do_filter`, a `png_byte`). Removed (as to the effect on `do_filter`) by turning off
`PNG_WRITE_FILTER_SUPPORTED`; the function itself exists with `PNG_WRITE_SUPPORTED`.

* `png_ptr`: NULL returns silently.
* `method`: must be `PNG_FILTER_TYPE_BASE` (0). With `PNG_MNG_FEATURES_SUPPORTED`, if
  `mng_features_permitted` has `PNG_FLAG_MNG_FILTER_64` and `method == PNG_INTRAPIXEL_DIFFERENCING`
  (64) it is treated as 0 (`pngwrite.c:1065-1069`). Any other value: `png_error("Unknown custom
  filter method")` (`pngwrite.c:1179-1180`).
* `filters`: an OR of `PNG_FILTER_NONE` 0x08, `PNG_FILTER_SUB` 0x10, `PNG_FILTER_UP` 0x20,
  `PNG_FILTER_AVG` 0x40, `PNG_FILTER_PAETH` 0x80 (`PNG_ALL_FILTERS` = 0xf8, `PNG_FAST_FILTERS` =
  NONE|SUB|UP, `PNG_NO_FILTERS` = 0; `png.h:1529-1536`).
* Errors: if `filters & 0xff` is 5, 6 or 7, `png_app_error("Unknown row filter for method 0")`
  (`pngwrite.c:1073-1078`), which is **fatal in the default build** (0.1).
* Effect (default build, `PNG_WRITE_FILTER_SUPPORTED`): the `switch` assigns `do_filter`
  (`pngwrite.c:1081-1098`) but the assignment is **overwritten** at `pngwrite.c:1176` by
  `do_filter = (png_byte)filters`. Net result:
  * Before the first `png_write_row` (`row_buf == NULL`): `do_filter = (png_byte)filters`,
    verbatim, whatever the low three bits.
  * After the first row (`row_buf != NULL`): `filters` is first reduced: if `height == 1` the UP,
    AVG, PAETH bits are cleared; if `width == 1` SUB, AVG, PAETH are cleared
    (`pngwrite.c:1128-1132`); if any of UP/AVG/PAETH remains but `prev_row == NULL` (the first
    rows were written without a filter that needs the previous row), `png_app_warning("png_set_filter:
    UP/AVG/PAETH cannot be added after start")` and those bits are cleared
    (`pngwrite.c:1134-1143`; a warning in the default build); then `try_row` is allocated if NULL
    and `tst_row` if more than one of SUB/UP/AVG/PAETH remain (`pngwrite.c:1145-1174`); then
    `do_filter = filters`.
* Meaning of the stored `do_filter` for the row writer: see 5.2. `PNG_NO_FILTERS` (0) set *before*
  `png_write_info` means "libpng's default": `png_write_IHDR` replaces `do_filter == 0` by
  `PNG_FILTER_NONE` for palette images and bit depths below 8 and by `PNG_ALL_FILTERS` otherwise
  (`pngwutil.c:841-849`); set after `png_write_info` it means no filtering
  (`png_write_start_row` turns 0 into `PNG_FILTER_NONE`, `pngwutil.c:1961-1962`).
  The default of a fresh struct is therefore the same "libpng's default".
* **The `PNG_FILTER_VALUE_*` constants (0..4) are not filter selectors here.** Passing
  `PNG_FILTER_VALUE_SUB` (1) stores 1, which contains none of the 0x08..0x80 bits, so every row is
  written with filter type 0 (verified by running: filter bytes `0 0 0`), while `png_deflate_claim`
  still picks the `Z_FILTERED` strategy because `do_filter != PNG_FILTER_NONE`
  (`pngwutil.c:356-357`). Discrepancy: `libpng-manual.txt:2885` says one may use "a single
  PNG_FILTER_VALUE_NAME".
* Bits that are set below 0x08 are kept but ignored by `png_write_find_filter`.
* Not an error: calling it after the image is complete or more than once.

### 5.2 How the row filter is chosen: `png_write_find_filter`

```c
void png_write_find_filter(png_structrp png_ptr, png_row_infop row_info);
```

`pngwutil.c:2548-2741`. Exported internal, not public API. Called by `png_write_row` with the row
in `png_ptr->row_buf + 1` after interlace extraction and transforms (`pngwrite.c:947`). It filters
the row, picks the best candidate and writes it through `png_write_filtered_row`.

* `row_info->rowbytes` (call it `row_bytes`) and `bpp = (pixel_depth + 7) >> 3`
  (`pngwutil.c:2559-2564`): bytes per complete pixel, 1 for depths below 8.
* `filter_to_do = png_ptr->do_filter`. If `PNG_WRITE_FILTER_SUPPORTED` is off the row is written
  unfiltered with `row_buf[0]` (`pngwutil.c:2551-2552`).
* The heuristic is *minimum sum of absolute differences*: for a candidate row the cost is the sum
  over its bytes of `v` if `v < 128` else `256 - v` (the byte read as a signed number's absolute
  value, `pngwutil.c:2292-2296`; `PNG_USE_ABS` is not defined in this tree so the second form is
  used: both give the same value). The deprecated "weighted" heuristic does not exist (5.4).
* Candidate set (`pngwutil.c:2598-2735`), in this fixed order, with ties going to the earlier one
  because the comparison is a strict `sum < mins`:
  1. If `PNG_SIZE_MAX/128 <= row_bytes` (overflow guard; huge rows): only the lowest set bit of
     `filter_to_do` is used (`filter_to_do &= 0U - filter_to_do`, `pngwutil.c:2600-2606`), i.e.
     NONE if set, else SUB, UP, AVG, PAETH.
  2. Else if NONE is set **and** other bits are set too: the cost of the unfiltered row is
     computed first and becomes `mins` (`pngwutil.c:2607-2631`); the unfiltered row is the
     initial `best_row`. Otherwise `mins = PNG_SIZE_MAX - 256`.
  3. SUB: if `filter_to_do == PNG_FILTER_SUB` exactly, `png_setup_sub_row_only` into `try_row`, no
     cost is computed (`pngwutil.c:2634-2639`); else if the SUB bit is set, `png_setup_sub_row`
     computes row and cost, stopping early once the cost exceeds `mins` (`pngwutil.c:2641-2658`).
     Then UP (`pngwutil.c:2661-2684`), AVG (`pngwutil.c:2687-2710`), PAETH
     (`pngwutil.c:2713-2735`) likewise. A better candidate becomes `best_row` and `try_row` and
     `tst_row` are swapped so the best row is kept (when `tst_row != NULL`).
  4. The PAETH branch does not update `mins` (it is last, so it has no effect).
* A single selected filter that is not NONE is applied without costing. If `do_filter` holds only
  NONE, or no valid bit at all, no filter branch runs and `row_buf` (whose first byte is 0) is
  written as it is.
* The chosen row's first byte is the filter type (`PNG_FILTER_VALUE_SUB` 1, UP 2, AVG 3, PAETH 4,
  NONE 0; `png.h:1541-1545`). The filters follow `png-3.md §9.2`: Sub subtracts the byte `bpp`
  positions to the left (the first `bpp` bytes are copied), Up the byte above, Average the floor
  of the mean of left and above (`pngwutil.c:2395`, `pngwutil.c:2406`: `(left + above) / 2` on
  `int`s), Paeth the predictor with `pa <= pb && pa <= pc` choosing left, then above, then upper
  left (`pngwutil.c:2488`; `png-3.md §9.4`). The row above the first row of a pass is all zeros
  (`prev_row` is `png_calloc`ed in `png_write_start_row`, `pngwutil.c:1993-1995`, and zeroed at
  each new pass, `pngwutil.c:2076-2085`).
* The row helper functions are `static` and documented in 9.

### 5.3 Compression settings

All of these only store a value in `png_ptr` and take effect at the next `deflateInit2`
(`png_deflate_claim`, 10.1): changing them after the IDAT zlib stream has started has no effect on
that stream. All are removed with `PNG_WRITE_CUSTOMIZE_COMPRESSION_SUPPORTED` (the `text`
variants with `PNG_WRITE_CUSTOMIZE_ZTXT_COMPRESSION_SUPPORTED`); both are on by default.
None raises `png_error`. NULL `png_ptr` returns silently. None validates its value against zlib
(an invalid `level`/`mem_level`/`strategy` is only found at `deflateInit2`, where a failure is
reported as `png_error` with zlib's message, `pngwutil.c:444-448`, `pngwutil.c:953-954`).

| Function | Signature | Effect |
|---|---|---|
| `png_set_compression_level` | `void png_set_compression_level(png_structrp png_ptr, int level)` | `zlib_level = level` (`pngwrite.c:1215-1224`); -1 default; 0..9 zlib |
| `png_set_compression_mem_level` | `void png_set_compression_mem_level(png_structrp png_ptr, int mem_level)` | `zlib_mem_level = mem_level` (`pngwrite.c:1226-1235`); default 8; zlib allows 1..9 |
| `png_set_compression_strategy` | `void png_set_compression_strategy(png_structrp png_ptr, int strategy)` | sets `PNG_FLAG_ZLIB_CUSTOM_STRATEGY` and `zlib_strategy = strategy` (`pngwrite.c:1237-1249`) |
| `png_set_compression_window_bits` | `void png_set_compression_window_bits(png_structrp png_ptr, int window_bits)` | `> 15`: `png_warning("Only compression windows <= 32k supported by PNG")` and use 15; `< 8`: `png_warning("Only compression windows >= 256 supported by PNG")` and use 8; stores (`pngwrite.c:1254-1281`) |
| `png_set_compression_method` | `void png_set_compression_method(png_structrp png_ptr, int method)` | `method != 8`: `png_warning("Only compression method 8 is supported by PNG")`, but the value is **stored anyway** (`pngwrite.c:1283-1298`); zlib then rejects it at `deflateInit2` |
| `png_set_text_compression_level` | `void png_set_text_compression_level(png_structrp png_ptr, int level)` | `zlib_text_level` (`pngwrite.c:1303-1312`) |
| `png_set_text_compression_mem_level` | `void png_set_text_compression_mem_level(png_structrp png_ptr, int mem_level)` | `zlib_text_mem_level` (`pngwrite.c:1314-1323`) |
| `png_set_text_compression_strategy` | `void png_set_text_compression_strategy(png_structrp png_ptr, int strategy)` | `zlib_text_strategy` (`pngwrite.c:1325-1334`); does not set the custom-strategy flag (not used for text) |
| `png_set_text_compression_window_bits` | `void png_set_text_compression_window_bits(png_structrp png_ptr, int window_bits)` | as the IDAT one, clamped to 8..15 with the same two warnings, into `zlib_text_window_bits` (`pngwrite.c:1339-1360`) |
| `png_set_text_compression_method` | `void png_set_text_compression_method(png_structrp png_ptr, int method)` | as the IDAT one, `zlib_text_method` (`pngwrite.c:1362-1374`) |

`png_set_compression_buffer_size` (`pngset.c`, core) sets `zbuffer_size` (the IDAT chunk size);
it is outside this part. Which settings are used is decided in `png_deflate_claim` (10.1): the
IDAT stream uses `zlib_level`, `zlib_method`, `zlib_window_bits`, `zlib_mem_level` and, for the
strategy, `zlib_strategy` only if `PNG_FLAG_ZLIB_CUSTOM_STRATEGY` is set, else
`PNG_Z_DEFAULT_STRATEGY` (1, `Z_FILTERED`) if `do_filter != PNG_FILTER_NONE` and
`PNG_Z_DEFAULT_NOFILTER_STRATEGY` (0) if it is `PNG_FILTER_NONE` (`pngwutil.c:351-361`). Text
chunks (zTXt, iTXt, iCCP) use the five `zlib_text_*` values (`pngwutil.c:363-370`).
Discrepancy: `libpng-manual.txt:2925-2927` says the text parameters "fall back on those defined
for IDAT chunks" if not set; the code initialises them to their own defaults at creation
(`pngwrite.c:583-589`) and never falls back to the IDAT values. (Only with
`PNG_WRITE_CUSTOMIZE_ZTXT_COMPRESSION_SUPPORTED` off do text chunks use the IDAT values with the
fixed strategy `Z_DEFAULT_STRATEGY`, `pngwutil.c:371-377`.)

### 5.4 `png_set_filter_heuristics`, `png_set_filter_heuristics_fixed`

```c
void png_set_filter_heuristics(png_structrp png_ptr, int heuristic_method, int num_weights,
    png_const_doublep filter_weights, png_const_doublep filter_costs);
void png_set_filter_heuristics_fixed(png_structrp png_ptr, int heuristic_method, int num_weights,
    png_const_fixed_point_p filter_weights, png_const_fixed_point_p filter_costs);
```

`pngwrite.c:1186-1196` (floating point; `PNG_FLOATING_POINT_SUPPORTED`) and `pngwrite.c:1200-1210`
(`PNG_FIXED_POINT_SUPPORTED`), both under `PNG_WRITE_WEIGHTED_FILTER_SUPPORTED`. Public,
**deprecated no-ops**: every parameter is `PNG_UNUSED`; nothing is read, written or checked; the
pointers are never dereferenced (so they need not be valid). The constants
`PNG_FILTER_HEURISTIC_DEFAULT/UNWEIGHTED/WEIGHTED/LAST` (0..3, `png.h:1563-1566`) have no effect.

## 6. Function reference: utilities

### `png_save_uint_32`, `png_save_uint_16`

```c
void png_save_uint_32(png_bytep buf, png_uint_32 i);
void png_save_uint_16(png_bytep buf, unsigned int i);
```

`pngwutil.c:40-47`, `pngwutil.c:53-58`, under `PNG_WRITE_INT_FUNCTIONS_SUPPORTED`. Public. Store `i`
big-endian (network order) at `buf[0..3]` / `buf[0..1]`; for `png_save_uint_16` only the low 16 bits
of `i` are stored (`& 0xff` per byte). `buf` must have 4 / 2 writable bytes, not checked. No errors.
`png_save_int_32` (the signed variant, `png.c:731-735`) is documented in `core.md`.

### `png_convert_from_struct_tm`, `png_convert_from_time_t`

```c
void png_convert_from_struct_tm(png_timep ptime, const struct tm * ttime);
void png_convert_from_time_t(png_timep ptime, time_t ttime);
```

`pngwrite.c:507-518`, `pngwrite.c:520-539`, under `PNG_CONVERT_tIME_SUPPORTED`. Public. Fill a
`png_time` (`year` `png_uint_16`, `month`, `day`, `hour`, `minute`, `second` `png_byte`) from a
broken-down time. No `png_ptr`; neither pointer is checked for NULL.
`png_convert_from_struct_tm`: `year = 1900 + tm_year` (truncated to 16 bits), `month = tm_mon + 1`,
the rest copied, each truncated to a byte; no range check (an out-of-range field is caught later,
by `png_write_tIME`). `png_convert_from_time_t`: `gmtime(&ttime)`; if that fails (NULL) the whole
`*ptime` is zeroed (`memset`, `pngwrite.c:527-536`), which `png_write_tIME` later rejects with its
warning (month 0); otherwise it forwards to `png_convert_from_struct_tm`. `gmtime`'s static buffer
makes it not thread-safe.

### `png_write_sig`

```c
void png_write_sig(png_structrp png_ptr);
```

`pngwutil.c:67-83`. Public (declared in `png.h`). Writes bytes `sig_bytes` to 7 of the eight-byte
signature `137 80 78 71 13 10 26 10` (`png-3.md §5.2`): `png_write_data(&signature[sig_bytes],
8 - sig_bytes)` (`pngwutil.c:78-79`), setting `io_state = PNG_IO_WRITING | PNG_IO_SIGNATURE` first
(`PNG_IO_STATE_SUPPORTED`), and `mode |= PNG_HAVE_PNG_SIGNATURE` if `sig_bytes < 3`
(`pngwutil.c:81-82`). `sig_bytes` is set with `png_set_sig_bytes` (`png.c:52-65`, core; it is
compiled only under `PNG_READ_SUPPORTED`, `png.c:50`, so a write-only build cannot set it; a
negative value becomes 0 and more than 8 is `png_error("Too many bytes for PNG signature")`); with `sig_bytes == 8` the call writes nothing (a zero-length
`write_data_fn` call). `png_ptr` is not checked for NULL. Errors: only the callback's.
Normally called by `png_write_info_before_PLTE`; call it yourself only if you write the chunks
with `png_write_chunk`.

### `png_write_chunk_start`, `png_write_chunk_data`, `png_write_chunk_end`, `png_write_chunk`

```c
void png_write_chunk_start(png_structrp png_ptr, png_const_bytep chunk_name, png_uint_32 length);
void png_write_chunk_data(png_structrp png_ptr, png_const_bytep data, size_t length);
void png_write_chunk_end(png_structrp png_ptr);
void png_write_chunk(png_structrp png_ptr, png_const_bytep chunk_name, png_const_bytep data, size_t length);
```

Public; the low-level chunk writers, usable at any time after the callbacks are set (they do not
check `mode`, so ordering rules `png-3.md §5.6` are the application's). `chunk_name` is four
bytes, not NUL-terminated and **not validated** (no check of the letters, case bits or length);
it is read as a big-endian `png_uint_32` by `PNG_CHUNK_FROM_STRING` (`pngpriv.h:923-924`).

* `png_write_chunk_start` (`pngwutil.c:131-136`): forwards to the static `png_write_chunk_header`
  (`pngwutil.c:89-129`): NULL `png_ptr` returns; sets `io_state` (`PNG_IO_WRITING |
  PNG_IO_CHUNK_HDR`); writes 8 bytes (`length`, big-endian, then the name) in **one**
  `write_data_fn` call; stores `png_ptr->chunk_name`; resets the CRC (`png_reset_crc`,
  `png.c:140`) and runs it over the 4 name bytes; sets `io_state = PNG_IO_WRITING |
  PNG_IO_CHUNK_DATA`. `length` must equal the sum of the data lengths later written: *not
  checked*, and a length with bit 31 set is also not checked here.
* `png_write_chunk_data` (`pngwutil.c:143-159`): NULL `png_ptr` returns; if `data != NULL` and
  `length > 0`, one `write_data_fn` call then `png_calculate_crc(png_ptr, data, length)`
  *after* the write (`pngwutil.c:150-158`); otherwise nothing (so a NULL `data` with non-zero
  `length` silently writes nothing and the chunk is then shorter than the header says). May be
  called any number of times.
* `png_write_chunk_end` (`pngwutil.c:162-180`): NULL `png_ptr` returns; sets `io_state =
  PNG_IO_WRITING | PNG_IO_CHUNK_CRC`; writes `png_ptr->crc` (the CRC of name and data so far) as
  4 big-endian bytes in one call. `png-3.md §5.3` and `png-3.md §5.5` define the layout and the
  CRC.
* `png_write_chunk` (`pngwutil.c:208-214`): the whole chunk at once through the static
  `png_write_complete_chunk` (`pngwutil.c:191-205`): NULL `png_ptr` returns; if `length >
  PNG_UINT_31_MAX` (0x7fffffff) `png_error("length exceeds PNG maximum")`; then header, data
  (skipped if `data` is NULL or `length` is 0), CRC. `data` is read only.
* Errors come from `write_data_fn` (`png_error`, e.g. `"Write Error"`, `"Call to NULL write
  function"`).

## 7. The simplified write API

Only with `PNG_SIMPLIFIED_WRITE_SUPPORTED` (default); the `FILE *` functions need
`PNG_SIMPLIFIED_WRITE_STDIO_SUPPORTED` (default). The user describes the image with a `png_image`
(`image->version`, `width`, `height`, `format`, `flags`, `colormap_entries`, plus out-fields
`opaque`, `warning_or_error`, `message[64]`; `png.h:2916-2940`) and the format flags
`PNG_FORMAT_FLAG_ALPHA` 0x01, `_COLOR` 0x02, `_LINEAR` 0x04, `_COLORMAP` 0x08, `_BGR` 0x10,
`_AFIRST` 0x20, `_ASSOCIATED_ALPHA` 0x40 (`png.h:3025-3038`). Errors never `longjmp` to the caller:
they are recorded in the image (`warning_or_error |= PNG_IMAGE_ERROR` (2), `message`) and the
function returns 0.

Common behaviour of the three entry points, with the order in which arguments are checked:

1. `image == NULL`: return 0 (no message possible).
2. `image->version != PNG_IMAGE_VERSION` (1): `png_image_error(image, "png_image_write_to_<x>:
   incorrect PNG_IMAGE_VERSION")`, return 0.
3. A NULL `file`/`file_name`/`buffer` (and for memory `memory_bytes`): `png_image_error(image,
   "png_image_write_to_<x>: invalid argument")`, return 0. The entry points never reset
   `image->message` or `warning_or_error`; they accumulate (a later successful call can return 1
   with `warning_or_error` still 2 from an earlier failure; verified by running).
4. `png_image_write_init` (static): creates the write struct with `png_create_write_struct`
   (`PNG_LIBPNG_VER_STRING`, `error_ptr = image`, `png_safe_error`, `png_safe_warning`), the info
   struct and a `png_control` (`png_malloc_warn`, zeroed, `for_write = 1`), stores it in
   `image->opaque` (`pngwrite.c:1533-1568`). On failure of any allocation it cleans up and
   `png_image_error(image, "png_image_write_: out of memory")`.
5. `png_safe_execute(image, function, &display)` runs the worker under `setjmp`: `png_error` inside
   it lands in `png_safe_error` (`pngerror.c:763-796`) which logs the message (overwriting any
   warning), sets `PNG_IMAGE_ERROR` and longjmps back; `png_safe_warning` logs a warning only if
   nothing is logged yet (`pngerror.c:799-811`). On failure `png_safe_execute` frees the image
   (`png_image_free`) (`pngerror.c:814-848`). After a successful or failed worker run, the entry
   point calls `png_image_free(image)`, which sets `image->opaque = NULL` (`png.c:4019-4028`): the
   `png_struct` never outlives the call.

### `png_image_write_to_memory`

```c
int png_image_write_to_memory(png_imagep image, void *memory,
    png_alloc_size_t * PNG_RESTRICT memory_bytes, int convert_to_8bit,
    const void *buffer, png_int_32 row_stride, const void *colormap);
```

`pngwrite.c:2278-2342`. Public. (`png.h:3337-3341` names the fourth parameter `convert_to_8_bit`;
the definition `convert_to_8bit`.) Writes the PNG into `memory`, or only measures it.

* `memory`: destination buffer of `*memory_bytes` bytes, owned by the caller; **NULL** means "count
  only": `*memory_bytes` is set to 0 first (`pngwrite.c:2291-2292`) so that no byte is copied.
* `memory_bytes`: in: capacity of `memory`; out (on success or on out-of-buffer): the exact size of
  the PNG. NULL is an "invalid argument" error (step 3 above).
* `convert_to_8bit`, `buffer`, `row_stride`, `colormap`: as in `png_image_write_main` (below);
  `buffer` NULL is "invalid argument".
* Mechanism: `png_set_write_fn(…, display, image_memory_write, image_memory_flush)`
  (`pngwrite.c:2262-2276`). `image_memory_write` (static, `pngwrite.c:2231-2254`) adds each
  chunk of output to `display->output_bytes` and copies it into `memory` only if the whole
  output so far still fits (`memory_bytes >= ob + size`); if `output_bytes` would overflow a
  `png_alloc_size_t`, `png_error("png_image_write_to_memory: PNG too big")`.
  `image_memory_flush` (static, `pngwrite.c:2256-2260`) does nothing.
* Returns 1 on success: the PNG was written and, if `memory != NULL`, fit. Returns 0 on any error.
  When the buffer was too small (`memory != NULL && output_bytes > *memory_bytes`) it returns **0
  without setting `warning_or_error` or `message`**, but `*memory_bytes` is updated to the needed
  size (`pngwrite.c:2312-2322`; verified by running: `r=0`, size updated, `warning_or_error == 0`).
  The buffer content after a failure must be considered garbage: `image_memory_write` copies each
  callback write only if it still fits (`pngwrite.c:2244-2245`), so a small later write (a CRC)
  can be copied after a larger earlier one (IDAT data) was skipped.
* Pre/postconditions: none on the state; `image->opaque` should be NULL on entry (it is
  overwritten; a previous `png_image` from a read would leak) and is NULL on return.

### `png_image_write_to_stdio`

```c
int png_image_write_to_stdio(png_imagep image, FILE *file, int convert_to_8_bit,
    const void *buffer, png_int_32 row_stride, const void *colormap);
```

`pngwrite.c:2345-2392`, needs `PNG_SIMPLIFIED_WRITE_STDIO_SUPPORTED`. Public. Writes the PNG to the
open, writable `FILE` (binary mode, positioned where the PNG should start); `file` and `buffer`
NULL are "invalid argument" errors. `image->opaque->png_ptr->io_ptr = file` is stored directly
(`pngwrite.c:2359-2363`) instead of by calling `png_init_io`, the callbacks being the defaults
(`png_default_write_data`, `png_default_flush`). Runs `png_image_write_main` under
`png_safe_execute` (`pngwrite.c:2372`). Returns 1 on success, 0 on error. The `FILE` is neither
flushed nor closed by this function: a write failure inside `fwrite` is `"Write Error"`. The file
may contain a partial PNG after an error.

### `png_image_write_to_file`

```c
int png_image_write_to_file(png_imagep image, const char *file, int convert_to_8bit,
    const void *buffer, png_int_32 row_stride, const void *colormap);
```

`pngwrite.c:2394-2459`, same guard as above. Public. (`png.h` names the second parameter
`file`; the definition `file_name`.) `fopen(file_name, "wb")`; if that fails,
`png_image_error(image, strerror(errno))`. Then `png_image_write_to_stdio`. On success
`fflush` and `ferror` are checked and `fclose`; any failure removes the file
(`remove(file_name)`) and `png_image_error(image, strerror(errno))`, returns 0 (`pngwrite.c:2411-2432`).
On failure of the write the file is closed and **removed** (`pngwrite.c:2435-2440`). NULL
`file_name` or `buffer` is "invalid argument".

### `png_image_write_main` (static): what is written

`pngwrite.c:1997-2228`. The parameters of all entry points mean:

* `buffer`: the image rows, `height` rows of `row_stride` *components* apart (components, not
  bytes: for linear formats, 2-byte `png_uint_16` components; the code doubles it, `pngwrite.c:2160-2163`);
  read only. `row_stride == 0` means `width * channels` (channels from
  `PNG_IMAGE_PIXEL_CHANNELS`: 1 for colormapped); a **negative** stride means the rows are in
  bottom-up order: the first row is `buffer + (height - 1) * -row_step`
  (`pngwrite.c:2165-2166`).
* `convert_to_8bit`: only meaningful for linear (`PNG_FORMAT_FLAG_LINEAR`) input without colormap;
  nonzero writes an 8-bit sRGB PNG, zero a 16-bit PNG; ignored otherwise (`write_16bit = linear
  && convert_to_8bit == 0`, `pngwrite.c:2009-2011`).
* `colormap`: required if `format & PNG_FORMAT_FLAG_COLORMAP`, `image->colormap_entries` entries,
  each in the format's colour order (and linear if `PNG_FORMAT_FLAG_LINEAR`); ignored otherwise.

Steps (each failure is a `png_error`, so it ends in the image's error state):

1. `png_set_benign_errors(png_ptr, 0)` (clears the three `*_WARN` flags, 0.1,
   `pngwrite.c:2013-2016`).
2. Stride check (`pngwrite.c:2018-2054`): let `channels = PNG_IMAGE_PIXEL_CHANNELS(format)`.
   If `width > 0x7fffffff / channels`: `"image row stride too large"`. Else `png_row_stride =
   width * channels`; `row_stride == 0` is replaced by it; `abs(row_stride) < png_row_stride`:
   `"supplied row stride too small"`; `height > 0xffffffff / png_row_stride`:
   `"memory image too large"`. **`width == 0` divides by zero** here: `png_row_stride` is 0 and
   `0xffffffffU/png_row_stride` is evaluated (`pngwrite.c:2044`); running
   `png_image_write_to_memory` with `width = 0` (otherwise valid arguments) killed the process with
   SIGFPE (verified by running). The simplified API has no earlier check of the dimensions.
3. Colormapped (`PNG_FORMAT_FLAG_COLORMAP`): requires `colormap != NULL && colormap_entries > 0`
   else `"no color-map for color-mapped image"`; `png_set_IHDR` with depth 8 if
   `entries > 16`, 4 if `> 4`, 2 if `> 2`, else 1, colour type `PNG_COLOR_TYPE_PALETTE`, no
   interlace; `png_image_set_PLTE` (static, below). Otherwise IHDR: depth 16 if `write_16bit` else
   8; colour type `COLOR` (2) and/or `ALPHA` (4) from the format; no interlace
   (`pngwrite.c:2057-2081`). Compression and filter method are 0.
4. Colour space chunks (`pngwrite.c:2089-2111`): `write_16bit`: `png_set_gAMA_fixed(PNG_GAMMA_LINEAR)`
   and, unless `PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB` is set in `image->flags`, `png_set_cHRM_fixed`
   with the sRGB primaries (white 31270,32900; red 64000,33000; green 30000,60000; blue
   15000,6000); else, if not `COLORSPACE_NOT_sRGB`: `png_set_sRGB(PNG_sRGB_INTENT_PERCEPTUAL)`;
   else `png_set_gAMA_fixed(PNG_GAMMA_sRGB_INVERSE)`.
5. `png_write_info` (`pngwrite.c:2114`).
6. Transforms *after* the header: on a little-endian machine `png_set_swap` for 16-bit output
   (`pngwrite.c:2121-2127`); `png_set_bgr` if `PNG_FORMAT_FLAG_BGR` and colour and not colormap
   (`PNG_SIMPLIFIED_WRITE_BGR_SUPPORTED`); `png_set_swap_alpha` for `PNG_FORMAT_FLAG_AFIRST` with
   alpha and not colormap (`PNG_SIMPLIFIED_WRITE_AFIRST_SUPPORTED`); `png_set_packing` if
   colormapped with `colormap_entries <= 16` (`pngwrite.c:2129-2151`). Both flags are then removed
   from the local `format`; if anything other than COLOR/LINEAR/ALPHA/COLORMAP remains (e.g.
   `PNG_FORMAT_FLAG_ASSOCIATED_ALPHA`, or BGR/AFIRST support missing) `png_error("png_write_image:
   unsupported transformation")` (`pngwrite.c:2153-2156`).
7. `PNG_IMAGE_FLAG_FAST` in `image->flags`: `png_set_filter(png_ptr, PNG_FILTER_TYPE_BASE,
   PNG_NO_FILTERS)` (no filtering, 5.1) and `png_set_compression_level(png_ptr, 3)`
   (`pngwrite.c:2172-2184`).
8. Rows: if `linear && (alpha || convert_to_8bit)`: a scratch row of `png_get_rowbytes` bytes is
   allocated (`png_malloc`), every row is converted by `png_write_image_16bit` (16-bit output; alpha
   un-premultiplied) or `png_write_image_8bit` (8-bit output; sRGB encoding; alpha un-premultiplied)
   run under `png_safe_execute`, then written with `png_write_row`; the scratch row is freed;
   a failure returns 0 and the final end-of-file call is skipped (`pngwrite.c:2190-2208`). Otherwise the rows are
   passed directly to `png_write_row` (`pngwrite.c:2213-2224`).
9. `png_write_end(png_ptr, info_ptr)` (`pngwrite.c:2226`); returns 1.

The **un-premultiplication** (the API's linear alpha formats are premultiplied) is in the static
`png_unpremultiply` (`pngwrite.c:1709-1752`), with `reciprocal = UNP_RECIPROCAL(alpha)` =
`(((0xffff*0xff)<<7) + (alpha>>1)) / alpha` (`pngwrite.c:1707`): returns 255 if
`component >= alpha` or `alpha < 128`; 0 if `component == 0`; otherwise, if `alpha < 65407`,
`component = (component * reciprocal + 64) >> 7`, and if `alpha >= 65407` (the first alpha that
`PNG_DIV257` rounds to 255), `component = component * 255` instead (`pngwrite.c:1736-1745`); the
result is converted with `PNG_sRGB_FROM_LINEAR` (`pngwrite.c:1747`). The two branches differ:
`UNP_RECIPROCAL(65407)` is 32704, a factor of 255.5 after the `>> 7`, not 255. `png_write_image_16bit` (`pngwrite.c:1595-1697`) un-premultiplies
(`reciprocal = ((0xffff<<15) + alpha/2) / alpha`, then `(component * reciprocal + 16384) >> 15`; 65535 if `component >= alpha`) and
`png_write_image_8bit` (`pngwrite.c:1754-1849`) scales alpha with `PNG_DIV257`, un-premultiplies
and sRGB-encodes colours (`PNG_sRGB_FROM_LINEAR(component * 255)` without alpha). Both raise
`"png_write_image: internal call error"` (16-bit only) if called without an alpha flag.
`png_image_set_PLTE` (`pngwrite.c:1851-1995`) builds the palette (at most 256 entries, so
`entries = min(colormap_entries, 256)`) and the tRNS array from the colormap (converting linear
entries to sRGB and un-premultiplying), calls `png_set_PLTE` and, if some alpha is below 255,
`png_set_tRNS` with `num_trans` = last non-opaque index + 1, and stores the entry count back in
`image->colormap_entries`. `png_image_write_main`'s scratch types: `png_image_write_control`
(`pngwrite.c:1571-1589`).

## 8. The chunks libpng writes (`png_write_*` in `pngwutil.c`)

All of these are **exported internals, not public API** (declared in `pngpriv.h`; the application
reaches them through `png_write_info`, `png_write_end` or `png_write_chunk`), with the exception of
the generic chunk writers of section 6. Unless stated otherwise: `png_ptr` is not checked for NULL;
the chunk goes out through `png_write_complete_chunk`, i.e. header, data, CRC, in up to three
`write_data_fn` calls (`pngwutil.c:191-205`; the data call is skipped for an empty chunk); the only errors besides those named are those of
`write_data_fn`; "warns and returns" means `png_warning` and nothing is written; the
"valid flag" is the `PNG_INFO_*` bit `png_write_info`/`png_write_end` tests; the removing macro is
`PNG_WRITE_<chunk>_SUPPORTED` unless another is named. Chunk layout figures are in bytes, integers
big-endian (`png-3.md §7.1`: four-byte unsigned integers are limited to 0..2^31-1, which the
writer does **not** enforce for any chunk).

### 8.1 IHDR: `png_write_IHDR`

```c
void png_write_IHDR(png_structrp png_ptr, png_uint_32 width, png_uint_32 height, int bit_depth,
    int color_type, int compression_method, int filter_method, int interlace_method);
```

`pngwutil.c:688-852`. Written by `png_write_info_before_PLTE`. Standard: `png-3.md §11.2.1`.
Layout (13 bytes): width u32, height u32, bit depth, colour type, compression method, filter
method, interlace method (`pngwutil.c:829-839`). Checks, in order:

* colour type / bit depth (`pngwutil.c:699-769`), `png_error` with: gray (0) needs depth 1, 2, 4, 8
  (or 16 with `PNG_WRITE_16BIT_SUPPORTED`) else `"Invalid bit depth for grayscale image"`; RGB
  (2) needs 8 (16) else `"Invalid bit depth for RGB image"`; palette (3) needs 1, 2, 4, 8 else
  `"Invalid bit depth for paletted image"`; gray+alpha (4) needs 8 (16) else
  `"Invalid bit depth for grayscale+alpha image"`; RGBA (6) needs 8 (16) else `"Invalid bit
  depth for RGBA image"`; any other colour type `"Invalid image color type specified"`. The
  channel count (1, 3, 1, 2, 4) is stored in `png_ptr->channels`. This is the allowed set of
  `png-3.md §11.2.1` Table 12.
* `compression_method != 0`: `png_warning("Invalid compression type specified")` and 0 is written
  (`pngwutil.c:771-775`).
* `filter_method`: anything but 0 gives `png_warning("Invalid filter type specified")` and 0 is
  written, except under `PNG_MNG_FEATURES_SUPPORTED` when `mng_features_permitted` has
  `PNG_FLAG_MNG_FILTER_64`, the signature bit is *not* set in `mode` (the signature was not
  written by libpng, `sig_bytes >= 3`), the colour type is RGB or RGBA and the value is
  `PNG_INTRAPIXEL_DIFFERENCING` (64) (`pngwutil.c:786-798`).
* `interlace_method` (with `PNG_WRITE_INTERLACING_SUPPORTED`): other than 0 and 1:
  `png_warning("Invalid interlace type specified")` and **1 (Adam7) is written**
  (`pngwutil.c:800-806`). Without interlacing support, 0 is forced (`pngwutil.c:807-809`).
* **Not checked here**: `width`/`height` zero or above 2^31-1 (`png-3.md §11.2.1` says zero is
  invalid): that is `png_set_IHDR`'s `png_check_IHDR`. Calling `png_write_IHDR` directly with `width == 0` therefore writes an invalid file.

Effects: sets the `png_struct` fields listed in 0.3; computes `pixel_depth = bit_depth *
channels` and `rowbytes = PNG_ROWBYTES(pixel_depth, width)`; if `do_filter == PNG_NO_FILTERS`
replaces it by `PNG_FILTER_NONE` for palette images and depths below 8, else `PNG_ALL_FILTERS`
(`pngwutil.c:841-849`); finally `mode = PNG_HAVE_IHDR` (assignment). Must be the first chunk
written after the signature.

### 8.2 PLTE: `png_write_PLTE`

```c
void png_write_PLTE(png_structrp png_ptr, png_const_colorp palette, png_uint_32 num_pal);
```

`pngwutil.c:858-912`. Written by `png_write_info` if `PNG_INFO_PLTE` is valid (with `info_ptr->palette`
and `num_palette`), after the pre-PLTE chunks. Standard: `png-3.md §11.2.2`. Layout: `num_pal` entries
of red, green, blue (3 bytes each; written field by field, so the layout does not depend on the
`png_color` struct, `pngwutil.c:902-908`); chunk length `num_pal * 3`.

Checks: `max_palette_length` is `1 << bit_depth` for a palette image, 256 otherwise
(`pngwutil.c:868-869`). If `num_pal == 0` (unless `PNG_FLAG_MNG_EMPTY_PLTE` is permitted) or
`num_pal > max_palette_length`: for a palette image `png_error("Invalid number of colors in
palette")`; for others `png_warning` with the same text and return. Then, for a colour type
without the colour bit (gray, gray+alpha): `png_warning("Ignoring request to write a PLTE chunk in
grayscale PNG")` and return (the standard forbids PLTE there, `png-3.md §11.2.2`). Sets
`png_ptr->num_palette = num_pal` (as `png_uint_16`) and `mode |= PNG_HAVE_PLTE`. Standard:
1..256 entries; the writer allows 0 only with the MNG flag. `palette` is read, not retained.
Palette pointer NULL with `num_pal > 0` is an unchecked NULL dereference.

### 8.3 IDAT: `png_compress_IDAT`, `png_write_filtered_row`

IDAT chunks are written by `png_compress_IDAT` (10.2) as the compressor's output buffer fills:
every IDAT chunk except the last has exactly `zbuffer_size` data bytes (default 8192; `png_set_compression_buffer_size`
changes it); the last holds the remainder; a chunk of length 0 is never written (`size > 0` tests,
`pngwutil.c:1006-1007`, `pngwutil.c:1053-1054`). Standard: `png-3.md §11.2.3`.

### 8.4 IEND: `png_write_IEND`

```c
void png_write_IEND(png_structrp png_ptr);
```

`pngwutil.c:1073-1080`. Called by `png_write_end` after `PNG_AFTER_IDAT`. Writes an empty chunk
(`png_write_complete_chunk(png_IEND, NULL, 0)`: length 0, name, CRC); `mode |= PNG_HAVE_IEND`. No
checks. Standard: `png-3.md §11.2.4`.

### 8.5 gAMA: `png_write_gAMA_fixed`

```c
void png_write_gAMA_fixed(png_structrp png_ptr, png_fixed_point file_gamma);
```

`pngwutil.c:1084-1094`, `PNG_WRITE_gAMA_SUPPORTED`, valid flag `PNG_INFO_gAMA` (value
`info_ptr->gamma`). Layout: 4 bytes, `(png_uint_32)file_gamma`, gamma times 100000
(`png-3.md §11.3.2.2`). No checks (a negative value becomes a large unsigned one).

### 8.6 sRGB: `png_write_sRGB`

```c
void png_write_sRGB(png_structrp png_ptr, int intent);
```

`pngwutil.c:1099-1112`, `PNG_WRITE_sRGB_SUPPORTED`, flag `PNG_INFO_sRGB`
(`info_ptr->rendering_intent`). Layout: 1 byte, the intent (`png-3.md §11.3.2.5`: 0..3). If
`intent >= PNG_sRGB_INTENT_LAST` (4): `png_warning("Invalid sRGB rendering intent specified")`
**and the chunk is still written** with `(png_byte)intent`.

### 8.7 iCCP: `png_write_iCCP`

```c
void png_write_iCCP(png_structrp png_ptr, png_const_charp name, png_const_bytep profile,
    png_uint_32 proflen);
```

`pngwutil.c:1117-1174`, `PNG_WRITE_iCCP_SUPPORTED`, flag `PNG_INFO_iCCP` (`iccp_name`,
`iccp_profile`, `iccp_proflen`). Layout: keyword (1..79 bytes) 0x00, compression method 0 (1
byte), then the zlib stream of the profile (`png-3.md §11.3.2.3`). The keyword is
normalised by `png_check_keyword` (8.27). Errors, all `png_error`, in this order:
`"No profile for iCCP chunk"` (`profile == NULL`); `"ICC profile too short"` (`proflen <
132`); `"Incorrect data in iCCP"` (the big-endian `u32` at `profile[0]` differs from `proflen`);
`"ICC profile length invalid (not a multiple of 4)"` (`profile[8] > 3` and `proflen & 3`:
`profile[8]` is the major version byte of the ICC header); `"Profile length does not match
profile"` (repeats the length test, unreachable after the first); `"iCCP: invalid keyword"`; and
`png_ptr->zstream.msg` if compression fails (`png_text_compress`, 10.3). It compresses with the
`zlib_text_*` parameters (owner `png_iCCP`) into `zbuffer_list` before writing the header
(`png_write_chunk_header(png_iCCP, name_len + comp.output_len)`), so the chunk is written only if
compression succeeded; an error after the header was written is possible only from `write_data_fn`.
Not checked: the ICC colour-space/class content (done by `png_set_iCCP`/`png_colorspace_set_ICC`,
`core.md`).

### 8.8 sPLT: `png_write_sPLT`

```c
void png_write_sPLT(png_structrp png_ptr, png_const_sPLT_tp palette);
```

`pngwutil.c:1179-1229`, `PNG_WRITE_sPLT_SUPPORTED`, flag `PNG_INFO_sPLT`, one chunk for each of
`info_ptr->splt_palettes[0..splt_palettes_num-1]`. Layout: name (1..79) 0x00, sample depth (1
byte), then `nentries` entries: depth 8: R, G, B, A (1 byte each), frequency u16 (6 bytes); any
other depth value: R, G, B, A u16 each, frequency u16 (10 bytes) (`pngwutil.c:1185-1226`);
`png-3.md §11.3.4.4`. The chunk length is `name_len + 2 + entry_size * nentries`
(`pngwutil.c:1197-1198`; cast to `png_uint_32`, not range-checked). Errors:
`png_error("sPLT: invalid keyword")`. Not checked: depth being 8 or 16 (the standard requires it),
entries in decreasing frequency order, unique names, entry sizes against the chunk-length limit.

### 8.9 sBIT: `png_write_sBIT`

```c
void png_write_sBIT(png_structrp png_ptr, png_const_color_8p sbit, int color_type);
```

`pngwutil.c:1234-1288`, `PNG_WRITE_sBIT_SUPPORTED`, flag `PNG_INFO_sBIT` (`info_ptr->sig_bit`,
`info_ptr->color_type`). Layout: gray 1 byte; gray+alpha 2; RGB and palette 3 (R, G, B); RGBA 4
(`png-3.md §11.3.2.4`). Each depth must satisfy `1 <= d <= maxbits` where `maxbits` is 8 for a
palette image and `png_ptr->usr_bit_depth` otherwise (`pngwutil.c:1247-1248`,
`pngwutil.c:1266`, `pngwutil.c:1278`); otherwise `png_warning("Invalid sBIT depth specified")` and
the chunk is **not** written. The standard bound is the sample depth: `png-3.md §11.3.2.4`.

### 8.10 cHRM: `png_write_cHRM_fixed`

```c
void png_write_cHRM_fixed(png_structrp png_ptr, const png_xy *xy);
```

`pngwutil.c:1293-1314`, `PNG_WRITE_cHRM_SUPPORTED`, flag `PNG_INFO_cHRM` (`info_ptr->cHRM`).
Layout: 32 bytes, eight 4-byte values in the order white x, white y, red x, red y, green x, green
y, blue x, blue y, each the chromaticity times 100000 stored with `png_save_int_32`
(`pngwutil.c:1300-1311`; `png-3.md §11.3.2.1`). No checks.

### 8.11 tRNS: `png_write_tRNS`

```c
void png_write_tRNS(png_structrp png_ptr, png_const_bytep trans_alpha, png_const_color_16p tran,
    int num_trans, int color_type);
```

`pngwutil.c:1319-1380`, `PNG_WRITE_tRNS_SUPPORTED`, flag `PNG_INFO_tRNS`. Standard: `png-3.md §11.3.1.1`.
All failures are **app warnings** (`png_app_warning`: a warning in the default build, an error
inside the simplified API, 0.1) and write nothing:

* palette: `num_trans <= 0 || num_trans > png_ptr->num_palette` (so the PLTE must have been
  written first): `"Invalid number of transparent colors specified"`. Layout: the first
  `num_trans` bytes of `trans_alpha`, one alpha per palette entry.
* gray: `tran->gray >= 1 << bit_depth`: `"Ignoring attempt to write tRNS chunk out-of-range for
  bit_depth"`. Layout: 2 bytes, the gray sample.
* RGB: 6 bytes R, G, B (2 each). If `png_ptr->bit_depth == 8` and the high byte of any is not 0:
  `"Ignoring attempt to write 16-bit tRNS chunk when bit_depth is 8"`.
* gray+alpha or RGBA: `"Can't write tRNS with an alpha channel"` (the standard forbids tRNS
  there, `png-3.md §11.3.1.1`).

### 8.12 bKGD: `png_write_bKGD`

```c
void png_write_bKGD(png_structrp png_ptr, png_const_color_16p back, int color_type);
```

`pngwutil.c:1385-1443`, `PNG_WRITE_bKGD_SUPPORTED`, flag `PNG_INFO_bKGD`. Standard:
`png-3.md §11.3.4.1`. Layout by colour type: palette 1 byte (`back->index`); other colour types
with the colour bit (RGB, RGBA) 6 bytes R, G, B u16; gray and gray+alpha 2 bytes. Checks (all
`png_warning`, nothing written): palette index `>= png_ptr->num_palette` (skipped when the MNG
empty-PLTE flag is permitted and `num_palette == 0`): `"Invalid background palette index"`;
colour, bit depth 8, high byte of a component non-zero: `"Ignoring attempt to write 16-bit bKGD
chunk when bit_depth is 8"`; gray `gray >= 1 << bit_depth`: `"Ignoring attempt to write bKGD chunk
out-of-range for bit_depth"`.

### 8.13 cICP: `png_write_cICP`

```c
void png_write_cICP(png_structrp png_ptr, png_byte colour_primaries, png_byte transfer_function,
    png_byte matrix_coefficients, png_byte video_full_range_flag);
```

`pngwutil.c:1448-1466`, `PNG_WRITE_cICP_SUPPORTED`, flag `PNG_INFO_cICP`. Layout: 4 bytes in that
order (`png-3.md §11.3.2.6`). No checks (the standard requires matrix coefficients 0 for RGB;
not enforced here). Written through `png_write_chunk_header`/`_data`/`_end` (not the complete-chunk
helper).

### 8.14 mDCV: `png_write_mDCV_fixed`

```c
void png_write_mDCV_fixed(png_structrp png_ptr, png_uint_16 red_x, png_uint_16 red_y,
    png_uint_16 green_x, png_uint_16 green_y, png_uint_16 blue_x, png_uint_16 blue_y,
    png_uint_16 white_x, png_uint_16 white_y, png_uint_32 maxDL, png_uint_32 minDL);
```

`pngwutil.c:1486-1510`, `PNG_WRITE_mDCV_SUPPORTED`, flag `PNG_INFO_mDCV` (`mastering_*`). Layout: 24
bytes: red x, red y, green x, green y, blue x, blue y, white x, white y (u16 each, units 0.00002),
`maxDL` u32, `minDL` u32 (units 0.0001 cd/m²) (`pngwutil.c:1498-1507`; `png-3.md §11.3.2.7`). No
checks and no reordering of the primaries (the standard's ordering rule is not enforced).

### 8.15 cLLI: `png_write_cLLI_fixed`

```c
void png_write_cLLI_fixed(png_structrp png_ptr, png_uint_32 maxCLL, png_uint_32 maxFALL);
```

`pngwutil.c:1470-1482`, `PNG_WRITE_cLLI_SUPPORTED`, flag `PNG_INFO_cLLI`. Layout: 8 bytes, `maxCLL`
u32, `maxFALL` u32 (`png-3.md §11.3.2.8`). No checks.

### 8.16 eXIf: `png_write_eXIf`

```c
void png_write_eXIf(png_structrp png_ptr, png_bytep exif, int num_exif);
```

`pngwutil.c:1515-1532`, `PNG_WRITE_eXIf_SUPPORTED`, flag `PNG_INFO_eXIf` (`exif`, `num_exif`).
Layout: the `num_exif` raw bytes, one `write_data_fn` call (and one CRC update) **per byte**
(`pngwutil.c:1525-1529`); chunk length `(png_uint_32)num_exif` (a negative `int` becomes a huge
length; nothing is checked, including the "MM"/"II" byte-order mark; `png-3.md §11.3.4.5`).
Written by `png_write_info` (after bKGD) and sets `PNG_WROTE_eXIf`; `png_write_end` writes it only
if that bit is clear. `png-3.md §5.6` (Figures 11-12, the lattice diagrams; Table 7 did not survive
the conversion to Markdown) places eXIf before IDAT, like sPLT, while tIME and the text chunks
connect straight to IEND; the changelog notes the eXIf text was corrected to agree with the
ordering section. When `PNG_INFO_eXIf` becomes valid only after `png_write_info`, `png_write_end`
writes eXIf after IDAT (`pngwrite.c:477-479`): that datastream does not conform, and libpng departs
from the standard here.

### 8.17 hIST: `png_write_hIST`

```c
void png_write_hIST(png_structrp png_ptr, png_const_uint_16p hist, int num_hist);
```

`pngwutil.c:1537-1563`, `PNG_WRITE_hIST_SUPPORTED`, flag `PNG_INFO_hIST`; `png_write_info` passes
`info_ptr->num_palette` as `num_hist`. Layout: `num_hist` u16 values (2 bytes per `write_data_fn`
call). If `num_hist > png_ptr->num_palette`: `png_warning("Invalid number of histogram entries
specified")`, nothing written (so a palette must have been written first); fewer entries than the
palette are allowed (the standard requires exactly one per palette entry, `png-3.md §11.3.4.2`).

### 8.18 tEXt: `png_write_tEXt`

```c
void png_write_tEXt(png_structrp png_ptr, png_const_charp key, png_const_charp text, size_t text_len);
```

`pngwutil.c:1568-1606`, `PNG_WRITE_tEXt_SUPPORTED`; called for entries with `compression ==
PNG_TEXT_COMPRESSION_NONE` (-1). Layout: keyword, 0x00, text (no terminator, may be empty)
(`png-3.md §11.3.3.2`). The keyword goes through `png_check_keyword` (8.27): invalid or empty:
`png_error("tEXt: invalid keyword")`. The `text_len` argument is **ignored**: the length is
`strlen(text)` (0 if `text` is NULL or empty, `pngwutil.c:1582-1586`), so a text with embedded NULs
is cut at the first one; `text_len > PNG_UINT_31_MAX - (key_len + 1)`: `png_error("tEXt: text
too long")`. The text content is not validated (Latin-1 is the application's job).

### 8.19 zTXt: `png_write_zTXt`

```c
void png_write_zTXt(png_structrp png_ptr, png_const_charp key, png_const_charp text, int compression);
```

`pngwutil.c:1611-1657`, `PNG_WRITE_zTXt_SUPPORTED`. `compression == PNG_TEXT_COMPRESSION_NONE`
delegates to `png_write_tEXt` (`pngwutil.c:1621-1625`); any value other than
`PNG_TEXT_COMPRESSION_zTXt` (0): `png_error("zTXt: invalid compression type")`. Layout: keyword,
0x00, compression method 0, zlib stream of `strlen(text)` bytes (`text == NULL` is the empty
string) (`png-3.md §11.3.3.3`). Errors: `"zTXt: invalid keyword"`; zlib/size failure:
`png_ptr->zstream.msg` (10.3). The compressed text is built completely in memory first
(`png_text_compress`, `zlib_text_*` parameters, owner `png_zTXt`).

### 8.20 iTXt: `png_write_iTXt`

```c
void png_write_iTXt(png_structrp png_ptr, int compression, png_const_charp key,
    png_const_charp lang, png_const_charp lang_key, png_const_charp text);
```

`pngwutil.c:1662-1757`, `PNG_WRITE_iTXt_SUPPORTED`. `compression`: `PNG_ITXT_COMPRESSION_NONE` (1) or
`PNG_TEXT_COMPRESSION_NONE` (-1): flag byte 0; `PNG_ITXT_COMPRESSION_zTXt` (2) or
`PNG_TEXT_COMPRESSION_zTXt` (0): flag byte 1; anything else `png_error("iTXt: invalid
compression")` (`pngwutil.c:1679-1693`). Layout (`png-3.md §11.3.3.4`): keyword, 0x00, compression flag, compression method 0, language tag, 0x00, translated
keyword, 0x00, text (compressed if the flag is 1). `lang`, `lang_key`, `text` NULL mean empty
strings; the language tag is **not validated** (a TODO in the source, `pngwutil.c:1706`); the
translated keyword and text are not validated as UTF-8. Errors: `"iTXt: invalid keyword"`;
uncompressed text with `strlen(text) > PNG_UINT_31_MAX - prefix_len`: `"iTXt: uncompressed text too
long"` (`pngwutil.c:1735-1736`); compression failure: `png_ptr->zstream.msg`. Note that
`png_write_info`/`png_write_end` call it for `compression > 0`, i.e. the values 1 and 2, so the
`-1`/`0` aliases are reachable only by calling it directly.

### 8.21 pHYs: `png_write_pHYs`

```c
void png_write_pHYs(png_structrp png_ptr, png_uint_32 x_pixels_per_unit,
    png_uint_32 y_pixels_per_unit, int unit_type);
```

`pngwutil.c:1877-1894`, `PNG_WRITE_pHYs_SUPPORTED`, flag `PNG_INFO_pHYs`. Layout: 9 bytes, x u32, y
u32, unit byte (0 unknown, 1 metre) (`png-3.md §11.3.4.3`). `unit_type >= PNG_RESOLUTION_LAST` (2):
`png_warning("Unrecognized unit type for pHYs chunk")` and the chunk is **still written**.

### 8.22 tIME: `png_write_tIME`

```c
void png_write_tIME(png_structrp png_ptr, png_const_timep mod_time);
```

`pngwutil.c:1901-1924`, `PNG_WRITE_tIME_SUPPORTED`, flag `PNG_INFO_tIME` (`mod_time`). Layout: 7
bytes: year u16, month, day, hour, minute, second (`png-3.md §11.3.5.1`). If `month > 12 || month <
1 || day > 31 || day < 1 || hour > 23 || second > 60`: `png_warning("Invalid time specified for
tIME chunk")`, nothing written (`pngwutil.c:1908-1914`). Not checked here: `minute` (the standard says
0..59) and `year`; `png_set_tIME` rejects `minute > 59` with `"Ignoring invalid time value"`
(`pngset.c:1165-1170`), so the gap is open only for a caller that bypasses it. Written by `png_write_info` (sets `PNG_WROTE_tIME`) or, if not yet, by
`png_write_end`.

### 8.23 oFFs: `png_write_oFFs`

```c
void png_write_oFFs(png_structrp png_ptr, png_int_32 x_offset, png_int_32 y_offset, int unit_type);
```

`pngwutil.c:1762-1778`, `PNG_WRITE_oFFs_SUPPORTED`, flag `PNG_INFO_oFFs`. A PNG extension chunk
(not in `png-3.md`; **uncertain**: defined by the PNG extensions register, not vendored here).
Layout: 9 bytes: x i32, y i32 (`png_save_int_32`), unit byte (0 pixels, 1 micrometre).
`unit_type >= PNG_OFFSET_LAST` (2): `png_warning("Unrecognized unit type for oFFs chunk")` and the
chunk is still written.

### 8.24 pCAL: `png_write_pCAL`

```c
void png_write_pCAL(png_structrp png_ptr, png_charp purpose, png_int_32 X0, png_int_32 X1,
    int type, int nparams, png_const_charp units, png_charpp params);
```

`pngwutil.c:1782-1842`, `PNG_WRITE_pCAL_SUPPORTED`, flag `PNG_INFO_pCAL`. Extension chunk, not in
`png-3.md`. Layout: purpose (sanitised by `png_check_keyword`, 1..79 bytes) 0x00, X0 i32, X1 i32,
equation type byte, parameter count byte, `units`, then the parameters (decimal strings) separated
by 0x00. The unit string is followed by 0x00 **only if** `nparams > 0`, and the last parameter has
no terminator (`pngwutil.c:1807`, `pngwutil.c:1819`). Errors: `type >= PNG_EQUATION_LAST` (4):
`png_error("Unrecognized equation type for pCAL chunk")` (checked first); purpose invalid:
`png_error("pCAL: invalid keyword")`. Allocates `nparams * sizeof(size_t)` with `png_malloc`
(`"Out of memory"` on failure; with `nparams == 0` that is `png_malloc(0)`, whose result depends
on the allocator: **uncertain**); frees it before the CRC is written. `units` and every
`params[i]` must be valid C strings (not checked). The parameter count/format validation is in
`png_set_pCAL` (`core.md`).

### 8.25 sCAL: `png_write_sCAL_s`

```c
void png_write_sCAL_s(png_structrp png_ptr, int unit, png_const_charp width, png_const_charp height);
```

`pngwutil.c:1847-1872`, `PNG_WRITE_sCAL_SUPPORTED`, flag `PNG_INFO_sCAL` (`scal_unit`,
`scal_s_width`, `scal_s_height`). Extension chunk, not in `png-3.md`. Layout: unit byte (1 metre, 2
radian), width string, 0x00, height string (no terminator), assembled in a 64-byte buffer. If
`strlen(width) + strlen(height) + 2 > 64`: `png_warning("Can't write sCAL (buffer too small)")`
and nothing is written. The unit and the numeric form of the strings are not checked (`png_set_sCAL_s`
does).

### 8.26 Unknown chunks: `write_unknown_chunks` (static)

`pngwrite.c:22-70`, `PNG_WRITE_UNKNOWN_CHUNKS_SUPPORTED`. For each `info_ptr->unknown_chunks[i]`
whose `location` has a bit in common with `where` (`PNG_HAVE_IHDR` before PLTE, `PNG_HAVE_PLTE`
after it, `PNG_AFTER_IDAT` in `png_write_end`; `pngwrite.c:35`): with
`PNG_SET_UNKNOWN_CHUNKS_SUPPORTED` the chunk is written if `png_handle_as_unknown(png_ptr, name)`
(`keep`) is not `PNG_HANDLE_CHUNK_NEVER` and (the chunk is safe-to-copy, i.e. bit 5 of the fourth
name byte is set, **or** `keep == PNG_HANDLE_CHUNK_ALWAYS` **or** `keep ==
PNG_HANDLE_CHUNK_AS_DEFAULT` and `unknown_default == PNG_HANDLE_CHUNK_ALWAYS`)
(`pngwrite.c:41-59`); without it every stored chunk is written. This is the opposite default of the
reader (discarding): a safe-to-copy chunk is written unless explicitly set to NEVER, an unsafe one
only if asked, and "it is not possible to stop the writing of all unsafe-to-copy chunks" (the
comment, `pngwrite.c:50-53`). A written chunk of size 0 first raises `png_warning("Writing
zero-length unknown chunk")`; the chunk goes out with `png_write_chunk(name, data, size)`
(`pngwrite.c:63-66`), so `size > 0x7fffffff` is `"length exceeds PNG maximum"`. The chunk *name*
is not validated. Chunks are written in the order they are stored.

### 8.27 Keyword normalisation: `png_check_keyword`

`png_check_keyword(png_ptr, key, new_key)` (`pngset.c:1981-2055`, a core function, documented in
`core.md`) is what every keyword of tEXt, zTXt, iTXt, iCCP, sPLT and the purpose of pCAL goes
through. `new_key` must have room for 80 bytes. It returns the length of the sanitised keyword (0:
the caller must `png_error`, as every chunk above does) and NUL-terminates `new_key`. Rules
(`pngset.c:1998-2034`): at most 79 bytes are taken; bytes 33..126 and 161..255 are kept; any other
byte (space, controls, 127..160) becomes a single space, runs collapse to one space, leading
spaces are dropped and a trailing space is removed (`png-3.md §11.3.3.1`: printable Latin-1, 1..79
bytes, no leading, trailing or consecutive spaces). A NULL `key`, or one that sanitises to nothing,
returns 0. Warnings (at most one per keyword): `"keyword truncated"` if more than 79 bytes were
given, else `keyword "<orig>": bad character '0x<hh>'` if a byte had to be replaced
(`pngset.c:2036-2049`). So a keyword that is only changed is **written, changed, with a
warning**; only an empty one is fatal.

## 9. Write transforms, in the order they are applied

The row pipeline of `png_write_row` (section 4) is, with the transform order fixed by
`png_do_write_transformations` (`pngwtran.c:499-572`):

```
application row (usr_width x usr_channels x usr_bit_depth)
  -> memcpy into row_buf+1
  -> png_do_write_interlace            [PNG_INTERLACE and interlaced, pass < 6]
  -> png_do_write_transformations      [if transformations != 0]:
       1. user transform function          PNG_USER_TRANSFORM
       2. strip filler / alpha channel     PNG_FILLER        png_do_strip_channel
       3. swap pixels within bytes         PNG_PACKSWAP      png_do_packswap
       4. pack to the real bit depth       PNG_PACK          png_do_pack
       5. swap bytes of 16-bit samples     PNG_SWAP_BYTES    png_do_swap
       6. shift to the significant bits    PNG_SHIFT         png_do_shift
       7. alpha first -> alpha last        PNG_SWAP_ALPHA    png_do_write_swap_alpha
       8. invert alpha                     PNG_INVERT_ALPHA  png_do_write_invert_alpha
       9. BGR -> RGB                       PNG_BGR           png_do_bgr
      10. invert monochrome                PNG_INVERT_MONO   png_do_invert
  -> png_do_write_intrapixel           [MNG filter 64 only]
  -> png_do_check_palette_indexes      [palette images, num_palette_max >= 0]
  -> png_write_find_filter             (filter, compress, write)
```

`png_do_write_transformations` (`pngwtran.c:499-572`, **exported internal**, not public):

```c
void png_do_write_transformations(png_structrp png_ptr, png_row_infop row_info);
```

NULL `png_ptr` returns; each step runs only if its bit is in `png_ptr->transformations` *and* its
`PNG_WRITE_*_SUPPORTED` is defined (all are by default; the swap needs `PNG_16BIT_SUPPORTED`
too); each operates in place on `row_buf + 1`, updating `row_info` where the pixel layout changes.
It raises no error; the pipeline's consistency check is in `png_write_row` (`"internal write
transform logic error"`, section 4). `png_row_info` (`png.h`, types.md) carries `width`,
`rowbytes`, `color_type`, `bit_depth`, `channels`, `pixel_depth`.

The setters (`pngtrans.c`, core) only set a bit and some fields; they are called after
`png_write_info` (1.5). On write they differ from the reader:

| Transform | Setter | Precondition and effect on `png_struct` | Effect on the row |
|---|---|---|---|
| user | `png_set_write_user_transform_fn` (4) | `PNG_USER_TRANSFORM`; function stored | user function called with `(png_ptr, row_info, row_buf+1)` (`pngwtran.c:507-521`) |
| filler | `png_set_filler(png_ptr, filler, loc)` (`pngtrans.c:148-229`) | RGB: `usr_channels = 4`; gray with `bit_depth >= 8`: `usr_channels = 2`; other colour types or low-depth gray: `png_app_error("png_set_filler: inappropriate color type")` / `"png_set_filler is invalid for low bit depth gray output"` (fatal by default) and nothing is set; `PNG_FLAG_FILLER_AFTER` set iff `loc == PNG_FILLER_AFTER`; the `filler` value itself is unused on write | `png_do_strip_channel(row_info, row, at_start = !(flags & PNG_FLAG_FILLER_AFTER))` removes the filler channel: XRGB/XG (loc `PNG_FILLER_BEFORE`) or RGBX/GX (`PNG_FILLER_AFTER`), 8 or 16 bit (`pngwtran.c:523-527`, `pngtrans.c:522-642`) |
| pack swap | `png_set_packswap` (`pngtrans.c:69-78`) | only if `bit_depth < 8` | `png_do_packswap`: reverses the pixel order within each byte for depth 1, 2, 4 (table lookups), acts only if `row_info->bit_depth < 8` (`pngtrans.c:483-508`) |
| pack | `png_set_packing` (`pngtrans.c:49-63`) | only if `bit_depth < 8`: sets `PNG_PACK` and `usr_bit_depth = 8` (the application supplies one byte per pixel) | `png_do_pack(row_info, row, png_ptr->bit_depth)`: only if the row is 8 bit and 1 channel, packs to depth 1, 2 or 4 (the low bits of each byte), sets `row_info->bit_depth`, `pixel_depth`, `rowbytes` (`pngwtran.c:23-159`) |
| swap | `png_set_swap` (`pngtrans.c:34-43`) | only if `bit_depth == 16` | `png_do_swap`: byte-swaps every 16-bit sample (`pngtrans.c:347-371`) |
| shift | `png_set_shift(png_ptr, true_bits)` (`pngtrans.c:83-121`) | NULL `true_bits`: returns. Any needed depth 0 or above the bit depth: `png_app_error("png_set_shift: invalid shift values")` (fatal by default) and nothing set; else copies to `png_ptr->shift`, sets `PNG_SHIFT` | `png_do_shift(row_info, row, &png_ptr->shift)`: not for palette images; per channel, shifts the sample left by `bit_depth - true_bits` and fills the vacated low bits by repeating the high bits, for depths below 8, 8 and 16 (`pngwtran.c:170-304`) |
| swap alpha | `png_set_swap_alpha` (`pngtrans.c:251-259`) | `PNG_SWAP_ALPHA` | `png_do_write_swap_alpha`: RGBA 8/16 bit ARGB to RGBA; GA 8/16 bit AG to GA; other colour types untouched (`pngwtran.c:307-398`) |
| invert alpha | `png_set_invert_alpha` (`pngtrans.c:265-273`) | `PNG_INVERT_ALPHA` (also makes `png_write_info` invert `trans_alpha`, 1.5) | `png_do_write_invert_alpha`: replaces the alpha of RGBA and GA, 8 and 16 bit, by `255 - alpha` *per byte* (so 16-bit alpha is `65535 - alpha`); no-op for other colour types (`pngwtran.c:401-493`) |
| BGR | `png_set_bgr` (`pngtrans.c:20-28`) | `PNG_BGR` | `png_do_bgr`: swaps red and blue of RGB and RGBA rows (`pngtrans.c:648-721`; colour types with the colour bit only) |
| invert mono | `png_set_invert_mono` (`pngtrans.c:278-286`) | `PNG_INVERT_MONO` | `png_do_invert`: `~byte` over a gray row (any depth), the gray channel of GA 8/16 bit (`pngtrans.c:290-340`) |
| interlace | `png_set_interlace_handling` (`pngtrans.c:127-138`) | returns 7 and sets `PNG_INTERLACE` if the image is interlaced, else returns 1 and sets nothing | `png_do_write_interlace` in `png_write_row` (11.3) |

Consequences of the fixed order that are not obvious (the first is verified by running):

* **`png_set_packing` together with `png_set_packswap`**: the pack-swap step precedes packing, and
  when the application row is still one byte per pixel (`bit_depth` 8) `png_do_packswap` does
  nothing, so the pack step then produces an unswapped row. Writing the 4-pixel 2-bit row
  `0,1,2,3` gives data byte `0x1b` with packing, `0x1b` with packing and packswap, and `0xe4`
  with packswap alone on an already packed row.
* Shift happens after packing and byte swapping and before the alpha moves: the `sig_bit` widths
  refer to the layout the shift sees.
* A transform whose bit is set but which does not apply to the colour type (swap-alpha on RGB, BGR on
  gray, invert-alpha without alpha) is a silent no-op, **but** the filler/pack/shift setters
  that change `usr_*` fields must match the IHDR or `png_write_row` stops with `"internal write
  transform logic error"` (`pngwrite.c:916-918`).
* `PNG_TRANSFORM_*` flags of `png_write_png` map 1:1 onto these setters (4, `png_write_png`).

## 10. Compression and IDAT output (internals)

All of these are exported internals or static helpers of `pngwutil.c`.

### 10.1 `png_deflate_claim` (static)

`pngwutil.c:308-452`, `static int png_deflate_claim(png_structrp png_ptr, png_uint_32 owner,
png_alloc_size_t data_size)`. Acquires `png_ptr->zstream` for one use (the IDAT stream or one
text/iCCP chunk) and initialises zlib. `owner` is the chunk name (`png_IDAT`, `png_zTXt`,
`png_iTXt`, `png_iCCP`); `data_size` is the uncompressed size (`png_image_size` for IDAT, the
input length for text) used to shrink the window.

* If `zowner != 0` (the stream is in use): the message `"<owner>: <zowner> using zstream"` is
  produced; with `PNG_RELEASE_BUILD` (true) it is a `png_warning` and, if the stream is owned by
  IDAT, `zstream.msg = "in use by IDAT"` and `Z_STREAM_ERROR` is returned; otherwise the owner is
  cleared and the claim proceeds; without `PNG_RELEASE_BUILD` it is a `png_error`
  (`pngwutil.c:312-341`).
* Parameters: IDAT: `zlib_level`, `zlib_method`, `zlib_window_bits`, `zlib_mem_level`; strategy
  `zlib_strategy` if `PNG_FLAG_ZLIB_CUSTOM_STRATEGY`, else `PNG_Z_DEFAULT_STRATEGY` (`Z_FILTERED`)
  when `do_filter != PNG_FILTER_NONE`, else `PNG_Z_DEFAULT_NOFILTER_STRATEGY` (`Z_DEFAULT_STRATEGY`)
  (`pngwutil.c:344-361`); other owners: the `zlib_text_*` values (`pngwutil.c:363-378`).
* Window shrink: if `data_size <= 16384`, `windowBits` is lowered while `data_size + 262 <=
  1 << (windowBits - 1)` (`pngwutil.c:388-402`): the smallest value reached is 9 when starting
  from 15, and an application value of 8 is left at 8.
* If the stream was initialised before and a parameter differs from the `zlib_set_*` copy,
  `deflateEnd` (warning `"deflateEnd failed (ignored)"` on failure) and re-initialise
  (`pngwutil.c:404-416`). **Observation (searched the whole tree)**: `zlib_set_level`,
  `zlib_set_method`, `zlib_set_window_bits`, `zlib_set_mem_level` and `zlib_set_strategy` are
  *never assigned* (`pngwutil.c:406-410` are their only mentions outside the declarations,
  `pngstruct.h:185-189`), so they stay 0; since the claim's `windowBits` is always at least 8 the
  comparison always differs and the `deflateReset` branch (`pngwutil.c:429-430`) is not reached:
  every claim after the first does `deflateEnd` + `deflateInit2`.
* Then `zstream.next_in/avail_in/next_out/avail_out` are cleared, `deflateReset` or
  `deflateInit2(level, method, windowBits, memLevel, strategy)`; on `Z_OK` `zowner = owner`
  and `PNG_FLAG_ZSTREAM_INITIALIZED` is set; otherwise `png_zstream_error(png_ptr, ret)` sets
  `zstream.msg` (`pngwutil.c:418-450`). Returns the zlib code. It allocates through
  `png_zalloc` (`malloc_fn`).

### 10.2 `png_compress_IDAT` (exported internal)

```c
void png_compress_IDAT(png_structrp png_ptr, png_const_bytep input, png_alloc_size_t input_len,
    int flush);
```

`pngwutil.c:931-1070`. Not public API. Compresses `input_len` bytes at `input` and writes IDAT
chunks as the output buffer fills. `flush` is a zlib flush value: `Z_NO_FLUSH` (normal; used by
`png_write_filtered_row` with one filtered row, `pngwutil.c:2753`), `Z_SYNC_FLUSH`
(`png_write_flush`, `pngwrite.c:979`), `Z_FINISH` (after the last row, `pngwutil.c:2091`).

* First call of a stream (`zowner != png_IDAT`): allocates the buffer list head
  (`png_malloc`, `PNG_COMPRESSION_BUFFER_SIZE(zbuffer_size)`) if none, else frees all but the
  first buffer; `png_deflate_claim(png_ptr, png_IDAT, png_image_size(png_ptr))`; failure:
  `png_error(png_ptr, zstream.msg)` (`pngwutil.c:935-960`).
* Loop (`pngwutil.c:969-1069`): feeds input in pieces of at most `ZLIB_IO_MAX` (a `uInt`
  maximum), calls `deflate` with `Z_NO_FLUSH` until the last piece, then `flush`. Whenever
  `avail_out == 0`, one IDAT chunk of `zbuffer_size` bytes is written with
  `png_write_complete_chunk` and `PNG_HAVE_IDAT` is set; before the **first** IDAT of the image, if
  `compression_type == PNG_COMPRESSION_TYPE_BASE`, `optimize_cmf` rewrites the zlib header
  (10.4). With `Z_SYNC_FLUSH`/`Z_FINISH` it keeps calling until zlib has no more output.
* End: on `Z_STREAM_END` with `Z_FINISH`, the remaining bytes (`zbuffer_size - avail_out`, if
  non-zero) are written as the last IDAT (again with the CMF fix if it is also the first),
  `mode |= PNG_HAVE_IDAT | PNG_AFTER_IDAT`, `zowner = 0` (`pngwutil.c:1039-1060`). So an
  image whose compressed data is empty at that point writes no further IDAT.
* Errors (`png_error`): `"Z_OK on Z_FINISH with output space"` (`deflate` returned `Z_OK` with all
  input consumed while finishing); any other zlib code: `png_zstream_error` then
  `png_error(zstream.msg)`, with messages from `png_zstream_error` (`png.c:1003`): e.g.
  `"insufficient memory"` (`Z_MEM_ERROR`), `"bad parameters to zlib"` (`Z_STREAM_ERROR`),
  `"truncated"` (`Z_BUF_ERROR`); and the callback's errors.

### 10.3 Text compression: `png_text_compress` and helpers (static)

Used by zTXt, iTXt and iCCP (`PNG_WRITE_COMPRESSED_TEXT_SUPPORTED`):

* `compression_state` (`pngwutil.c:486-492`): `input`, `input_len`, `output_len`, `output[1024]`.
  `png_text_compress_init(comp, input, input_len)` (`pngwutil.c:494-501`) zeroes `output_len`.
* `png_text_compress(png_ptr, chunk_name, comp, prefix_len)` (`pngwutil.c:504-650`): claims the
  stream (`png_deflate_claim(png_ptr, chunk_name, comp->input_len)`), compresses *the whole input
  into memory first* with `Z_FINISH` (first into `comp->output`, then into the `zbuffer_list`
  buffers of `zbuffer_size`, allocated with `png_malloc_base`), because the chunk length must be
  known before the header is written. It returns `Z_OK` only on `Z_STREAM_END` with all input
  consumed (`pngwutil.c:634-645`); then also fixes the zlib header with `optimize_cmf`. Otherwise
  it returns the zlib code with `zstream.msg` set. Limits: if the compressed size plus
  `prefix_len` (keyword and fixed bytes already counted by the caller) would reach
  `PNG_UINT_31_MAX`: `Z_MEM_ERROR` with `"compressed data too long"` (`pngwutil.c:619-623`);
  buffer allocation failure: `Z_MEM_ERROR` (no `png_error`). `zowner` is cleared at the end
  (`pngwutil.c:629`). The caller turns a non-`Z_OK` result into `png_error(zstream.msg)`.
* `png_write_compressed_data_out(png_ptr, comp)` (`pngwutil.c:653-681`): writes `comp->output_len`
  bytes: the `output` block, then each buffer of the list (`zbuffer_size` bytes each); if the
  list is shorter than `output_len`: `png_error("error writing ancillary chunked compressed
  data")` (internal inconsistency).

### 10.4 `optimize_cmf` (static) and `png_image_size` (static)

`optimize_cmf(data, data_size)` (`pngwutil.c:266-304`, `PNG_WRITE_OPTIMIZE_CMF_SUPPORTED`):
`data` is the start of a zlib stream, `data_size` the **uncompressed** size. If `data_size <=
16384`, the compression method nibble of `data[0]` is 8 and the window field is at most 7, it
lowers the window field (CINFO) while the uncompressed size fits in half the window, then
recomputes the check bits of `data[1]` so that `(CMF * 256 + FLG) mod 31 == 0` (`png-3.md
§10.1` allows a window of at most 32768 bytes; the stream stays valid because inflate needs no
extra window). Applied to the first IDAT (with `png_image_size`) and to every text stream
(`comp->input_len`).

`png_image_size(png_ptr)` (`pngwutil.c:220-257`): the size of the unfiltered image data this
stream will hold: non-interlaced `(rowbytes + 1) * height`; interlaced the sum over the seven
passes of `(PNG_ROWBYTES(pixel_depth, PNG_PASS_COLS) + 1) * PNG_PASS_ROWS`; but `0xffffffff` if
`rowbytes >= 32768 || height >= 32768` (it is only used where values below 16384 matter).

## 11. Row machinery (internals)

### 11.1 `png_write_start_row`

```c
void png_write_start_row(png_structrp png_ptr);
```

`pngwutil.c:1928-2024`. Exported internal. Called by `png_write_row` on the first row
(`pngwrite.c:802`). Allocates and initialises the per-image buffers:

* `buf_size = PNG_ROWBYTES(usr_channels * usr_bit_depth, width) + 1`; `transformed_pixel_depth =
  pixel_depth`; `maximum_pixel_depth = usr_pixel_depth`; `row_buf = png_malloc(buf_size)` (the
  first byte is `PNG_FILTER_VALUE_NONE`) (`pngwutil.c:1940-1950`).
* Under `PNG_WRITE_FILTER_SUPPORTED`: `filters = do_filter`, with UP, AVG, PAETH removed if
  `height == 1` and SUB, AVG, PAETH removed if `width == 1`; if nothing is left,
  `PNG_FILTER_NONE`; stored back in `do_filter` (`pngwutil.c:1952-1964`). If any of SUB, UP, AVG,
  PAETH is set and `try_row == NULL`, `try_row` (and `tst_row` when more than one of those is set)
  are allocated (`pngwutil.c:1966-1988`). If AVG, UP or PAETH is set, `prev_row =
  png_calloc(buf_size)` (zeros: the row above the image, `pngwutil.c:1993-1995`).
* Interlaced (`pngwutil.c:1998-2016`): without `PNG_INTERLACE`: `num_rows = (height + 7) / 8`,
  `usr_width = (width + 7) / 8` (the first pass sub-image; the application then writes each
  pass's sub-image itself); with it: `num_rows = height`, `usr_width = width`. Not interlaced:
  `num_rows = height`, `usr_width = width`.
* Errors: `"Out of memory"` (from `png_malloc`).

### 11.2 `png_write_finish_row`

```c
void png_write_finish_row(png_structrp png_ptr);
```

`pngwutil.c:2027-2092`. Exported internal. Called after each row (written or skipped):
`row_number++`; if `row_number < num_rows` return. For an interlaced image `row_number = 0` and
the pass advances: with `PNG_INTERLACE` by exactly one (including passes empty for this image;
`png_write_row` then skips all their rows); without it to the next pass whose `usr_width` and
`num_rows` (recomputed from the pass tables) are both non-zero, or 7 (`pngwutil.c:2040-2074`). If
`pass < 7`, `prev_row` is zeroed (the row above the next pass) and the function returns
(`pngwutil.c:2076-2085`). Otherwise (non-interlaced, or after pass 7) the image is complete:
`png_compress_IDAT(png_ptr, NULL, 0, Z_FINISH)` (`pngwutil.c:2091`), which writes the final IDAT
and sets `PNG_AFTER_IDAT`. It does not check that rows are not written afterwards (1.2).

### 11.3 `png_do_write_interlace`

```c
void png_do_write_interlace(png_row_infop row_info, png_bytep row, int pass);
```

`pngwutil.c:2102-2264`, under `PNG_WRITE_INTERLACING_SUPPORTED`. Exported internal. Extracts from
the full-width `row` (in place, `sp >= dp` always) the pixels of Adam7 pass `pass` (0..6): pixel
columns `png_pass_start[pass], +png_pass_inc[pass], …` with start `{0,4,0,2,0,1,0}` and step
`{8,8,4,4,2,2,1}` (`pngwutil.c:24-26`); the row *selection* uses the y tables `{0,0,4,0,2,0,1}` /
`{8,8,8,4,4,2,2}` (`pngwutil.c:28-30`), applied in `png_write_row`. These are the seven passes of
`png-3.md §8.1`. Does nothing for `pass == 6` (every pixel of every other row). Handles pixel
depths 1, 2 and 4 bit-wise (repacking into bytes, the last partial byte stored if any pixel was
taken) and all others as whole bytes `pixel_depth >> 3` (`pngwutil.c:2111-2253`). Then sets
`row_info->width = (width + inc - 1 - start) / inc` and `rowbytes` (`pngwutil.c:2255-2262`). A
resulting width of 0 is handled by the caller (`pngwrite.c:899-903`).

### 11.4 `png_write_filtered_row` (static) and the filter helpers

`png_write_filtered_row(png_ptr, filtered_row, full_row_length)` (`pngwutil.c:2745-2779`):
`png_compress_IDAT(filtered_row, full_row_length, Z_NO_FLUSH)` (the row including its filter byte);
then, if `prev_row != NULL`, swaps `prev_row` and `row_buf` (so the unfiltered row just written
becomes the previous row without copying; note the *unfiltered* row is the one kept: `best_row`
may be `try_row`, but `row_buf` is what was filtered *from*); `png_write_finish_row`; then
`flush_rows++` and, if `flush_dist > 0 && flush_rows >= flush_dist`, `png_write_flush`
(`pngwutil.c:2770-2778`).

The per-filter helpers (static, `PNG_WRITE_FILTER_SUPPORTED`) each write the filtered row into
`try_row` (first byte the filter type) and, in the costing variant, return the sum
described in 5.2, stopping early once it exceeds `lmins` (leaving `try_row` incomplete: it is then
not chosen):

| Helper | Lines | Filter |
|---|---|---|
| `png_setup_sub_row(png_ptr, bpp, row_bytes, lmins)` / `png_setup_sub_row_only(png_ptr, bpp, row_bytes)` | `pngwutil.c:2277-2314`, `pngwutil.c:2316-2336` | Sub: first `bpp` bytes copied, then `row[i] - row[i-bpp]`. The first `bpp` bytes are not subject to the early exit. |
| `png_setup_up_row(png_ptr, row_bytes, lmins)` / `png_setup_up_row_only(png_ptr, row_bytes)` | `pngwutil.c:2338-2364`, `pngwutil.c:2365-2379` | Up: `row[i] - prev_row[i]` |
| `png_setup_avg_row(png_ptr, bpp, row_bytes, lmins)` / `png_setup_avg_row_only(png_ptr, bpp, row_bytes)` | `pngwutil.c:2381-2420`, `pngwutil.c:2421-2441` | Average: first `bpp` bytes `row[i] - prev[i]/2`, then `row[i] - (prev[i] + left)/2` |
| `png_setup_paeth_row(png_ptr, bpp, row_bytes, lmins)` / `png_setup_paeth_row_only(png_ptr, bpp, row_bytes)` | `pngwutil.c:2443-2503`, `pngwutil.c:2504-2545` | Paeth: first `bpp` bytes `row[i] - prev[i]`, then the Paeth predictor |

All arithmetic is modulo 256 (`& 0xff`). The `*_row_only` variants are used when a single filter
is selected.

## 12. Index of the remaining names

Public functions not given their own entry above, and where they are: `png_write_info_before_PLTE`,
`png_write_info`, `png_write_row`, `png_write_rows`, `png_write_image`, `png_write_end`,
`png_write_png`, `png_set_flush`, `png_write_flush`: section 4; `png_set_filter`,
`png_set_filter_heuristics`, `png_set_filter_heuristics_fixed`, `png_set_compression_*`,
`png_set_text_compression_*`: section 5; `png_save_uint_16`, `png_save_uint_32`,
`png_convert_from_struct_tm`, `png_convert_from_time_t`, `png_write_sig`, `png_write_chunk`,
`png_write_chunk_start`, `png_write_chunk_data`, `png_write_chunk_end`: section 6;
`png_image_write_to_file`, `png_image_write_to_memory`, `png_image_write_to_stdio`: section 7;
`png_set_write_fn`, `png_set_write_status_fn`, `png_set_write_user_transform_fn`,
`png_create_write_struct`, `png_create_write_struct_2`, `png_destroy_write_struct`: sections 2-4.
Static functions of the writer, with the section that describes them: `write_unknown_chunks`
(8.26), `png_write_destroy` (3), `png_do_write_intrapixel` (4, `png_write_row` step 8),
`png_image_write_init`, `png_image_write_main`, `png_image_set_PLTE`, `png_unpremultiply`,
`png_write_image_8bit`, `png_write_image_16bit`, `image_memory_write`, `image_memory_flush`,
`png_image_write_memory` (7), `png_do_pack`, `png_do_shift`, `png_do_write_swap_alpha`,
`png_do_write_invert_alpha` (9), `png_deflate_claim` (10.1), `png_text_compress`,
`png_text_compress_init`, `png_write_compressed_data_out` (10.3), `optimize_cmf`, `png_image_size`
(10.4), `png_write_chunk_header`, `png_write_complete_chunk` (6), `png_write_filtered_row` and the
`png_setup_*` helpers (11.4).
