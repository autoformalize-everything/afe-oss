# libpng 1.6.59: the shared core (`png.c`, `pngget.c`, `pngset.c`, `pngmem.c`, `pngerror.c`, `pngtrans.c`)

Written by the `libpng/surface-area/core` task. It documents everything those six files define
outside the reader and the writer: version checks, CRC, colour-space and gamma helpers, the
`png_info` lifetime (`png.c`), the `png_get_*` accessors (`pngget.c`), the `png_set_*` setters
(`pngset.c`), allocation (`pngmem.c`), errors and warnings (`pngerror.c`) and the transforms shared
by both directions (`pngtrans.c`). Sources: `upstream/` (libpng v1.6.59). Citations are
`file.c:LINE` into those sources; every one was read at that place. The reader and writer parts are
`read.md` and `write.md`; the types and macros are `types.md`.

## 0. How to read this document

**Build configuration.** The default build is the one described: `scripts/pnglibconf.h.prebuilt`
(reading and writing, floating point, fixed point, `setjmp`, user memory, user limits, all
ancillary chunks, `PNG_WARNINGS_SUPPORTED`, `PNG_ERROR_TEXT_SUPPORTED`, `PNG_CONSOLE_IO_SUPPORTED`).
CMake either generates `pnglibconf.h` from `scripts/pnglibconf.dfa` or copies that prebuilt file
(`CMakeLists.txt:451-462`, `CMakeLists.txt:488-495`); the two are meant to agree and **I read only
the prebuilt one** (uncertain whether the generated one differs in any macro that matters here).
Settings of that file used below: `PNG_USER_WIDTH_MAX` = `PNG_USER_HEIGHT_MAX` = 1000000,
`PNG_USER_CHUNK_CACHE_MAX` = 1000, `PNG_USER_CHUNK_MALLOC_MAX` = 8000000, `PNG_ZBUF_SIZE` = 8192,
`PNG_IDAT_READ_SIZE` = `PNG_ZBUF_SIZE`, `PNG_GAMMA_THRESHOLD_FIXED` = 5000, `PNG_sCAL_PRECISION` = 5,
`PNG_MAX_GAMMA_8` = 11. Not defined in the default build (so the code behind them is dead, and a
function that exists only under them is not in `surface-area.json`):
`PNG_FIXED_POINT_MACRO_SUPPORTED` (so `png_fixed` and `png_fixed_ITU` are real functions, not
macros: `pngpriv.h:815-819`), `PNG_BENIGN_WRITE_ERRORS_SUPPORTED`, `PNG_ERROR_NUMBERS_SUPPORTED`
(`png_set_strip_error_numbers`, `pngerror.c:748-755`), `PNG_MAX_MALLOC_64K`, the `PNG_*_API_SUPPORTED`
SIMD options, `PNG_DISABLE_ADLER32_CHECK_SUPPORTED`. `PNG_FLOATING_ARITHMETIC_SUPPORTED` **is**
defined, so the integer fallbacks (`png_log8bit`, `png_exp`, the 64-bit `png_muldiv`) are not compiled.
`PNG_RELEASE_BUILD` is 1 (`PNG_LIBPNG_BUILD_BASE_TYPE` is `PNG_LIBPNG_BUILD_STABLE`, `png.h:310`;
`pngpriv.h:446-448`), which matters for application warnings (section 2).

**Each function entry** gives: the exact signature (taken from `surface-area.json`, which is
generated from `png.h`/`pngpriv.h`), where it is declared and defined, the macro whose absence
removes it ("Guard"), and what it does. *Exported internal* means a non-static function that
`pngpriv.h` declares with `PNG_INTERNAL_FUNCTION` but `png.h` does not: it is **not part of the
public API**, an application must not call it, and it is documented because the other files (and the
formalization) rely on it. Return values and errors are stated for the default build. "NULL rule"
below means: if `png_ptr` (and, for the accessors, `info_ptr`) is `NULL` the function returns 0 /
`NULL` / does nothing, with no warning or error.

**Error vocabulary** (details in section 2): `png_error` and `png_chunk_error` never return to their
caller; `png_warning` and `png_chunk_warning` return; `png_benign_error` is, in the default build,
a **warning** on a read struct and an **error** on a write struct; `png_app_error` is an **error** and
`png_app_warning` a **warning** in the default build. `png_chunk_*` prefix the message with the chunk
name.

**Citation of the standard.** The only standard-level claims here are about the field layout of the
chunks the accessors expose; for the chunk definitions see `png-3.md §11.3` (ancillary chunks) and
`png-3.md §11.2` (critical chunks); the cICP, mDCV and cLLI chunks are `png-3.md §11.3.2.6`,
`png-3.md §11.3.2.7` and `png-3.md §11.3.2.8`: units 0.00002 for the mDCV chromaticities and 0.0001
cd/m² for the mDCV luminances and the cLLI levels, which libpng stores unscaled in `png_uint_16` /
`png_uint_32`; the cICP matrix-coefficients field shall be 0 (`png-3.md §11.3.2.6`); tIME ranges are
`png-3.md §11.3.5.1`; IHDR is `png-3.md §11.2.1`.

## 1. Lifetimes: who creates, who owns, who frees

### 1.1 Creating a `png_struct`

`png_create_read_struct` (`pngread.c:24-35`) is `png_create_read_struct_2` with no user allocator;
`png_create_write_struct` (`pngwrite.c:544-553`) is likewise `png_create_write_struct_2`
(`pngwrite.c:558-618`). Both call the shared `png_create_png_struct` (`png.c:258-362`), which:

1. builds a *temporary* `png_struct` on the C stack (`create_struct`, zeroed, `png.c:273`) and
   installs the user's memory functions (`png_set_mem_fn`, `png.c:299`) and error/warning functions
   (`png_set_error_fn`, `png.c:311`) in it, so that the user allocator can be called and can call
   `png_error`;
2. points the temporary's `jmp_buf_ptr` at a local `jmp_buf` (`png.c:323-325`): an error during
   creation `longjmp`s to `png.c:314` and the function returns `NULL` (`png.c:361`);
3. checks the application's version string (`png_user_version_check`, `png.c:329`): on mismatch it
   has already issued the warning "Application built with libpng-X but running with 1.6.59" (through the
   *user's* warning function) and creation returns `NULL`;
4. allocates the real `png_struct` with `png_malloc_warn` (`png.c:331-332`): out of memory gives a
   warning "Out of memory" and `NULL`;
5. wires `zstream.zalloc = png_zalloc`, `zfree = png_zfree`, `opaque = png_ptr` (`png.c:339-341`),
   clears the temporary jmp_buf pointers (`png.c:345-347`) and copies the temporary over the new
   struct (`png.c:350`).

So a freshly created `png_struct` has **no `jmp_buf`**: until the application calls
`png_set_longjmp_fn` (or the `png_jmpbuf` macro, `png.h:973-974`), the first `png_error` with the
default error function calls `png_longjmp`, finds `longjmp_fn == NULL` and calls `abort()`
(`pngerror.c:676-690`). The initial user limits are `PNG_USER_WIDTH_MAX` etc. (`png.c:275-292`).

The reader's extras (`pngread.c:52-76`): `mode = PNG_IS_READ_STRUCT`, `IDAT_read_size =
PNG_IDAT_READ_SIZE`, flag `PNG_FLAG_BENIGN_ERRORS_WARN` (benign read errors are warnings) and, because
`PNG_RELEASE_BUILD` is 1, `PNG_FLAG_APP_WARNINGS_WARN`; `png_set_read_fn(png_ptr, NULL, NULL)` installs
the default stdio read function. The writer's (`pngwrite.c:566-606`): `mode == 0` (write struct),
`zbuffer_size = PNG_ZBUF_SIZE`, the zlib parameters, **no** `PNG_FLAG_BENIGN_ERRORS_WARN` (the
`PNG_BENIGN_WRITE_ERRORS_SUPPORTED` block at `pngwrite.c:596-600` is not compiled, so benign errors on
write are errors) and `PNG_FLAG_APP_WARNINGS_WARN` (`pngwrite.c:606-608`).

### 1.2 Creating and destroying a `png_info`

`png_create_info_struct` (`png.c:365-388`) allocates `sizeof(png_info)` through `png_malloc_base`
with the `png_struct`'s allocator (so the user's `malloc_fn`), **never raises an error** (it returns
`NULL` on failure) and zeroes the block: `valid == 0`, `free_me == 0`, every pointer `NULL`. A
`png_info` is not tied to a particular `png_struct`; it must be destroyed with one that has the same
`free_fn`.

`png_destroy_info_struct` (`png.c:398-425`) sets `*info_ptr_ptr = NULL` *first* (`png.c:419`, so a
re-entry through an error cannot free it twice), calls `png_free_data(png_ptr, info_ptr,
PNG_FREE_ALL, -1)`, zeroes the block and frees it. `png_destroy_read_struct` (`pngread.c:832-855`)
destroys `end_info` and then `info` through it, sets `*png_ptr_ptr = NULL`, frees the reader's
buffers (`png_read_destroy`, `pngread.c:762-828`: gamma tables, `big_row_buf`, `big_prev_row`,
`read_buffer`, `palette`, `trans_alpha`, the inflate stream, the progressive `save_buffer`, the
pending unknown chunk, `chunk_list`) and then frees the struct itself with `png_destroy_png_struct`
(`pngmem.c:23-40`: it copies the struct to a stack `dummy_struct`, zeroes the original, frees it with
the dummy's `free_fn`, then frees the `jmp_buf` with `png_free_jmpbuf`, `pngerror.c:612-649`).
`png_destroy_write_struct` (`pngwrite.c:1037-1054`) does the same for one `info` (no `end_info`;
`png_write_destroy`, `pngwrite.c:987-1027`). All of them do nothing for a `NULL` `*png_ptr_ptr`.
After a destroy call the pointers the application passed by address are `NULL`; a copy it made
earlier dangles.

### 1.3 What a `png_info` owns: `free_me`, `PNG_FREE_*`, `png_data_freer`

`png_info` holds *pointers*, and `info_ptr->free_me` (`pnginfo.h:213`) is the bit mask saying which
of them libpng allocated and must free (`png_free_data`, `png.c:482-683`). Every setter that copies
its argument sets its bit (e.g. `png_set_PLTE` `pngset.c:829`, `png_set_text_2` `pngset.c:1012`);
the reader's handlers call those setters, so data read from a file is owned by libpng. A pointer the
application stored itself (`png_set_rows`, which sets no `free_me` bit, `pngset.c:1776-1793`) is the
application's: `png_free_data` skips any item whose `PNG_FREE_*` bit is not in `free_me`.

The `PNG_FREE_*` values are in `png.h:1838-1853`: `PNG_FREE_HIST` 0x0008, `PNG_FREE_ICCP` 0x0010,
`PNG_FREE_SPLT` 0x0020, `PNG_FREE_ROWS` 0x0040, `PNG_FREE_PCAL` 0x0080, `PNG_FREE_SCAL` 0x0100,
`PNG_FREE_UNKN` 0x0200, `PNG_FREE_PLTE` 0x1000, `PNG_FREE_TRNS` 0x2000, `PNG_FREE_TEXT` 0x4000,
`PNG_FREE_EXIF` 0x8000, `PNG_FREE_ALL` 0xffff, and `PNG_FREE_MUL` 0x4220 (the three array-valued
items: sPLT, text, unknown). `png_free_data(png_ptr, info_ptr, mask, num)`: frees every item in
`mask & free_me`; for the three `PNG_FREE_MUL` items `num` selects one entry (`num != -1`) or all
(`-1`); frees also clear the matching `valid` bit (`PNG_INFO_tRNS`, `sCAL`, `pCAL`, `iCCP`, `eXIf`,
`hIST`, `PLTE`, `IDAT`, and `sPLT` only when all of them are freed) and the counters; finally it
clears the freed bits from `free_me`, except that for a single-entry free it keeps the
`PNG_FREE_MUL` bits (`png.c:679-682`). `png_data_freer` (`png.c:463-480`) hands ownership over:
`PNG_DESTROY_WILL_FREE_DATA` (1, `png.h:1834`) *sets* the bits of `mask` in `free_me` (libpng will
free that data at destroy time), `PNG_USER_WILL_FREE_DATA` (2, `png.h:1836`) *clears* them (the
application will); any other `freer` value is `png_error` "Unknown freer parameter in
png_data_freer". Note the cast is to the application's data: after `PNG_DESTROY_WILL_FREE_DATA`
libpng will `png_free` the pointer, so it must have come from `png_malloc` with the same allocator.

What `png_struct` owns (not `free_me`-tracked): its own copies of the palette (`png_ptr->palette`,
`pngset.c:813-819`) and of `trans_alpha` (`pngset.c:1226-1231`), made separately from the info's so
that freeing the info never frees what the row transforms use; the `chunk_list` of
`png_set_keep_unknown_chunks`; the `jmp_buf` if larger than `jmp_buf_local`; buffers of the reader
and writer; the gamma tables. All are freed by the destroy functions.

### 1.4 Lifetimes of pointers handed out

The `png_get_*` accessors return pointers *into* the `png_info` (`png_get_PLTE`, `png_get_text`,
`png_get_tRNS`, `png_get_iCCP`, `png_get_sPLT`, `png_get_unknown_chunks`, `png_get_rows`, ...): they
stay valid until the next setter or `png_free_data` for that item, or until the `png_info` is
destroyed. The setters copy their input (except `png_set_rows`, which stores the pointer), so the
input may be freed after the call.

## 2. Errors, warnings and `setjmp`/`longjmp`

**`png_error`** (`pngerror.c:38-49`) calls the user's `error_fn` if there is one; if `error_fn` is
`NULL` **or returns**, it calls `png_default_error` (`pngerror.c:657-669`), which prints
`libpng error: <message>` to `stderr` (when `PNG_CONSOLE_IO_SUPPORTED`, on in the default build) and
calls `png_longjmp(png_ptr, 1)`. `png_longjmp` (`pngerror.c:671-691`) calls `longjmp_fn(*jmp_buf_ptr,
val)` if both are set, else `abort()`. So `png_error` never returns, whatever the user's function does.
**`png_warning`** (`pngerror.c:176-185`) calls `warning_fn`, or the default (`fprintf(stderr, "libpng
warning: %s")`, `pngerror.c:699-709`), and returns; with `png_ptr == NULL` it still reaches the default
warning function. `png_set_error_fn` (`pngerror.c:717-731`) sets `error_ptr`, `error_fn`, `warning_fn`
(either function `NULL` selects the default); `png_get_error_ptr` returns `error_ptr`.

**Chunk-qualified** forms (`png_chunk_error`, `png_chunk_warning`, `png_chunk_benign_error`) format
`png_ptr->chunk_name` first (`png_format_buffer`, `pngerror.c:379-421`): four bytes, a byte that is
not a letter written as `[HH]` (hex), then `": "` and the message cut to 195 bytes. So a message
reaches the user's function as `IHDR: Invalid ...`. `png_chunk_error` exists only with
`PNG_READ_SUPPORTED` and `PNG_ERROR_TEXT_SUPPORTED`; `png_chunk_warning` needs
`PNG_WARNINGS_SUPPORTED`.

**Benign errors** (`PNG_BENIGN_ERRORS_SUPPORTED`, on). `png_benign_error` (`pngerror.c:307-335`) is a
warning if `PNG_FLAG_BENIGN_ERRORS_WARN` is set and `png_error` otherwise; on a read struct with a
non-zero `chunk_name` it uses the chunk-qualified function. The flag is set at creation of a read
struct and not of a write struct (section 1.1), so **in the default build a benign error is a
warning when reading and an error when writing**. `png_set_benign_errors(png_ptr, allowed)`
(`pngset.c:1925-1943`) sets (`allowed != 0`) or clears the three flags
`PNG_FLAG_BENIGN_ERRORS_WARN | PNG_FLAG_APP_WARNINGS_WARN | PNG_FLAG_APP_ERRORS_WARN`; the manual
(`libpng-manual.txt:4307-4317`) mentions only `png_benign_error`: the effect on the two application
flags below is not in the manual.

**Application errors and warnings** (`png_app_error`, `png_app_warning`, `pngerror.c:337-361`) report
misuse by the application: a warning if `PNG_FLAG_APP_ERRORS_WARN` / `PNG_FLAG_APP_WARNINGS_WARN` is
set, else `png_error`. Defaults: `PNG_FLAG_APP_WARNINGS_WARN` is set at creation (release build),
`PNG_FLAG_APP_ERRORS_WARN` is not: **an application error is an error, an application warning is a
warning**, until `png_set_benign_errors(png_ptr, 1)` turns both into warnings.

**`png_chunk_report(png_ptr, message, error)`** (`pngerror.c:476-513`) is the setters' way to report a
problem with data. The levels are `PNG_CHUNK_WARNING` 0, `PNG_CHUNK_WRITE_ERROR` 1, `PNG_CHUNK_ERROR` 2
(`pngpriv.h:2053-2055`). On a **read** struct, a level below `PNG_CHUNK_ERROR` is a chunk warning and
`PNG_CHUNK_ERROR` is a chunk benign error; on a **write** struct, a level below `PNG_CHUNK_WRITE_ERROR`
is an application warning and the rest are application errors. Every call in `pngset.c` uses
`PNG_CHUNK_WRITE_ERROR`, so: a setter that detects bad data raises `png_error`
(through `png_app_error`) on a write struct in the default build, and only a chunk warning on a read
struct, after which it returns without storing.

**`jmp_buf`** (`PNG_SETJMP_SUPPORTED`, on). `png_set_longjmp_fn(png_ptr, longjmp_fn, jmp_buf_size)`
(`pngerror.c:543-610`) returns the `jmp_buf*` the application must `setjmp` on and records `longjmp_fn`
(normally `longjmp`). The first call uses `jmp_buf_local` inside `png_struct` if `jmp_buf_size` fits,
else `png_malloc_warn`s a buffer (`NULL` on failure, `pngerror.c:569-573`). A later call checks the
size: `png_error` "Libpng jmp_buf still allocated" if the library-allocated one is not the local one
(`pngerror.c:583-593`), and `png_warning` "Application jmp_buf size changed" plus a `NULL` return
if `jmp_buf_size` differs (`pngerror.c:598-602`). The macro `png_jmpbuf(png_ptr)` is
`(*png_set_longjmp_fn((png_ptr), longjmp, (sizeof (jmp_buf))))` (`png.h:973-974`): a `NULL` return is
dereferenced. `png_free_jmpbuf` (`pngerror.c:612-649`, internal) frees a library-allocated buffer
during destruction, arming a stack `jmp_buf` so that an error inside `png_free` comes back.
`png_longjmp` is the application's way to raise the same jump; it does not return.

**State after a `longjmp`.** libpng does no cleanup on the way out: the `png_struct` is left
mid-operation (`mode` bits, `zowner`, the inflate/deflate stream, the row buffers) and a `png_info` may
be half filled (for example `png_set_pCAL` sets `PNG_FREE_PCAL` after the first allocation
but `PNG_INFO_pCAL` only at the end, `pngset.c:551-603`). What is supported afterwards is
destruction: `png_destroy_read_struct`, `png_destroy_write_struct`, `png_destroy_info_struct`, and
`png_free_data`, which free by `free_me` bit and tolerate `NULL` members; the manual's own example
does exactly this (`libpng-manual.txt:419-427`). The simple accessors that only read a field
(`png_get_error_ptr`, `png_get_io_ptr`, `png_get_mem_ptr`, `png_get_user_*`) also remain safe. Calling
read/write functions again on the same `png_struct` is **not** supported by the manual and I have not
analysed what the code would do (uncertain; the inflate stream and `mode` are not reset). The
`jmp_buf` stays registered, so an application may `setjmp` again before destroying.
`png_create_*_struct` failing returns `NULL` (section 1.1). The simplified API has its own
`setjmp` layer: `png_safe_execute`, `png_safe_error` (`pngerror.c:757-849`).

**Strings.** Messages are not translated and `PNG_ERROR_TEXT_SUPPORTED` (on) keeps them: if it were
off, `png_error` would be replaced by `png_err` with an empty message (`pngerror.c:50-66`). Exact
messages are quoted in each entry.

## 3. Memory

**Allocation path.** Everything libpng allocates goes through `png_malloc_base` (`pngmem.c:67-99`):
refuse sizes above `PNG_SIZE_MAX`, call `png_ptr->malloc_fn(png_ptr, size)` if the application set
one (`png_set_mem_fn` or the `_2` creators; `PNG_USER_MEM_SUPPORTED`, on), else `malloc`. Freeing is
`png_free` (`pngmem.c:233-245`): `png_ptr->free_fn`, else `free`; `NULL` pointers are ignored. The
user's `malloc_fn` has the signature `png_voidp (*)(png_structp, png_alloc_size_t)` and `free_fn`
`void (*)(png_structp, png_voidp)`; it receives the `png_struct` (so it can use
`png_get_mem_ptr`), may return `NULL`, and must not return unaligned memory. Three wrappers differ only
in what a failure does: `png_malloc` raises `png_error` "Out of memory" (`pngmem.c:172-187`),
`png_malloc_warn` a `png_warning` "Out of memory" and returns `NULL` (`pngmem.c:213-228`),
`png_malloc_base` neither. `png_calloc` is `png_malloc` plus `memset 0` (`pngmem.c:48-60`).
`png_malloc_default`/`png_free_default` (`PNG_USER_MEM_SUPPORTED`, deprecated) always use the C library.

**What is allocated, and when.** `png_create_png_struct`: the `png_struct` (`png_malloc_warn`).
`png_create_info_struct`: the `png_info` (`png_malloc_base`). `png_set_longjmp_fn`: a `jmp_buf` only if
the app's is larger than `jmp_buf_local`. Setters (section 4): copies of the data, 256-entry buffers for
the palette (two, 768 bytes each, `png_calloc`, `pngset.c:815-818`), `trans_alpha` (two of 256 bytes,
`png_malloc`, `pngset.c:1211-1229`) and hIST (256 `png_uint_16`, `pngset.c:417-418`); the text, sPLT
and unknown-chunk arrays grow with `png_realloc_array` (`pngmem.c:131-165`: new array of
`old+add` elements, the old contents copied, the new ones zeroed, the old array freed by the caller).
The reader additionally allocates row buffers, the inflate buffers, `read_buffer`, gamma tables
(`png_build_gamma_table`, `png.c:3615-3763`) and the transforms' tables; the writer its row and filter
buffers and compression buffers: see `read.md` and `write.md`.

**Limits** (set at creation, `png.c:275-292`; `PNG_USER_LIMITS_SUPPORTED`, on):

| limit | default | set / get | enforced |
|---|---|---|---|
| `user_width_max`, `user_height_max` | 1000000 | `png_set_user_limits` / `png_get_user_width_max`, `png_get_user_height_max` | `png_check_IHDR` warns "Image width exceeds user limit in IHDR" / "Image height exceeds user limit in IHDR" and then raises `png_error` "Invalid IHDR data" (`png.c:2012-2018`, `png.c:2034-2040`, `png.c:2120-2121`) |
| `user_chunk_cache_max` | 1000 | `png_set_chunk_cache_max` / `png_get_chunk_cache_max` | read side only: each stored text/zTXt/iTXt, sPLT or unknown chunk decrements it; 0 means no limit; with the stored count N the code stores N-2 chunks and drops the rest (derived from `pngrutil.c:1576-1590` for sPLT and `pngrutil.c:2917-2930` for unknown chunks: when the counter reaches 1 further chunks are rejected, with a warning "No space in chunk cache for sPLT" or a benign error "no space in chunk cache") |
| `user_chunk_malloc_max` | 8000000 bytes | `png_set_chunk_malloc_max` / `png_get_chunk_malloc_max` | via `png_chunk_max` (`pngpriv.h:1126`): the longest chunk the reader will buffer (`png_read_buffer`, `pngrutil.c:380`), the longest ICC profile (`png_icc_check_length`, `png.c:1606`); `png_set_chunk_malloc_max(png_ptr, 0)` means no limit (`PNG_SIZE_MAX`, `pngset.c:1909-1914`) |
| `PNG_UINT_31_MAX` (0x7fffffff) | fixed | | the largest width, height and chunk length (`png_check_IHDR`, `png.c:1975`, `png.c:2027`) |
| architecture | derived | | width so large that a row would overflow `size_t` is refused (`png.c:1989-2009`) |

The limits on image size and chunk size are read-side checks; the writer only checks the image
dimensions (through `png_set_IHDR` -> `png_check_IHDR`).

## 4. The accessors and setters, chunk by chunk

`valid` is `png_info::valid` (`pnginfo.h`), a mask of `PNG_INFO_*` (`png.h:730-761`): `gAMA` 0x1,
`sBIT` 0x2, `cHRM` 0x4, `PLTE` 0x8, `tRNS` 0x10, `bKGD` 0x20, `hIST` 0x40, `pHYs` 0x80, `oFFs` 0x100,
`tIME` 0x200, `pCAL` 0x400, `sRGB` 0x800, `iCCP` 0x1000, `sPLT` 0x2000, `sCAL` 0x4000, `IDAT` 0x8000,
`eXIf` 0x10000, `cICP` 0x20000, `cLLI` 0x40000, `mDCV` 0x80000. (`acTL`, `fcTL`, `fdAT`,
`png.h:759-761`, are defined but no function of the core sets them.) `png_get_valid`
(`pngget.c:18-37`) reads it, `png_set_invalid` (`pngset.c:1858-1863`) clears bits.

Common rules. **Getters** return the chunk's `PNG_INFO_*` bit (0 if absent or any required pointer is
`NULL`, **in which case no output is written**); an output pointer the entry says may be `NULL` is
skipped. **Setters** return nothing; all take `png_ptr`, `info_ptr` and do nothing if either is `NULL`
(unless noted); they set the `valid` bit last, and *none checks that the image header was set first
or that the chunk is allowed for the colour type* (that is checked when the writer emits the chunk, in
`write.md`). The `*_fixed` forms take/return `png_fixed_point` (`int`, value x 100000); the `double`
forms are the same with `PNG_FLOATING_POINT_SUPPORTED` (on): they convert with `png_fixed`
(setters; error "fixed point overflow in <name>" if the value does not fit) or `png_float`
(getters: `.00001 * fixed`, `pngpriv.h:797`).

| chunk | getters | setters | `valid` bit | what the setter checks |
|---|---|---|---|---|
| IHDR | `png_get_IHDR` (and the easy-access `png_get_image_width`, `png_get_image_height`, `png_get_bit_depth`, `png_get_color_type`, `png_get_filter_type`, `png_get_interlace_type`, `png_get_compression_type`, `png_get_channels`, `png_get_rowbytes`) | `png_set_IHDR` | none | `png_check_IHDR` (warnings, then `png_error` "Invalid IHDR data"); computes `channels`, `pixel_depth`, `rowbytes` |
| PLTE | `png_get_PLTE` | `png_set_PLTE` | `PNG_INFO_PLTE` | length 1..2^bit_depth (palette images) or 1..256 (others), 0 only if MNG empty-PLTE is permitted; copies into two 256-entry buffers |
| tRNS | `png_get_tRNS`, (`png_get_valid`) | `png_set_tRNS` | `PNG_INFO_tRNS` | warning if a sample exceeds the bit depth; no check of colour type |
| bKGD | `png_get_bKGD` | `png_set_bKGD` | `PNG_INFO_bKGD` | nothing |
| cHRM | `png_get_cHRM`, `png_get_cHRM_fixed`, `png_get_cHRM_XYZ`, `png_get_cHRM_XYZ_fixed` | `png_set_cHRM`, `png_set_cHRM_fixed`, `png_set_cHRM_XYZ`, `png_set_cHRM_XYZ_fixed` | `PNG_INFO_cHRM` | the xy forms nothing; the XYZ forms convert with `png_xy_from_XYZ` and `png_app_error` "invalid cHRM XYZ" |
| gAMA | `png_get_gAMA`, `png_get_gAMA_fixed` | `png_set_gAMA`, `png_set_gAMA_fixed` | `PNG_INFO_gAMA` | nothing (the double form: `png_fixed` range) |
| sRGB | `png_get_sRGB` | `png_set_sRGB`, `png_set_sRGB_gAMA_and_cHRM` | `PNG_INFO_sRGB` | nothing (the intent is not range checked) |
| iCCP | `png_get_iCCP` | `png_set_iCCP` | `PNG_INFO_iCCP` | `compression_type` must be 0 (`png_app_error`); copies name and profile |
| sBIT | `png_get_sBIT` | `png_set_sBIT` | `PNG_INFO_sBIT` | nothing |
| hIST | `png_get_hIST` | `png_set_hIST` | `PNG_INFO_hIST` | needs `num_palette` in 1..256, else warning and nothing stored |
| pHYs | `png_get_pHYs`, `png_get_pHYs_dpi`, `png_get_x_pixels_per_meter`, `png_get_y_pixels_per_meter`, `png_get_pixels_per_meter`, `png_get_x_pixels_per_inch`, `png_get_y_pixels_per_inch`, `png_get_pixels_per_inch`, `png_get_pixel_aspect_ratio`, `png_get_pixel_aspect_ratio_fixed` | `png_set_pHYs` | `PNG_INFO_pHYs` | nothing (the unit is not range checked) |
| oFFs | `png_get_oFFs`, `png_get_x_offset_pixels`, `png_get_y_offset_pixels`, `png_get_x_offset_microns`, `png_get_y_offset_microns`, `png_get_x_offset_inches`, `png_get_y_offset_inches`, `png_get_x_offset_inches_fixed`, `png_get_y_offset_inches_fixed` | `png_set_oFFs` | `PNG_INFO_oFFs` | nothing |
| pCAL | `png_get_pCAL` | `png_set_pCAL` | `PNG_INFO_pCAL` | type 0..3, `nparams` 0..255, each parameter a valid fp string |
| sCAL | `png_get_sCAL`, `png_get_sCAL_fixed`, `png_get_sCAL_s` | `png_set_sCAL`, `png_set_sCAL_fixed`, `png_set_sCAL_s` | `PNG_INFO_sCAL` | unit 1 or 2; positive width and height as fp strings |
| sPLT | `png_get_sPLT` | `png_set_sPLT` | `PNG_INFO_sPLT` | non-NULL name and entries per palette |
| tIME | `png_get_tIME` | `png_set_tIME` | `PNG_INFO_tIME` | month 1..12, day 1..31, hour 0..23, minute 0..59, second 0..60, else warning |
| tEXt, zTXt, iTXt | `png_get_text` | `png_set_text` (`png_set_text_2`) | none (`num_text`) | compression in range, key non-NULL; the keyword is *not* checked here (the writer does, `png_check_keyword`) |
| eXIf | `png_get_eXIf_1` (`png_get_eXIf` does not work) | `png_set_eXIf_1` (`png_set_eXIf` does not work) | `PNG_INFO_eXIf` | nothing |
| cICP | `png_get_cICP` | `png_set_cICP` | `PNG_INFO_cICP` | matrix coefficients must be 0 |
| cLLI | `png_get_cLLI`, `png_get_cLLI_fixed` | `png_set_cLLI`, `png_set_cLLI_fixed` | `PNG_INFO_cLLI` | each level <= 0x7FFFFFFF |
| mDCV | `png_get_mDCV`, `png_get_mDCV_fixed` | `png_set_mDCV`, `png_set_mDCV_fixed` | `PNG_INFO_mDCV` | each chromaticity in -1..131071 (x 100000; halved, then 0..65535), levels <= 0x7FFFFFFF |
| unknown | `png_get_unknown_chunks` | `png_set_unknown_chunks`, `png_set_unknown_chunk_location` | none (`unknown_chunks_num`) | location is one of the three bits |
| image rows | `png_get_rows` | `png_set_rows` | `PNG_INFO_IDAT` | nothing |

Note (`png_get_valid`): `png_get_valid(png_ptr, info_ptr, PNG_INFO_tRNS)` returns 0 whenever
`png_ptr->num_trans == 0` (`pngget.c:24-30`, `PNG_READ_tRNS_SUPPORTED`); only the **reader** sets
`png_ptr->num_trans` (`pngrutil.c:1714`, `pngrutil.c:1730`, `pngrutil.c:1755`), and `png_set_tRNS`
does not. So after an application calls `png_set_tRNS`, `png_get_valid(..., PNG_INFO_tRNS)` is 0 until
(never, on a write struct) `png_ptr->num_trans` is set, whereas `png_get_tRNS` reads
`info_ptr->valid` and does return the chunk. The comment at `pngget.c:25-28` gives the reason: the reader's PLTE handler may cancel a tRNS chunk by zeroing `num_trans` while leaving the `valid` bit set to detect duplicates. Use `png_get_tRNS` to see what an application stored.

## 5. CRC

The running CRC lives in `png_ptr->crc`. `png_reset_crc` (`png.c:139-144`) seeds it, the reader's
`png_read_chunk_header` (`pngrutil.c:183-222`) resets it and feeds the four chunk-type bytes
(`pngrutil.c:201-202`), `png_crc_read` (`pngrutil.c:226-233`) reads data **and** feeds it to
`png_calculate_crc` (`png.c:151-200`), and `png_crc_finish` (`pngrutil.c:360-363`) skips unread data,
reads the stored CRC and compares. The writer resets and feeds the same way
(`pngwutil.c:119-121`, `pngwutil.c:157`); it has no actions, and its `flags` never carry CRC bits, so it
always computes. All four are exported internals of `png.c`/`pngrutil.c`, not API; the only API is
`png_set_crc_action` (`pngrtran.c:40-106`, `PNG_READ_SUPPORTED`).

`png_set_crc_action(png_ptr, crit_action, ancil_action)` writes four flags of `png_ptr->flags`
(`pngpriv.h:703-706`): `PNG_FLAG_CRC_CRITICAL_USE` 0x400, `PNG_FLAG_CRC_CRITICAL_IGNORE` 0x800,
`PNG_FLAG_CRC_ANCILLARY_USE` 0x100, `PNG_FLAG_CRC_ANCILLARY_NOWARN` 0x200. The values of the actions
are `png.h:1501-1506`: `PNG_CRC_DEFAULT` 0, `PNG_CRC_ERROR_QUIT` 1, `PNG_CRC_WARN_DISCARD` 2,
`PNG_CRC_WARN_USE` 3, `PNG_CRC_QUIET_USE` 4, `PNG_CRC_NO_CHANGE` 5. Any other value behaves as
`PNG_CRC_DEFAULT` (the `default:` labels, `pngrtran.c:72`, `pngrtran.c:102`). What each setting does to
a chunk with a **bad CRC**, from `png_crc_error` (`pngrutil.c:239-299`, decides whether the CRC is
checked) and `png_crc_finish_critical` (`pngrutil.c:312-357`, decides what to do):

| action | critical chunk (IHDR, PLTE, IDAT, IEND) | ancillary chunk |
|---|---|---|
| `PNG_CRC_DEFAULT` (the state after creation: all four flags 0) | `png_chunk_error("CRC error")` | `png_chunk_warning("CRC error")`, `png_crc_finish` returns 1, and the handler normally **discards** the chunk |
| `PNG_CRC_ERROR_QUIT` | `png_chunk_error("CRC error")` | `png_chunk_error("CRC error")` (flag NOWARN alone) |
| `PNG_CRC_WARN_DISCARD` | `png_warning("Can't discard critical data on CRC error")` (`pngrtran.c:65-67`), then as `ERROR_QUIT` | as `DEFAULT` |
| `PNG_CRC_WARN_USE` | `png_chunk_warning("CRC error")`, decoding goes on | `png_chunk_warning("CRC error")`, returns 1: see the discrepancy below |
| `PNG_CRC_QUIET_USE` | the CRC is neither accumulated nor compared (`png_calculate_crc` `png.c:165-166`, `png_crc_error` `pngrutil.c:280-281`): no message, data used | likewise (`png.c:158-160`, `pngrutil.c:273-275`): no message, data used |
| `PNG_CRC_NO_CHANGE` | keep the current setting | keep the current setting |

The ancillary condition is `png_crc_finish_critical`'s test (`pngrutil.c:345-351`): it warns when
`PNG_FLAG_CRC_ANCILLARY_NOWARN` is clear and errors when it is set; the critical one warns when
`PNG_FLAG_CRC_CRITICAL_USE` is set and errors otherwise. "Critical" means the chunk-type's
ancillary bit (`PNG_CHUNK_ANCILLARY`) is clear, *except* that the PLTE handler asks for ancillary
treatment (`handle_as_ancillary`) when the image is not palette-coloured (`pngrutil.c:1049-1051`), and
that `PNG_FLAG_CRC_CRITICAL_IGNORE` cancels that request (`pngrutil.c:336-338`). The file's own table of
the flags is `pngrutil.c:244-268`. The progressive reader reaches the same functions
(`png_crc_finish` at `pngpread.c:489` for IDAT; the other chunks through their handlers).

**Discrepancy (code wins).** `png.h:1501-1506` says `PNG_CRC_WARN_USE` means "warn/use data" for
ancillary chunks. The code does warn, but `png_crc_finish` then returns 1 and the ancillary handlers
that test the result (for example `png_handle_gAMA`, `pngrutil.c:1118-1119`) return without storing
the chunk. Only `PNG_CRC_QUIET_USE` actually uses an ancillary chunk with a bad CRC. I checked the
handlers at `pngrutil.c:1118`, `1178`, `1244`, `1297`; I did not check every one (uncertain for the
rest). For the critical chunks IHDR and PLTE the return value is ignored (`pngrutil.c:922`,
`pngrutil.c:1049`), so `PNG_CRC_WARN_USE` there does use the data.

`png_calculate_crc` computes in `uInt`-sized pieces (`png.c:178-195`), updating `png_ptr->crc`.
`png_calculate_crc` decides by the chunk name alone (`PNG_CHUNK_ANCILLARY(png_ptr->chunk_name)`,
`png.c:156`) and knows nothing of `handle_as_ancillary`, whereas `png_crc_error` also honours it
(`pngrutil.c:271`). So with `PNG_CRC_QUIET_USE` set for ancillary chunks but not for critical ones, a
PLTE chunk in a non-palette image has its CRC accumulated (the critical branch, `png.c:163-167`, skips
it only under `PNG_FLAG_CRC_CRITICAL_IGNORE`) but not compared (`pngrutil.c:271-275`).
No function here changes the checks for IDAT beyond the above.


## 6. Function reference

One entry per function, in the order of definition in each file. `Declared` is the place in `png.h` (public) or `pngpriv.h` (exported internal) that declares it. "Not part of the public API" marks the exported internals.


### 6.1 png.c: versions, CRC, `png_info` lifetime, colour-space and gamma helpers


#### `png_set_sig_bytes` (`png.c:52-69`)

```c
void png_set_sig_bytes(png_structrp png_ptr, int num_bytes);
```

public API; declared `png.h:926`. Guard: `PNG_READ_SUPPORTED`.

- Tells the reader how many of the 8 signature bytes the application has already consumed (`png_ptr->sig_bytes`). `num_bytes` is clamped below at 0; above 8 raises `png_error` "Too many bytes for PNG signature" (`png.c:52-69`). Call before `png_read_info`.
- NULL rule. Writes `png_ptr->sig_bytes` (a `png_byte`).


#### `png_sig_cmp` (`png.c:79-97`)

```c
int png_sig_cmp(png_const_bytep sig, size_t start, size_t num_to_check);
```

public API; declared `png.h:934`. Guard: `PNG_READ_SUPPORTED`.

- Compares `sig[start .. start+n)` with PNG signature bytes `start .. start+n)` (`137 80 78 71 13 10 26 10`), where n = min(`num_to_check`, 8, 8 - `start`): `num_to_check` is first clamped to 8, then the count is cut to `8 - start` when `start + num_to_check > 8` (`png.c:83-94`). The call is `memcmp(&sig[start], &png_signature[start], n)` (`png.c:96`), so `sig` is indexed from the *start of the signature* and must hold at least `start + n` bytes; `sig[0 .. start)` is never read.
- Returns `memcmp` of the compared range: 0 = match, any other value = mismatch (sign unnormalised); returns -1, without reading `sig`, if `num_to_check == 0` or `start > 7` (`png.c:86-91`). No state, no errors, `png_ptr`-free (`png.c:79-97`).


#### `png_zalloc` (`png.c:103-127`)

```c
voidpf png_zalloc(voidpf png_ptr, uInt items, uInt size);
```

exported internal (not part of the public API); declared `pngpriv.h:1190`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- zlib's `zalloc` callback (`zstream.zalloc`, set at `png.c:339`); `png_ptr` is zlib's `opaque`, i.e. the `png_struct`. Not part of the public API. Returns `NULL` if `png_ptr` is `NULL`, or if `items * size` would overflow `png_alloc_size_t` (`png_warning` "Potential overflow in png_zalloc()", `png.c:112-123`), else `png_malloc_warn(items * size)`: the user's `malloc_fn`; on failure a warning "Out of memory" and `NULL`.


#### `png_zfree` (`png.c:130-134`)

```c
void png_zfree(voidpf png_ptr, voidpf ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:1195`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- zlib's `zfree` callback (`zstream.zfree`): `png_free(png_ptr, ptr)`, i.e. the user's `free_fn`. Not part of the public API.


#### `png_reset_crc` (`png.c:139-144`)

```c
void png_reset_crc(png_structrp png_ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:1227`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- Sets `png_ptr->crc` to zlib's initial value `crc32(0, Z_NULL, 0)` (`png.c:139-144`); per zlib that value is 0 (the comment at `png.c:136-138` says "32 bits of 1's"; the code does not write that: zlib's `crc32` does the pre- and post-conditioning). Not part of the public API; no errors.


#### `png_calculate_crc` (`png.c:151-200`)

```c
void png_calculate_crc(png_structrp png_ptr, png_const_bytep ptr, size_t length);
```

exported internal (not part of the public API); declared `pngpriv.h:1265`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- Folds `length` bytes at `ptr` into `png_ptr->crc` with zlib's `crc32`, in `uInt`-sized pieces (`png.c:178-195`), unless the current chunk's CRC is not needed: for an ancillary chunk (bit 5 of the first byte of `png_ptr->chunk_name`) when both `PNG_FLAG_CRC_ANCILLARY_USE` and `PNG_FLAG_CRC_ANCILLARY_NOWARN` are set, for a critical chunk when `PNG_FLAG_CRC_CRITICAL_IGNORE` is set (`png.c:156-167`). Those flags are only set by `png_set_crc_action`, so the writer always computes. Not part of the public API; no errors; section 5.


#### `png_user_version_check` (`png.c:205-253`)

```c
int png_user_version_check(png_structrp png_ptr, png_const_charp user_png_ver);
```

exported internal (not part of the public API); declared `pngpriv.h:1116`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- Compares the application's `user_png_ver` with `PNG_LIBPNG_VER_STRING` ("1.6.59") **up to and including the second '.'**, so "1.6.x" matches for any x (`png.c:213-227`). A mismatch, or `user_png_ver == NULL`, sets `PNG_FLAG_LIBRARY_MISMATCH` (`png.c:222`, `png.c:230`) and issues `png_warning` "Application built with libpng-<user> but running with 1.6.59" (`png.c:234-246`, `PNG_WARNINGS_SUPPORTED`), and returns 0; success returns 1 (`png.c:205-253`). Called by `png_create_png_struct` with its temporary struct. Not part of the public API.


#### `png_create_png_struct` (`png.c:258-362`)

```c
png_structp png_create_png_struct(png_const_charp user_png_ver, png_voidp error_ptr, png_error_ptr error_fn, png_error_ptr warn_fn, png_voidp mem_ptr, png_malloc_ptr malloc_fn, png_free_ptr free_fn);
```

exported internal (not part of the public API); declared `pngpriv.h:1173`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- The common part of `png_create_read_struct_2` and `png_create_write_struct_2`; not part of the public API. Parameters: `user_png_ver` (checked, section 1.1), `error_ptr`/`error_fn`/`warn_fn` (stored as in `png_set_error_fn`), `mem_ptr`/`malloc_fn`/`free_fn` (stored as in `png_set_mem_fn` with `PNG_USER_MEM_SUPPORTED`, ignored otherwise). Returns the new `png_struct`, or `NULL` on version mismatch, out of memory, or an error raised during creation (those `longjmp` to a local `jmp_buf`, `png.c:314`, `png.c:358-361`). The returned struct is zeroed except for the user limits (`png.c:275-292`), the memory and error functions, and the zlib hooks.
- Side effects: one allocation through the user's `malloc_fn` (`png_malloc_warn`, `png.c:331-332`); a warning on version mismatch or out of memory. The struct is not yet a read or a write struct (`mode == 0`): the callers set that.


#### `png_create_info_struct` (`png.c:365-388`)

```c
png_infop png_create_info_struct(png_const_structrp png_ptr);
```

public API; declared `png.h:1033`. Guard: none (always built with `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`).

- Allocates a zeroed `png_info` with the user's `malloc_fn`. Returns `NULL` if `png_ptr` is `NULL` or the allocation fails; never raises an error or warning (`png.c:365-388`); section 1.2. The application owns the result until it passes it to `png_destroy_info_struct` or a `png_destroy_*_struct`.


#### `png_destroy_info_struct` (`png.c:398-425`)

```c
void png_destroy_info_struct(png_const_structrp png_ptr, png_infopp info_ptr_ptr);
```

public API; declared `png.h:1476`. Guard: same.

- `png_ptr` is a `png_const_structrp` (the struct is only used for its `free_fn`); `info_ptr_ptr` may be `NULL` or point to `NULL`: nothing happens. Otherwise: `*info_ptr_ptr = NULL`, `png_free_data(png_ptr, info_ptr, PNG_FREE_ALL, -1)` (frees everything the `free_me` mask says libpng owns), zero the block, `png_free` it (`png.c:398-425`). A `png_ptr == NULL` is a silent no-op that leaks the info.
- Errors: only what the user's `free_fn` raises.


#### `png_info_init_3` (`png.c:436-461`)

```c
void png_info_init_3(png_infopp info_ptr, size_t png_info_struct_size);
```

public API; declared `png.h:1041`. Guard: none; `PNG_DEPRECATED` (declared in `png.h`).

- **Deprecated**; since 1.6.0 normally just `memset(*ptr_ptr, 0, sizeof(png_info))` (`png.c:436-461`). If the caller's `png_info_struct_size` is smaller than `sizeof(png_info)`, it frees `*ptr_ptr` with the C library `free` (bypassing the user's `free_fn`), sets it to a new block from `png_malloc_base(NULL, ...)` (the C library, no user allocator), and zeroes that. Returns nothing; a `NULL` `*ptr_ptr` is a no-op; `ptr_ptr` itself is dereferenced without a check. It does **not** free the data the old block owned (a leak if the info was in use).


#### `png_data_freer` (`png.c:463-480`)

```c
void png_data_freer(png_const_structrp png_ptr, png_inforp info_ptr, int freer, png_uint_32 mask);
```

public API; declared `png.h:1829`. Guard: same.

- Sets (`freer == PNG_DESTROY_WILL_FREE_DATA`) or clears (`PNG_USER_WILL_FREE_DATA`) the bits of `mask` in `info_ptr->free_me`; any other `freer`: `png_error` "Unknown freer parameter in png_data_freer" (`png.c:463-480`). NULL rule on both pointers. Section 1.3.


#### `png_free_data` (`png.c:482-683`)

```c
void png_free_data(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_32 free_me, int num);
```

public API; declared `png.h:1821`. Guard: same (items behind their own macro: `PNG_TEXT_SUPPORTED`, `PNG_tRNS_SUPPORTED`, `PNG_sCAL_SUPPORTED`, `PNG_pCAL_SUPPORTED`, `PNG_iCCP_SUPPORTED`, `PNG_sPLT_SUPPORTED`, `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`, `PNG_eXIf_SUPPORTED`, `PNG_hIST_SUPPORTED`, `PNG_INFO_IMAGE_SUPPORTED`).

- Frees the items named by `mask` **and** present in `info_ptr->free_me`, via `png_free`, then clears them (section 1.3). `num`: -1 = all entries of text, sPLT, unknown chunks; otherwise only entry `num` (no bounds check): its `key` / name+entries / `data` is freed and set `NULL`, the array stays. Per item (`png.c:491-676`): text (array and every key block; `num_text` and `max_text` to 0), tRNS (`trans_alpha`, `num_trans`, clears `PNG_INFO_tRNS`), sCAL (both strings), pCAL (purpose, units, each parameter, the array), iCCP (name, profile), sPLT (clears `PNG_INFO_sPLT` only on the all-entries form), unknown chunks, eXIf, hIST, PLTE (`palette`, `num_palette` to 0), rows (each of `height` row pointers, then the array; clears `PNG_INFO_IDAT`). At the end `free_me &= ~mask` (minus `PNG_FREE_MUL` if `num != -1`, `png.c:679-682`).
- NULL rule on both pointers. Does **not** touch `png_ptr->palette` or `png_ptr->trans_alpha`. Errors: only the user's `free_fn`.


#### `png_get_io_ptr` (`png.c:690-697`)

```c
png_voidp png_get_io_ptr(png_const_structrp png_ptr);
```

public API; declared `png.h:1669`. Guard: none.

- Returns `png_ptr->io_ptr`, the pointer given to `png_set_read_fn`/`png_set_write_fn`, or the `FILE *` given to `png_init_io`; `NULL` for a `NULL` `png_ptr` (`png.c:690-697`). The application owns what it points to.


#### `png_init_io` (`png.c:707-716`)

```c
void png_init_io(png_structrp png_ptr, FILE * fp);
```

public API; declared `png.h:1628`. Guard: `PNG_STDIO_SUPPORTED`.

- Stores `fp` in `png_ptr->io_ptr` (`png.c:707-716`) for the default stdio read/write function; `fp` must stay open until the read or write finishes; libpng never closes it and never checks it (`NULL` is stored). NULL rule on `png_ptr`.


#### `png_save_int_32` (`png.c:730-734`)

```c
void png_save_int_32(png_bytep buf, png_int_32 i);
```

public API; declared `png.h:2803`. Guard: `PNG_SAVE_INT_32_SUPPORTED`.

- Writes `i` as a big-endian two's-complement 32-bit value into `buf[0..3]` (via `png_save_uint_32` with `(png_uint_32)i`, `png.c:730-734`). `buf` must have 4 writable bytes; no checks.


#### `png_convert_to_rfc1123_buffer` (`png.c:741-787`)

```c
int png_convert_to_rfc1123_buffer(char * out, png_const_timep ptime);
```

public API; declared `png.h:1068`. Guard: `PNG_TIME_RFC1123_SUPPORTED`.

- Formats `*ptime` into `out[29]` as `D Mon YYYY HH:MM:SS +0000` (day not zero-padded, hour/minute/second two digits; always ends `+0000`). Returns 1 on success; returns 0 (and writes nothing) if `out == NULL` or the time is invalid: `year > 9999`, `month` not 1..12, `day` not 1..31, `hour > 23`, `minute > 59`, `second > 60` (`png.c:741-787`). `ptime` is dereferenced without a NULL check. `out` must have 29 bytes; no `png_ptr`, no errors.


#### `png_convert_to_rfc1123` (`png.c:795-809`)

```c
png_const_charp png_convert_to_rfc1123(png_structrp png_ptr, png_const_timep ptime);
```

public API; declared `png.h:1064`. Guard: `PNG_TIME_RFC1123_SUPPORTED` and `PNG_LIBPNG_VER < 10700` (true in 1.6).

- Old API: formats into `png_ptr->time_buffer` and returns it; on an invalid time it issues `png_warning` "Ignoring invalid time value" and returns `NULL`; `NULL` for a `NULL` `png_ptr` (`png.c:795-809`). The returned pointer lives in the `png_struct`.


#### `png_get_copyright` (`png.c:815-831`)

```c
png_const_charp png_get_copyright(png_const_structrp png_ptr);
```

public API; declared `png.h:2568`. Guard: none.

- Returns the static copyright string (`\nlibpng version 1.6.59\nCopyright (c) 2018-2026 Cosmin Truta\n...`; `png.c:815-831`); `png_ptr` is unused and may be `NULL`.


#### `png_get_libpng_ver` (`png.c:841-846`)

```c
png_const_charp png_get_libpng_ver(png_const_structrp png_ptr);
```

public API; declared `png.h:2574`. Guard: none.

- Returns `png_get_header_ver(png_ptr)`: the string "1.6.59" (`png.c:841-846`). `png_ptr` unused.


#### `png_get_header_ver` (`png.c:848-854`)

```c
png_const_charp png_get_header_ver(png_const_structrp png_ptr);
```

public API; declared `png.h:2570`. Guard: none.

- Returns `PNG_LIBPNG_VER_STRING`, "1.6.59" (`png.c:848-854`). `png_ptr` unused.


#### `png_get_header_version` (`png.c:856-870`)

```c
png_const_charp png_get_header_version(png_const_structrp png_ptr);
```

public API; declared `png.h:2572`. Guard: none.

- Returns the longer string `PNG_HEADER_VERSION_STRING` (version and date) followed by a newline, plus " (NO READ SUPPORT)" if built without `PNG_READ_SUPPORTED` (`png.c:856-870`). `png_ptr` unused.


#### `png_build_grayscale_palette` (`png.c:879-926`)

```c
void png_build_grayscale_palette(int bit_depth, png_colorp palette);
```

public API; declared `png.h:1133`. Guard: `PNG_BUILD_GRAYSCALE_PALETTE_SUPPORTED`.

- Fills `palette[0 .. 2^bit_depth)` with the grey ramp `v = i * inc` (`inc` 255, 85, 17, 1 for depth 1, 2, 4, 8): `red = green = blue = v` (`png.c:879-926`). For any other `bit_depth` it writes nothing. `palette` (a `png_colorp`) must hold `1 << bit_depth` entries (caller's memory); `NULL` is ignored. Not used inside libpng.


#### `png_handle_as_unknown` (`png.c:930-961`)

```c
int png_handle_as_unknown(png_const_structrp png_ptr, png_const_bytep chunk_name);
```

public API; declared `png.h:2521`. Guard: `PNG_SET_UNKNOWN_CHUNKS_SUPPORTED`.

- Looks `chunk_name` (4 bytes) up in `png_ptr->chunk_list` (5-byte records, 4 name bytes + the keep value) and returns its keep value (`PNG_HANDLE_CHUNK_NEVER` 1, `PNG_HANDLE_CHUNK_IF_SAFE` 2, `PNG_HANDLE_CHUNK_ALWAYS` 3), else `PNG_HANDLE_CHUNK_AS_DEFAULT` 0; also 0 for a `NULL` `png_ptr`/`chunk_name` or an empty list (`png.c:930-961`). Searches from the end; the setter keeps one record per name, so order is immaterial. The 0 result means "known chunks as libpng handles them, unknown ones as `png_ptr->unknown_default`".


#### `png_chunk_unknown_handling` (`png.c:965-972`)

```c
int png_chunk_unknown_handling(png_const_structrp png_ptr, png_uint_32 chunk_name);
```

exported internal (not part of the public API); declared `pngpriv.h:1812`. Guard: `PNG_SET_UNKNOWN_CHUNKS_SUPPORTED` and (`PNG_READ_UNKNOWN_CHUNKS_SUPPORTED` or `PNG_HANDLE_AS_UNKNOWN_SUPPORTED`).

- Same as `png_handle_as_unknown` but takes the chunk name as a `png_uint_32` (`png_IHDR`-style constant), converting it to a 4-character string (`png.c:965-972`). Not part of the public API; used by the readers.


#### `png_reset_zstream` (`png.c:978-986`)

```c
int png_reset_zstream(png_structrp png_ptr);
```

public API; declared `png.h:990`. Guard: `PNG_READ_SUPPORTED`.

- `inflateReset(&png_ptr->zstream)`: returns zlib's result (`Z_OK` 0, or `Z_STREAM_ERROR` -2); `Z_STREAM_ERROR` for a `NULL` `png_ptr` (`png.c:978-986`). The comment on the line above the call ("this resets the window bits to the maximum") is the only documentation; the function is documented as untested. Not used inside libpng.


#### `png_access_version_number` (`png.c:990-995`)

```c
png_uint_32 png_access_version_number(void);
```

public API; declared `png.h:920`. Guard: none.

- Returns `PNG_LIBPNG_VER`, 10659 (`png.c:990-995`).


#### `png_zstream_error` (`png.c:1002-1066`)

```c
void png_zstream_error(png_structrp png_ptr, int ret);
```

exported internal (not part of the public API); declared `pngpriv.h:1078`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- If `png_ptr->zstream.msg` is `NULL`, sets it from the zlib return code `ret` (`png.c:1002-1066`): `Z_OK` and unknown codes "unexpected zlib return code"; `Z_STREAM_END` "unexpected end of LZ stream"; `Z_NEED_DICT` "missing LZ dictionary"; `Z_ERRNO` "zlib IO error"; `Z_STREAM_ERROR` "bad parameters to zlib"; `Z_DATA_ERROR` "damaged LZ stream"; `Z_MEM_ERROR` "insufficient memory"; `Z_BUF_ERROR` "truncated"; `Z_VERSION_ERROR` "unsupported zlib version"; `PNG_UNEXPECTED_ZLIB_RETURN` "unexpected zlib return". A message zlib already set is kept. No error raised. Not part of the public API.


#### `png_xy_from_XYZ` (`png.c:1136-1200`)

```c
int png_xy_from_XYZ(png_xy * xy, const png_XYZ * XYZ);
```

exported internal (not part of the public API); declared `pngpriv.h:2274`. Guard: `PNG_COLORSPACE_SUPPORTED`.

- Converts the CIE XYZ of the three primaries (`png_XYZ`, fixed point) to the chromaticities x, y of red, green, blue and white (`png_xy`): `x = X/(X+Y+Z)` of each (as `png_muldiv(X, PNG_FP_1, X+Y+Z)`), and the white point from the sums. Returns **0 on success, 1 on error** (a sum overflows `png_int_32` via `png_safe_add`, or `png_muldiv` fails, e.g. a zero denominator): `*xy` is then partly written (`png.c:1136-1200`). Not part of the public API; used by `png_set_cHRM_XYZ_fixed`, `png_get_cHRM_XYZ`.


#### `png_XYZ_from_xy` (`png.c:1202-1496`)

```c
int png_XYZ_from_xy(png_XYZ * XYZ, const png_xy * xy);
```

exported internal (not part of the public API); declared `pngpriv.h:2268`. Guard: `PNG_COLORSPACE_SUPPORTED`.

- Inverse of the above: from the chromaticities `xy` (fixed point, x 100000) compute the XYZ of the primaries such that white has Y = 1. Returns **0 on success, 1 on error** (`png.c:1202-1496`). Rejects: any x or y negative, any x above 1.1 (110000), `y > 1.1 - x` for each of red, green, blue, white, and `whitey < 5` (`png.c:1222-1230`); then solves the linear system with `png_muldiv`/`png_fp_sub`/`png_reciprocal`: errors on overflow, on a zero or negative determinant, `red_inverse <= whitey`, `green_inverse <= whitey`, or `blue_scale <= 0` (`png.c:1413-1465`). `*XYZ` is partly written on error. Not part of the public API.


#### `png_icc_check_length` (`png.c:1593-1611`)

```c
int png_icc_check_length(png_const_structrp png_ptr, png_const_charp name, png_uint_32 profile_length);
```

exported internal (not part of the public API); declared `pngpriv.h:1886`. Guard: `PNG_READ_iCCP_SUPPORTED`.

- Checks the declared profile length: below 132 bytes reports "too short" (`png.c:1584-1591`), above `png_chunk_max(png_ptr)` (default 8000000) reports "profile too long" (`png.c:1606-1608`). Returns 1 if acceptable, 0 after reporting; the report is `png_icc_profile_error` = `png_chunk_benign_error` (warning on a read struct by default, error with `png_set_benign_errors(png_ptr, 0)`; message `profile '<name>': <value>: <reason>`, name cut to 79 bytes, value shown as `'XXXX'` if it is four ICC-signature characters else as hex plus `h`, `png.c:1538-1574`). Not part of the public API; `name` is the keyword for messages only.


#### `png_icc_check_header` (`png.c:1613-1794`)

```c
int png_icc_check_header(png_const_structrp png_ptr, png_const_charp name, png_uint_32 profile_length, png_const_bytep profile, int color_type);
```

exported internal (not part of the public API); declared `pngpriv.h:1891`. Guard: `PNG_READ_iCCP_SUPPORTED`.

- Validates the first 132 bytes of an ICC profile (`profile`), `profile_length` being the chunk's inflated length, `color_type` the image's. Each failure is a `png_icc_profile_error` benign error (as above) with the reason in the message; the function returns 0 after those marked *reject* and 1 otherwise (`png.c:1613-1794`). *Reject*: stored length (bytes 0-3) not equal to `profile_length` "length does not match profile"; major version byte (byte 8) above 3 with `profile_length` not a multiple of 4 "invalid length"; tag count (bytes 128-131) above 357913930 or the table not fitting "tag count too large"; rendering intent (bytes 64-67) >= 0xffff "invalid rendering intent"; signature (bytes 36-39) not `acsp` "invalid signature"; colour space (bytes 16-19) other than `RGB ` / `GRAY` "invalid ICC profile color space", `RGB ` on a greyscale PNG "RGB color space not permitted on grayscale PNG", `GRAY` on a colour PNG "Gray color space not permitted on RGB PNG"; class (bytes 12-15) `abst` "invalid embedded Abstract ICC profile", `link` "unexpected DeviceLink ICC profile class"; PCS (bytes 20-23) not `XYZ ` or `Lab ` "unexpected ICC PCS encoding". *Warn and accept*: intent >= `PNG_sRGB_INTENT_LAST` (4) "intent outside defined range"; PCS illuminant (bytes 68-79) not D50 "PCS illuminant is not D50"; class `nmcl` "unexpected NamedColor ICC profile class"; any other unlisted class "unrecognized ICC profile class". With benign errors made errors (`png_set_benign_errors(png_ptr, 0)`), every one of these is an error. Not part of the public API.


#### `png_icc_check_tag_table` (`png.c:1796-1840`)

```c
int png_icc_check_tag_table(png_const_structrp png_ptr, png_const_charp name, png_uint_32 profile_length, png_const_bytep profile);
```

exported internal (not part of the public API); declared `pngpriv.h:1896`. Guard: `PNG_READ_iCCP_SUPPORTED`.

- Walks the tag table of a profile (`profile` = header plus whole table): a tag whose start exceeds `profile_length` or whose length overruns it "ICC profile tag outside profile" (returns 0); a start that is not a multiple of 4 "ICC profile tag start not a multiple of 4" (accepted); returns 1 otherwise (`png.c:1796-1840`). Not part of the public API.


#### `png_set_rgb_coefficients` (`png.c:1885-1957`)

```c
void png_set_rgb_coefficients(png_structrp png_ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:1904`, `pngpriv.h:2262`. Guard: `PNG_READ_RGB_TO_GRAY_SUPPORTED`.

- Fixes the red and green coefficients for `png_set_rgb_to_gray` (the blue one is 32768 minus the two, 15-bit scale) if the application has not (`png_ptr->rgb_to_gray_coefficients_set == 0`, `png.c:1892`). When the file has an `mDCV`, or a `cHRM` and no `sRGB` (`have_chromaticities`, `png.c:1864-1877`: `mDCV` wins, then `sRGB` means "use the defaults", then `cHRM`) it derives Y of the primaries from `png_ptr->chromaticities` with `png_XYZ_from_xy` and scales them to 32768, nudging the largest by +-1 so the sum is exactly 32768 (`png.c:1903-1945`); `png_error` "internal error handling cHRM coefficients" if that fails. Otherwise (sRGB or no chromaticities) uses 6968 and 23434 (`png.c:1952-1953`). Writes `rgb_to_gray_red_coeff`, `rgb_to_gray_green_coeff` (`png.c:1885-1957`). Not part of the public API.


#### `png_check_IHDR` (`png.c:1960-2122`)

```c
void png_check_IHDR(png_const_structrp png_ptr, png_uint_32 width, png_uint_32 height, int bit_depth, int color_type, int interlace_type, int compression_type, int filter_type);
```

exported internal (not part of the public API); declared `pngpriv.h:1911`. Guard: none.

- Validates the IHDR values; not part of the public API but reached from `png_set_IHDR` and `png_get_IHDR` (so the application sees it) and the reader. Every violated rule issues a `png_warning`, then, if there was any, one `png_error` "Invalid IHDR data" (`png.c:2120-2121`): the call never returns after a violation. Rules (`png.c:1960-2122`): width 0 "Image width is zero in IHDR"; width > `PNG_UINT_31_MAX` "Invalid image width in IHDR"; `((width + 7) & ~7) > ((PNG_SIZE_MAX - 48 - 1) / 8) - 1` "Image width is too large for this architecture" (`png.c:1989-2007`); width above `png_ptr->user_width_max` (or `PNG_USER_WIDTH_MAX` without `PNG_SET_USER_LIMITS_SUPPORTED`) "Image width exceeds user limit in IHDR"; the same four for height ("Image height is zero in IHDR", "Invalid image height in IHDR", "Image height exceeds user limit in IHDR"); bit depth not in {1, 2, 4, 8, 16} "Invalid bit depth in IHDR"; colour type < 0, 1, 5 or > 6 "Invalid color type in IHDR"; palette with depth > 8 or RGB/grey-alpha/RGBA with depth < 8 "Invalid color type/bit depth combination in IHDR"; `interlace_type >= PNG_INTERLACE_LAST` (2) "Unknown interlace method in IHDR"; `compression_type != 0` "Unknown compression method in IHDR"; filter method (with `PNG_MNG_FEATURES_SUPPORTED`, on): not 0 is "Unknown filter method in IHDR" unless MNG intra-pixel differencing (64) is permitted for an RGB/RGBA image and the signature has not been seen, and, if the PNG signature has been seen (`PNG_HAVE_PNG_SIGNATURE`), also "Invalid filter method in IHDR"; separately, if the signature has been seen and `png_permit_mng_features` was used, a warning "MNG features are not allowed in a PNG datastream" (not an error by itself, `png.c:2089-2091`). Standard: width and height 1..2^31-1, the bit depths and colour-type/bit-depth table of `png-3.md §11.2.1`.


#### `png_check_fp_number` (`png.c:2133-2256`)

```c
int png_check_fp_number(png_const_charp string, size_t size, int * statep, size_t * whereami);
```

exported internal (not part of the public API); declared `pngpriv.h:2171`. Guard: `PNG_sCAL_SUPPORTED` or `PNG_pCAL_SUPPORTED`.

- One step of the floating-point-string validator: scans `string[*whereami .. size)` as a number `[+-]digits[.digits][(e|E)[+-]digits]` (`png.c:2133-2256`), updating `*statep` (`PNG_FP_*` state, `pngpriv.h:2114-2126`) and `*whereami`; stops at the first character that cannot continue the number (a second sign or dot, a sign in the fraction, an `e` without a digit before it). Returns non-zero iff a digit was seen (`PNG_FP_SAW_DIGIT`). No errors, no allocation; not part of the public API.


#### `png_check_fp_string` (`png.c:2260-2271`)

```c
int png_check_fp_string(png_const_charp string, size_t size);
```

exported internal (not part of the public API); declared `pngpriv.h:2181`. Guard: same.

- Returns 0 unless the whole `string[0 .. size)` (or up to a NUL) is a valid fp number as above, else the final `PNG_FP_*` state (non-zero) (`png.c:2260-2271`). Used by `png_set_pCAL`, `png_set_sCAL_s`. Not part of the public API.


#### `png_ascii_from_fp` (`png.c:2316-2636`)

```c
void png_ascii_from_fp(png_const_structrp png_ptr, png_charp ascii, size_t size, double fp, unsigned int precision);
```

exported internal (not part of the public API); declared `pngpriv.h:2069`. Guard: `PNG_sCAL_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- Writes `fp` as an ASCII decimal into `ascii[0 .. size)` with `precision` significant digits (`png.c:2316-2636`; `precision` 0 means `DBL_DIG` = 15, above `DBL_DIG + 1` is clamped to 16). Requires `size >= precision + 5` (checked first, `png.c:2333`), else `png_error` "ASCII conversion buffer too small" (`png.c:2635`). A negative value gets a leading `-`; a value below `DBL_MIN` (including 0) is written as `0`, above `DBL_MAX` as `inf` (`png.c:2618-2631`); values with a decimal exponent from -1 to 2 are written positionally, the others as `d.ddd` followed by `E`, an optional `-` and the exponent. No locale, no `printf`. Not part of the public API; `png_set_sCAL` uses it with `PNG_sCAL_PRECISION` 5.


#### `png_ascii_from_fixed` (`png.c:2642-2714`)

```c
void png_ascii_from_fixed(png_const_structrp png_ptr, png_charp ascii, size_t size, png_fixed_point fp);
```

exported internal (not part of the public API); declared `pngpriv.h:2076`. Guard: `PNG_sCAL_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- Writes the fixed-point `fp` (x 100000) as a decimal string with trailing fraction zeros dropped (`png.c:2642-2714`); `-` for negatives; `0` for zero. Requires `size > 12` and `|fp| <= 0x80000000`, else `png_error` "ASCII conversion buffer too small" (`png.c:2649`, `png.c:2661`, `png.c:2713`). Not part of the public API.


#### `png_fixed` (`png.c:2725-2738`)

```c
png_fixed_point png_fixed(png_const_structrp png_ptr, double fp, png_const_charp text);
```

exported internal (not part of the public API); declared `pngpriv.h:1100`. Guard: `PNG_FLOATING_POINT_SUPPORTED`, not `PNG_FIXED_POINT_MACRO_SUPPORTED`, and one of `PNG_gAMA_SUPPORTED`, `PNG_cHRM_SUPPORTED`, `PNG_sCAL_SUPPORTED`, `PNG_READ_BACKGROUND_SUPPORTED`, `PNG_READ_RGB_TO_GRAY_SUPPORTED` (or sCAL with floating arithmetic).

- `floor(100000 * fp + 0.5)` as a `png_fixed_point`. If it does not fit in `int32` calls `png_fixed_error(png_ptr, text)` = `png_error` "fixed point overflow in <text>" (does not return, `png.c:2725-2738`). Not part of the public API (a macro with a narrower range, +-21474, when `PNG_FIXED_POINT_MACRO_SUPPORTED`: `pngpriv.h:816-817`).


#### `png_fixed_ITU` (`png.c:2744-2757`)

```c
png_uint_32 png_fixed_ITU(png_const_structrp png_ptr, double fp, png_const_charp text);
```

exported internal (not part of the public API); declared `pngpriv.h:1108`. Guard: `PNG_FLOATING_POINT_SUPPORTED`, not `PNG_FIXED_POINT_MACRO_SUPPORTED`, and (`PNG_cLLI_SUPPORTED` or `PNG_mDCV_SUPPORTED`).

- `floor(10000 * fp + 0.5)` as a `png_uint_32` (the ITU 0.0001 unit); `png_fixed_error` (as above) if the value is negative or above 2147483647 (`png.c:2744-2757`). Not part of the public API.


#### `png_muldiv` (`png.c:2769-2882`)

```c
int png_muldiv(png_fixed_point_p res, png_fixed_point a, png_int_32 multiplied_by, png_int_32 divided_by);
```

exported internal (not part of the public API); declared `pngpriv.h:2196`. Guard: `PNG_READ_GAMMA_SUPPORTED` or `PNG_COLORSPACE_SUPPORTED` or `PNG_INCH_CONVERSIONS_SUPPORTED` or `PNG_READ_pHYs_SUPPORTED`.

- `*res = round(a * times / divisor)` (round half up, `floor(r + .5)`, in `double` because `PNG_FLOATING_ARITHMETIC_SUPPORTED` is on, `png.c:2783-2794`). Returns **1 on success**; 0 if `divisor == 0` or the result does not fit in `[-2^31, 2^31)` (`*res` unchanged); if `a == 0` or `times == 0` returns 1 with `*res = 0` (`png.c:2776-2780`). The integer 64-bit fallback (`png.c:2795-2877`) is not compiled in the default build. Not part of the public API (note the inverted sense compared with the `png_xy_from_XYZ`/`png_XYZ_from_xy` convention, which return 0 for success).


#### `png_reciprocal` (`png.c:2885-2901`)

```c
png_fixed_point png_reciprocal(png_fixed_point a);
```

exported internal (not part of the public API); declared `pngpriv.h:2205`. Guard: same as `png_muldiv`.

- `floor(1E10 / a + .5)`, i.e. 100000 * 100000 / `a` for a fixed-point `a`; 0 on overflow or `a == 0` (`png.c:2885-2901`, floating arithmetic). Not part of the public API.


#### `png_gamma_significant` (`png.c:2908-2925`)

```c
int png_gamma_significant(png_fixed_point gamma_value);
```

exported internal (not part of the public API); declared `pngpriv.h:2220`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- True (1) when a fixed-point gamma differs from 1.0 by more than `PNG_GAMMA_THRESHOLD_FIXED` = 5000 (0.05): `gamma_val < 95000 || gamma_val > 105000` (`png.c:2908-2925`). Not part of the public API.


#### `png_reciprocal2` (`png.c:2951-2978`)

```c
png_fixed_point png_reciprocal2(png_fixed_point a, png_fixed_point b);
```

exported internal (not part of the public API); declared `pngpriv.h:2215`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- `floor(1E15 / a / b + .5)`: the reciprocal of the product of two fixed-point values; 0 if `a` or `b` is 0 or the result overflows (`png.c:2951-2978`). Not part of the public API.


#### `png_gamma_8bit_correct` (`png.c:3272-3317`)

```c
png_byte png_gamma_8bit_correct(unsigned int value, png_fixed_point gamma_value);
```

exported internal (not part of the public API); declared `pngpriv.h:2249`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- For `value` 1..254: `(png_byte) floor(255 * pow(value / 255., gamma_val * .00001) + .5)`; for 0 and values >= 255 returns `value & 0xff` (`png.c:3272-3317`). Not part of the public API.


#### `png_gamma_16bit_correct` (`png.c:3320-3347`)

```c
png_uint_16 png_gamma_16bit_correct(unsigned int value, png_fixed_point gamma_value);
```

exported internal (not part of the public API); declared `pngpriv.h:2246`. Guard: `PNG_READ_GAMMA_SUPPORTED` and `PNG_16BIT_SUPPORTED`.

- The same with 65535: for `value` 1..65534 `(png_uint_16) floor(65535 * pow(value / 65535., gamma_val * .00001) + .5)`, else `value` unchanged (`png.c:3320-3347`). Not part of the public API.


#### `png_gamma_correct` (`png.c:3355-3369`)

```c
png_uint_16 png_gamma_correct(png_structrp png_ptr, unsigned int value, png_fixed_point gamma_value);
```

exported internal (not part of the public API); declared `pngpriv.h:2243`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- Dispatches on `png_ptr->bit_depth`: 8 -> `png_gamma_8bit_correct`, otherwise `png_gamma_16bit_correct` (0 if `PNG_16BIT_SUPPORTED` is off) (`png.c:3355-3369`). Not part of the public API.


#### `png_destroy_gamma_table` (`png.c:3544-3597`)

```c
void png_destroy_gamma_table(png_structrp png_ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:2252`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- Frees `gamma_table`, the 16-bit tables (`gamma_16_table`, each of the `1 << (8 - gamma_shift)` sub-tables then the array) and, with the background/alpha-mode/rgb-to-gray transforms, `gamma_from_1`, `gamma_to_1`, `gamma_16_from_1`, `gamma_16_to_1`, setting each to `NULL` (`png.c:3544-3597`). Called by `png_build_gamma_table` and `png_read_destroy`. Not part of the public API.


#### `png_build_gamma_table` (`png.c:3615-3763`)

```c
void png_build_gamma_table(png_structrp png_ptr, int bit_depth);
```

exported internal (not part of the public API); declared `pngpriv.h:2255`. Guard: `PNG_READ_GAMMA_SUPPORTED`.

- Builds the tables the reader uses to apply gamma for `bit_depth` (8 or 16): the correction is `screen_gamma / file_gamma` (via `png_reciprocal2`; 1.0 if `screen_gamma` is not positive), applied by `png_build_8bit_table` (256 bytes) or the 16-bit two-level tables (`1 << (8 - shift)` arrays of 256 `png_uint_16`, `shift` from `sig_bit`, at least `16 - PNG_MAX_GAMMA_8` = 5 when the image is reduced to 8 bits, at most 8, `png.c:3677-3745`). With `PNG_COMPOSE` or `PNG_RGB_TO_GRAY` it also builds the to-linear and from-linear tables. If tables already exist: `png_warning` "gamma table being rebuilt" and `png_destroy_gamma_table` (`png.c:3632-3636`). All allocations are `png_malloc` / `png_calloc` ("Out of memory" error). Reads `file_gamma`, `screen_gamma`, `transformations`, `color_type`, `sig_bit`; writes the table pointers and `gamma_shift` (`png.c:3615-3763`). Not part of the public API.


#### `png_set_option` (`png.c:3768-3784`)

```c
int png_set_option(png_structrp png_ptr, int option, int onoff);
```

public API; declared `png.h:3501`. Guard: `PNG_SET_OPTION_SUPPORTED`.

- Sets option number `option` (even, 0..14; `PNG_MAXIMUM_INFLATE_WINDOW` 2, `PNG_SKIP_sRGB_CHECK_PROFILE` 4 are the ones defined in the default build, `png.h:3462`, `png.h:3465`; the SIMD ones and `PNG_IGNORE_ADLER32` need other macros) to `onoff` (2 bits per option in `png_ptr->options`, `png.c:3774-3778`). Returns the previous setting: `PNG_OPTION_UNSET` 0, `PNG_OPTION_OFF` 2, `PNG_OPTION_ON` 3, or `PNG_OPTION_INVALID` 1 if `png_ptr` is `NULL`, `option` is negative, odd or >= `PNG_OPTION_NEXT` (16) (`png.c:3768-3784`). Takes effect at the next operation that reads the option (reader: `read.md`).


#### `png_image_free` (`png.c:4018-4031`)

```c
void png_image_free(png_imagep image);
```

public API; declared `png.h:3278`. Guard: `PNG_SIMPLIFIED_READ_SUPPORTED` or `PNG_SIMPLIFIED_WRITE_SUPPORTED`.

- Simplified API: frees what `png_image_begin_read_*`/`png_image_write_*` allocated in `image->opaque` (the `png_control` block, the `png_struct`/`png_info` through `png_destroy_read_struct`/`png_destroy_write_struct`, and a `FILE *` it opened: `png_image_free_function`, `png.c:3958-4016`) and sets `image->opaque = NULL`. Does nothing for `NULL` or an already freed `image`, **and nothing when called from inside an error handler** (`image->opaque->error_buf != NULL`: the active `png_safe_execute` frees it afterwards) (`png.c:4018-4031`). No error is raised to the caller.


#### `png_image_error` (`png.c:4033-4041`)

```c
int png_image_error(png_imagep image, png_const_charp error_message);
```

exported internal (not part of the public API); declared `pngpriv.h:2328`. Guard: same.

- Simplified API: copies `error_message` into `image->message` (truncated to its size), sets `PNG_IMAGE_ERROR` in `image->warning_or_error`, calls `png_image_free`, and returns 0 (`png.c:4033-4041`). Not part of the public API; `image` is dereferenced unchecked.


### 6.2 pngmem.c: allocation


#### `png_destroy_png_struct` (`pngmem.c:23-40`)

```c
void png_destroy_png_struct(png_structrp png_ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:1180`. Guard: `PNG_READ_SUPPORTED` or `PNG_WRITE_SUPPORTED`.

- Frees a `png_struct` through a stack copy so `free_fn` and `mem_ptr` remain usable while the struct is being freed, then frees the `jmp_buf` (`png_free_jmpbuf`); zeroes the original first (`pngmem.c:23-40`). Not part of the public API; `NULL` is a no-op.


#### `png_calloc` (`pngmem.c:48-60`)

```c
png_voidp png_calloc(png_const_structrp png_ptr, png_alloc_size_t size);
```

public API; declared `png.h:1807`. Guard: none.

- `png_malloc` then `memset(ret, 0, size)`; raises `png_error` "Out of memory" when the allocation fails (never returns `NULL` except for a `NULL` `png_ptr`) (`pngmem.c:48-60`). The result is owned by the caller and freed with `png_free`.


#### `png_malloc_base` (`pngmem.c:67-99`)

```c
png_voidp png_malloc_base(png_const_structrp png_ptr, png_alloc_size_t size);
```

exported internal (not part of the public API); declared `pngpriv.h:1143`. Guard: none.

- The one place memory is requested (`pngmem.c:67-99`): returns `NULL` if `size > PNG_SIZE_MAX` (and, if `PNG_MAX_MALLOC_64K`, above 65536); else `png_ptr->malloc_fn(png_ptr, size)` if a user allocator is set (`PNG_USER_MEM_SUPPORTED`), else `malloc`. No error, no warning. Not part of the public API; `png_ptr` may be `NULL` (C library). A zero `size` is passed on to `malloc_fn`/`malloc` unchanged.


#### `png_malloc_array` (`pngmem.c:120-129`)

```c
png_voidp png_malloc_array(png_const_structrp png_ptr, int nelements, size_t element_size);
```

exported internal (not part of the public API); declared `pngpriv.h:1152`. Guard: `PNG_TEXT_SUPPORTED`, `PNG_sPLT_SUPPORTED` or `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`.

- Allocates `nelements * element_size` bytes (not zeroed): `png_error` "internal error: array alloc" if `nelements <= 0` or `element_size == 0`; `NULL` if the product would overflow `PNG_SIZE_MAX` or the allocation fails (no warning) (`pngmem.c:107-129`). Not part of the public API.


#### `png_realloc_array` (`pngmem.c:131-165`)

```c
png_voidp png_realloc_array(png_const_structrp png_ptr, png_const_voidp array, int old_elements, int add_elements, size_t element_size);
```

exported internal (not part of the public API); declared `pngpriv.h:1160`. Guard: same.

- Returns a new array of `old_elements + add_elements` elements: the old ones copied, the added ones zeroed; the old array is **not** freed (the caller frees it after use). `png_error` "internal error: array realloc" if `add_elements <= 0`, `element_size == 0`, `old_elements < 0`, or `old_array == NULL` with `old_elements > 0`; `NULL` on `INT_MAX` overflow, size overflow or allocation failure (`pngmem.c:131-165`). Not part of the public API.


#### `png_malloc` (`pngmem.c:172-187`)

```c
png_voidp png_malloc(png_const_structrp png_ptr, png_alloc_size_t size);
```

public API; declared `png.h:1803`. Guard: none.

- `png_malloc_base`, but `png_error` "Out of memory" on failure; returns `NULL` only for a `NULL` `png_ptr` (`pngmem.c:172-187`). Public: the application may use it to allocate memory that libpng will free (for `png_data_freer`, `png_set_rows`).


#### `png_malloc_default` (`pngmem.c:190-206`)

```c
png_voidp png_malloc_default(png_const_structrp png_ptr, png_alloc_size_t size);
```

public API; declared `png.h:1856`. Guard: `PNG_USER_MEM_SUPPORTED`; deprecated.

- Like `png_malloc` but always uses the C library's `malloc` (no `malloc_fn`); error text "Out of Memory" (capital M) (`pngmem.c:190-206`).


#### `png_malloc_warn` (`pngmem.c:213-228`)

```c
png_voidp png_malloc_warn(png_const_structrp png_ptr, png_alloc_size_t size);
```

public API; declared `png.h:1812`. Guard: none.

- `png_malloc_base` with a `png_warning` "Out of memory" on failure instead of an error; `NULL` for a `NULL` `png_ptr` or on failure (`pngmem.c:213-228`).


#### `png_free` (`pngmem.c:233-245`)

```c
void png_free(png_const_structrp png_ptr, png_voidp ptr);
```

public API; declared `png.h:1817`. Guard: none.

- Frees `ptr` with `png_ptr->free_fn` if set (with `PNG_USER_MEM_SUPPORTED`), else `png_free_default`; does nothing if `png_ptr` or `ptr` is `NULL` (`pngmem.c:233-245`). Does not zero the pointer.


#### `png_free_default` (`pngmem.c:247-256`)

```c
void png_free_default(png_const_structrp png_ptr, png_voidp ptr);
```

public API; declared `png.h:1859`. Guard: `PNG_USER_MEM_SUPPORTED`; deprecated.

- C-library `free(ptr)` (`pngmem.c:247-256`); no-op for `NULL`.


#### `png_set_mem_fn` (`pngmem.c:262-272`)

```c
void png_set_mem_fn(png_structrp png_ptr, png_voidp mem_ptr, png_malloc_ptr malloc_fn, png_free_ptr free_fn);
```

public API; declared `png.h:1680`. Guard: `PNG_USER_MEM_SUPPORTED`.

- Stores `mem_ptr`, `malloc_fn`, `free_fn` in the struct (`pngmem.c:262-272`). Allocations already made keep being freed with whatever `free_fn` is current at the time, so set it before any allocation and never change it afterwards. `malloc_fn` may be `NULL` (then `malloc`); the application owns `mem_ptr`. NULL rule.


#### `png_get_mem_ptr` (`pngmem.c:278-285`)

```c
png_voidp png_get_mem_ptr(png_const_structrp png_ptr);
```

public API; declared `png.h:1684`. Guard: `PNG_USER_MEM_SUPPORTED`.

- Returns `png_ptr->mem_ptr`, `NULL` for a `NULL` `png_ptr` (`pngmem.c:278-285`). Intended for use inside `malloc_fn`/`free_fn`.


### 6.3 pngerror.c: errors, warnings, `setjmp`


#### `png_error` (`pngerror.c:38-49`)

```c
void __attribute__((noreturn)) png_error(png_const_structrp png_ptr, png_const_charp error_message);
```

public API; declared `png.h:1866`. Guard: `PNG_ERROR_TEXT_SUPPORTED` (else `png_err`, empty message).

- Raises a fatal error: calls `error_fn(png_ptr, error_message)` if set, then, if that returns or there is none, `png_default_error`; never returns (section 2) (`pngerror.c:38-49`). `png_ptr` may be `NULL`: the default handler prints and then `abort()`s. The message string need only live for the call.


#### `png_safecat` (`pngerror.c:72-86`)

```c
size_t png_safecat(png_charp buffer, size_t bufsize, size_t pos, png_const_charp string);
```

exported internal (not part of the public API); declared `pngpriv.h:1935`. Guard: none.

- Appends `string` to `buffer` (size `bufsize`) at `pos`, always NUL-terminating, never writing past `bufsize - 1`; returns the new position. Tolerates `buffer == NULL` or `pos >= bufsize` (writes nothing, returns `pos`) and `string == NULL` (`pngerror.c:72-86`). Not part of the public API.


#### `png_format_number` (`pngerror.c:93-167`)

```c
png_charp png_format_number(png_const_charp start, png_charp end, int format, png_alloc_size_t number);
```

exported internal (not part of the public API); declared `pngpriv.h:1948`. Guard: `PNG_WARNINGS_SUPPORTED` or `PNG_TIME_RFC1123_SUPPORTED`.

- Formats `number` right-to-left ending at `end` (one past the buffer; a NUL is stored at `end[-1]`), stopping at `start`; returns a pointer to the first character. `format` is one of `PNG_NUMBER_FORMAT_u`/`_d` 1 (decimal), `_02u`/`_02d` 2 (at least two digits), `_x` 3 (upper-case hex), `_02x` 4, `_fixed` 5 (a fixed-point value as `d.ddddd` with trailing fraction zeros dropped; `0` for zero), `pngpriv.h:1962-1968`; anything else yields an empty number. The buffer should be `PNG_NUMBER_BUFFER_SIZE` = 24 bytes (`pngerror.c:93-167`). Not part of the public API; no errors.


#### `png_warning` (`pngerror.c:176-185`)

```c
void png_warning(png_const_structrp png_ptr, png_const_charp warning_message);
```

public API; declared `png.h:1886`. Guard: `PNG_WARNINGS_SUPPORTED`.

- Calls `warning_fn(png_ptr, message)` if set, else the default (prints `libpng warning: <message>` to `stderr` under `PNG_CONSOLE_IO_SUPPORTED`); returns (`pngerror.c:176-185`). `png_ptr` may be `NULL`.


#### `png_warning_parameter` (`pngerror.c:192-198`)

```c
void png_warning_parameter(char (*p)[32], int number, png_const_charp string);
```

exported internal (not part of the public API); declared `pngpriv.h:1982`. Guard: `PNG_WARNINGS_SUPPORTED`.

- Stores `string` (cut to 31 bytes) as parameter `number` (1..8, `PNG_WARNING_PARAMETER_COUNT`; other numbers ignored) of the `png_warning_parameters` array `p` (8 x 32 chars) (`pngerror.c:192-198`). Not part of the public API.


#### `png_warning_parameter_unsigned` (`pngerror.c:200-206`)

```c
void png_warning_parameter_unsigned(char (*p)[32], int number, int format, png_alloc_size_t value);
```

exported internal (not part of the public API); declared `pngpriv.h:1988`. Guard: same.

- Formats `value` with `png_format_number` (`format` as above) into parameter `number` (`pngerror.c:200-206`). Not part of the public API.


#### `png_warning_parameter_signed` (`pngerror.c:208-227`)

```c
void png_warning_parameter_signed(char (*p)[32], int number, int format, png_int_32 value);
```

exported internal (not part of the public API); declared `pngpriv.h:1994`. Guard: same.

- As above for a signed `value`; a negative value gets a leading `-` (`pngerror.c:208-227`). Not part of the public API.


#### `png_formatted_warning` (`pngerror.c:229-303`)

```c
void png_formatted_warning(png_const_structrp png_ptr, char (*p)[32], png_const_charp message);
```

exported internal (not part of the public API); declared `pngpriv.h:1998`. Guard: same.

- Builds a message of at most 191 characters from `message`, replacing `@1`..`@8` by the parameters of `p` (an unknown `@x` is left as written), then `png_warning`s it (`pngerror.c:229-303`). Not part of the public API; used by `png_check_keyword`.


#### `png_benign_error` (`pngerror.c:307-335`)

```c
void png_benign_error(png_const_structrp png_ptr, png_const_charp warning_message);
```

public API; declared `png.h:1900`. Guard: `PNG_BENIGN_ERRORS_SUPPORTED`.

- Warning if `PNG_FLAG_BENIGN_ERRORS_WARN` is set, else error; chunk-qualified (`png_chunk_warning`/`png_chunk_error`) on a read struct with a non-zero `chunk_name`, otherwise `png_warning`/`png_error` (`pngerror.c:307-335`). Default build: warning for read structs, error for write structs (section 2). `png_ptr` is dereferenced without a NULL check. When it is an error it does not return.


#### `png_app_warning` (`pngerror.c:337-348`)

```c
void png_app_warning(png_const_structrp png_ptr, png_const_charp message);
```

exported internal (not part of the public API); declared `pngpriv.h:2023`. Guard: `PNG_BENIGN_ERRORS_SUPPORTED`.

- `png_warning` if `PNG_FLAG_APP_WARNINGS_WARN` is set (it is, by default), else `png_error` (`pngerror.c:337-348`). Not part of the public API.


#### `png_app_error` (`pngerror.c:350-361`)

```c
void png_app_error(png_const_structrp png_ptr, png_const_charp message);
```

exported internal (not part of the public API); declared `pngpriv.h:2030`. Guard: `PNG_BENIGN_ERRORS_SUPPORTED`.

- `png_warning` if `PNG_FLAG_APP_ERRORS_WARN` is set (not by default), else `png_error` (`pngerror.c:350-361`). Not part of the public API.


#### `png_chunk_error` (`pngerror.c:425-438`)

```c
void __attribute__((noreturn)) png_chunk_error(png_const_structrp png_ptr, png_const_charp error_message);
```

public API; declared `png.h:1871`. Guard: `PNG_READ_SUPPORTED` and `PNG_ERROR_TEXT_SUPPORTED`.

- `png_error` with the message prefixed by the current chunk name (`IHDR: ...`, section 2); with a `NULL` `png_ptr` it is a plain `png_error` (`pngerror.c:425-438`). Does not return. Despite its place in `pngerror.c` it is meaningful only while reading (`chunk_name` is set by the reader).


#### `png_chunk_warning` (`pngerror.c:442-454`)

```c
void png_chunk_warning(png_const_structrp png_ptr, png_const_charp warning_message);
```

public API; declared `png.h:1890`. Guard: `PNG_WARNINGS_SUPPORTED`.

- `png_warning` with the chunk-name prefix (`pngerror.c:442-454`). Returns.


#### `png_chunk_benign_error` (`pngerror.c:459-472`)

```c
void png_chunk_benign_error(png_const_structrp png_ptr, png_const_charp warning_message);
```

public API; declared `png.h:1905`. Guard: `PNG_READ_SUPPORTED` and `PNG_BENIGN_ERRORS_SUPPORTED`.

- `png_chunk_warning` if `PNG_FLAG_BENIGN_ERRORS_WARN` is set, else `png_chunk_error` (`pngerror.c:459-472`).


#### `png_chunk_report` (`pngerror.c:476-513`)

```c
void png_chunk_report(png_const_structrp png_ptr, png_const_charp message, int error);
```

exported internal (not part of the public API); declared `pngpriv.h:2041`. Guard: none (the read and write branches follow `PNG_READ_SUPPORTED` / `PNG_WRITE_SUPPORTED`).

- Routes a data problem by `error` level: see section 2 (`pngerror.c:476-513`). Read struct: `PNG_CHUNK_WARNING` (0) and `PNG_CHUNK_WRITE_ERROR` (1) -> `png_chunk_warning`, `PNG_CHUNK_ERROR` (2) -> `png_chunk_benign_error`. Write struct: 0 -> `png_app_warning`, 1 and 2 -> `png_app_error`. Not part of the public API.


#### `png_fixed_error` (`pngerror.c:517-535`)

```c
void __attribute__((noreturn)) png_fixed_error(png_const_structrp png_ptr, png_const_charp name);
```

exported internal (not part of the public API); declared `pngpriv.h:1926`. Guard: `PNG_ERROR_TEXT_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `png_error(png_ptr, "fixed point overflow in " + name)` with `name` cut to 195 characters (`pngerror.c:517-535`); a `NULL` `name` gives the bare prefix. Does not return. Not part of the public API.


#### `png_set_longjmp_fn` (`pngerror.c:543-610`)

```c
jmp_buf * png_set_longjmp_fn(png_structrp png_ptr, png_longjmp_ptr longjmp_fn, size_t jmp_buf_size);
```

public API; declared `png.h:971`. Guard: `PNG_SETJMP_SUPPORTED`.

- Registers the `longjmp` function the library calls on a fatal error and returns the `jmp_buf *` to `setjmp` on; `NULL` if `png_ptr` is `NULL`, the buffer cannot be allocated, or `jmp_buf_size` differs from the one used before (`png_warning` "Application jmp_buf size changed"). Raises `png_error` "Libpng jmp_buf still allocated" in the case described in section 2 (`pngerror.c:543-610`). Writes `jmp_buf_ptr`, `jmp_buf_size`, `longjmp_fn`; may allocate `jmp_buf_size` bytes with the user's allocator (`png_malloc_warn`). `longjmp_fn` is the application's `longjmp` (or a wrapper) and is stored as given; `png.h:964-969` says `NULL` is acceptable when the default error function is replaced; with the default error function a `NULL` here makes `png_longjmp` call `abort()` (`pngerror.c:676-690`).


#### `png_free_jmpbuf` (`pngerror.c:612-649`)

```c
void png_free_jmpbuf(png_structrp png_ptr);
```

exported internal (not part of the public API); declared `pngpriv.h:1185`. Guard: `PNG_SETJMP_SUPPORTED`.

- Frees a `jmp_buf` the library allocated (not `jmp_buf_local`), arming a stack `jmp_buf` first so that an error in `png_free` returns here, then clears `jmp_buf_ptr`, `jmp_buf_size`, `longjmp_fn` (`pngerror.c:612-649`). Not part of the public API; called from `png_destroy_png_struct`.


#### `png_longjmp` (`pngerror.c:671-691`)

```c
void __attribute__((noreturn)) png_longjmp(png_const_structrp png_ptr, int val);
```

public API; declared `png.h:984`. Guard: `PNG_SETJMP_SUPPORTED` for the jump; always present.

- `png_ptr->longjmp_fn(*png_ptr->jmp_buf_ptr, val)` if both are set; otherwise `abort()` (`PNG_ABORT`). Never returns. For the application's own use in place of `longjmp(png_jmpbuf(png_ptr), val)` (`pngerror.c:671-691`).


#### `png_set_error_fn` (`pngerror.c:717-731`)

```c
void png_set_error_fn(png_structrp png_ptr, png_voidp error_ptr, png_error_ptr error_fn, png_error_ptr warning_fn);
```

public API; declared `png.h:1640`. Guard: none.

- Sets `error_ptr`, `error_fn`, `warning_fn` (the latter only with `PNG_WARNINGS_SUPPORTED`); each function may be `NULL` for the library default. Can be called at any time; the functions have the signature `void (*)(png_structp, png_const_charp)` and an error function **must not return** (if it does, libpng calls the default handler, section 2). NULL rule (`pngerror.c:717-731`).


#### `png_get_error_ptr` (`pngerror.c:738-745`)

```c
png_voidp png_get_error_ptr(png_const_structrp png_ptr);
```

public API; declared `png.h:1645`. Guard: none.

- Returns `png_ptr->error_ptr` (the application's context for its error/warning functions); `NULL` for a `NULL` `png_ptr` (`pngerror.c:738-745`).


#### `png_safe_error` (`pngerror.c:763-796`)

```c
void __attribute__((noreturn)) png_safe_error(png_structp png_ptr, png_const_charp error_message);
```

exported internal (not part of the public API); declared `pngpriv.h:2309`. Guard: `PNG_SIMPLIFIED_READ_SUPPORTED` or `PNG_SIMPLIFIED_WRITE_SUPPORTED`.

- The simplified API's `error_fn`: `png_ptr->error_ptr` is the `png_image`; copies the message into `image->message`, sets `PNG_IMAGE_ERROR`, and `longjmp`s to the `png_safe_execute` buffer; if there is none it records `bad longjmp: <message>` and calls `abort()` (`pngerror.c:763-796`). Never returns. Not part of the public API.


#### `png_safe_warning` (`pngerror.c:799-811`)

```c
void png_safe_warning(png_structp png_ptr, png_const_charp warning_message);
```

exported internal (not part of the public API); declared `pngpriv.h:2314`. Guard: `PNG_SIMPLIFIED_*_SUPPORTED` and `PNG_WARNINGS_SUPPORTED`.

- The simplified API's `warning_fn`: records the first warning only (if `warning_or_error == 0`) in `image->message` and sets `PNG_IMAGE_WARNING` (`pngerror.c:799-811`). Not part of the public API.


#### `png_safe_execute` (`pngerror.c:814-848`)

```c
int png_safe_execute(png_imagep image, int (*function)(png_voidp), png_voidp arg);
```

exported internal (not part of the public API); declared `pngpriv.h:2321`. Guard: `PNG_SIMPLIFIED_READ_SUPPORTED` or `PNG_SIMPLIFIED_WRITE_SUPPORTED`.

- Runs `function(arg)` with a fresh `jmp_buf` installed in `image->opaque->error_buf`; returns 1 if it returns non-zero, 0 if it returns 0 or an error `longjmp`ed back; restores the previous buffer; if that was none, frees the image (`png_image_free`) on failure (`pngerror.c:814-848`). Not part of the public API.


### 6.4 pngtrans.c: transforms shared by read and write


#### `png_set_bgr` (`pngtrans.c:19-28`)

```c
void png_set_bgr(png_structrp png_ptr);
```

public API; declared `png.h:1104`. Guard: `PNG_READ_BGR_SUPPORTED` or `PNG_WRITE_BGR_SUPPORTED`.

- Sets `PNG_BGR` in `png_ptr->transformations`: colour samples are swapped to blue-green-red order (`png_do_bgr`) on read, or taken as BGR on write (`pngtrans.c:19-28`). NULL rule. Call before the first row.


#### `png_set_swap` (`pngtrans.c:33-43`)

```c
void png_set_swap(png_structrp png_ptr);
```

public API; declared `png.h:1302`. Guard: `PNG_READ_SWAP_SUPPORTED` or `PNG_WRITE_SWAP_SUPPORTED`.

- Sets `PNG_SWAP_BYTES` (16-bit samples in little-endian order) **only if `png_ptr->bit_depth == 16`** at the time of the call: `png_ptr->bit_depth` is set by the reader's IHDR handler (`pngrutil.c:935`) and by the writer's `png_write_IHDR` (`pngwutil.c:812`), so on a read struct that means after `png_read_info`, on a write struct after `png_write_info` (`png_set_IHDR` sets only the `png_info`); earlier the call silently does nothing (`pngtrans.c:33-43`). NULL rule.


#### `png_set_packing` (`pngtrans.c:48-63`)

```c
void png_set_packing(png_structrp png_ptr);
```

public API; declared `png.h:1308`. Guard: `PNG_READ_PACK_SUPPORTED` or `PNG_WRITE_PACK_SUPPORTED`.

- If `bit_depth < 8`: sets `PNG_PACK` (unpack 1, 2, 4-bit samples to one byte each on read; pack them on write) and, with `PNG_WRITE_SUPPORTED`, `png_ptr->usr_bit_depth = 8` (`pngtrans.c:48-63`). Silent no-op for depth >= 8 or when the depth is not yet known (same timing as `png_set_swap`). NULL rule.


#### `png_set_packswap` (`pngtrans.c:68-78`)

```c
void png_set_packswap(png_structrp png_ptr);
```

public API; declared `png.h:1315`. Guard: `PNG_READ_PACKSWAP_SUPPORTED` or `PNG_WRITE_PACKSWAP_SUPPORTED`.

- If `bit_depth < 8`: sets `PNG_PACKSWAP` (the leftmost pixel in the least significant bits) (`pngtrans.c:68-78`). Silent no-op otherwise. NULL rule.


#### `png_set_shift` (`pngtrans.c:82-121`)

```c
void png_set_shift(png_structrp png_ptr, png_const_color_8p true_bits);
```

public API; declared `png.h:1321`. Guard: `PNG_READ_SHIFT_SUPPORTED` or `PNG_WRITE_SHIFT_SUPPORTED`.

- Sets `PNG_SHIFT` and copies `*true_bits` to `png_ptr->shift`. `true_bits` must give, for each channel of the image (red, green, blue for colour types, `gray` otherwise, plus `alpha` if the type has alpha), a value in 1..`bit_depth`; else `png_app_error` "png_set_shift: invalid shift values" (an error by default) and nothing is set (`pngtrans.c:82-121`). Silent no-op for `NULL` pointers. Uses `png_ptr->color_type` and `bit_depth`, so it too must follow `png_read_info` / `png_write_info`.


#### `png_set_interlace_handling` (`pngtrans.c:126-138`)

```c
int png_set_interlace_handling(png_structrp png_ptr);
```

public API; declared `png.h:1333`. Guard: `PNG_READ_INTERLACING_SUPPORTED` or `PNG_WRITE_INTERLACING_SUPPORTED`.

- If the image is interlaced (`png_ptr->interlaced != 0`) sets `PNG_INTERLACE` and returns 7 (the number of passes); returns 1 otherwise or if `png_ptr` is `NULL` (`pngtrans.c:126-138`). `png_ptr->interlaced` is set with the header (`pngrutil.c:936`, `pngwutil.c:814`), so call it after `png_read_info` / `png_write_info`; the application must then read/write each row once per pass.


#### `png_set_filler` (`pngtrans.c:147-229`)

```c
void png_set_filler(png_structrp png_ptr, png_uint_32 filler, int flags);
```

public API; declared `png.h:1290`. Guard: `PNG_READ_FILLER_SUPPORTED` or `PNG_WRITE_FILLER_SUPPORTED`.

- Read struct: stores `filler` (as `png_uint_16`, `png_ptr->filler`) to be added as an extra channel of 8- or 16-bit data (`pngtrans.c:158-169`). Write struct: tells the writer that the application's rows carry an extra filler byte to drop; sets `usr_channels` to 4 for RGB, 2 for grey of depth >= 8 (`pngtrans.c:183-193`); `png_app_error` "png_set_filler is invalid for low bit depth gray output" for low-depth grey, "png_set_filler: inappropriate color type" for other colour types, with nothing set (`pngtrans.c:196-211`). If the direction is compiled out, `png_app_error` "png_set_filler not supported on read/write". Success: sets `PNG_FILLER` and `PNG_FLAG_FILLER_AFTER` for `filler_loc == PNG_FILLER_AFTER` (1), clears it for `PNG_FILLER_BEFORE` (0) (`pngtrans.c:222-228`). The range of `filler_loc` is not checked: any other value means "before". Whole function `pngtrans.c:147-229`.


#### `png_set_add_alpha` (`pngtrans.c:232-244`)

```c
void png_set_add_alpha(png_structrp png_ptr, png_uint_32 filler, int flags);
```

public API; declared `png.h:1296`. Guard: same.

- `png_set_filler` and, if that set `PNG_FILLER`, also `PNG_ADD_ALPHA`: the filler becomes a real alpha channel (read; `pngtrans.c:232-244`). Errors as `png_set_filler`.


#### `png_set_swap_alpha` (`pngtrans.c:250-259`)

```c
void png_set_swap_alpha(png_structrp png_ptr);
```

public API; declared `png.h:1278`. Guard: `PNG_READ_SWAP_ALPHA_SUPPORTED` or `PNG_WRITE_SWAP_ALPHA_SUPPORTED`.

- Sets `PNG_SWAP_ALPHA` (ARGB / AG order instead of RGBA / GA) (`pngtrans.c:250-259`). NULL rule.


#### `png_set_invert_alpha` (`pngtrans.c:264-273`)

```c
void png_set_invert_alpha(png_structrp png_ptr);
```

public API; declared `png.h:1284`. Guard: `PNG_READ_INVERT_ALPHA_SUPPORTED` or `PNG_WRITE_INVERT_ALPHA_SUPPORTED`.

- Sets `PNG_INVERT_ALPHA` (alpha 0 = opaque) (`pngtrans.c:264-273`). NULL rule.


#### `png_set_invert_mono` (`pngtrans.c:277-286`)

```c
void png_set_invert_mono(png_structrp png_ptr);
```

public API; declared `png.h:1339`. Guard: `PNG_READ_INVERT_SUPPORTED` or `PNG_WRITE_INVERT_SUPPORTED`.

- Sets `PNG_INVERT_MONO` (monochrome: 0 = white; applied by `png_do_invert`) (`pngtrans.c:277-286`). NULL rule.


#### `png_do_invert` (`pngtrans.c:289-340`)

```c
void png_do_invert(png_row_infop row_info, png_bytep row);
```

exported internal (not part of the public API); declared `pngpriv.h:1765`. Guard: `PNG_READ_INVERT_SUPPORTED` or `PNG_WRITE_INVERT_SUPPORTED`.

- Row transform (not part of the public API): inverts every byte (`~byte`) of a **grey** row of any bit depth, or only the grey sample of grey+alpha rows (every second byte at depth 8, every second 16-bit pair at depth 16); other colour types are left alone (`pngtrans.c:289-340`). Operates in place on `row` according to `row_info`.


#### `png_do_swap` (`pngtrans.c:346-371`)

```c
void png_do_swap(png_row_infop row_info, png_bytep row);
```

exported internal (not part of the public API); declared `pngpriv.h:1751`. Guard: `PNG_16BIT_SUPPORTED` and (`PNG_READ_SWAP_SUPPORTED` or `PNG_WRITE_SWAP_SUPPORTED`).

- Row transform (not part of the public API): swaps the two bytes of each of the `width * channels` samples when `bit_depth == 16` (`pngtrans.c:346-371`).


#### `png_do_packswap` (`pngtrans.c:482-508`)

```c
void png_do_packswap(png_row_infop row_info, png_bytep row);
```

exported internal (not part of the public API); declared `pngpriv.h:1759`. Guard: `PNG_READ_PACKSWAP_SUPPORTED` or `PNG_WRITE_PACKSWAP_SUPPORTED`.

- Row transform (not part of the public API): reverses the order of the pixels inside each byte of a row of bit depth 1, 2 or 4, with a 256-entry table per depth (`pngtrans.c:482-508`); other depths unchanged.


#### `png_do_strip_channel` (`pngtrans.c:521-642`)

```c
void png_do_strip_channel(png_row_infop row_info, png_bytep row, int at_start);
```

exported internal (not part of the public API); declared `pngpriv.h:1744`. Guard: `PNG_WRITE_FILLER_SUPPORTED` or `PNG_READ_STRIP_ALPHA_SUPPORTED`.

- Row transform (not part of the public API): removes the filler/alpha channel of a 2-channel (grey+alpha) or 4-channel (RGBA) row of depth 8 or 16, in place. `at_start` non-zero: the channel is first (AG, ARGB); zero: last (GA, RGBA). Updates `row_info->channels`, `pixel_depth` (8/16/24/48), `rowbytes`, and turns `PNG_COLOR_TYPE_GRAY_ALPHA` into `GRAY` and `RGB_ALPHA` into `RGB`; any other channel count or bit depth leaves the row unchanged (`pngtrans.c:521-642`).


#### `png_do_bgr` (`pngtrans.c:647-721`)

```c
void png_do_bgr(png_row_infop row_info, png_bytep row);
```

exported internal (not part of the public API); declared `pngpriv.h:1771`. Guard: `PNG_READ_BGR_SUPPORTED` or `PNG_WRITE_BGR_SUPPORTED`.

- Row transform (not part of the public API): for colour rows (RGB, RGBA) of depth 8 or 16 swaps the red and blue sample of each pixel in place; grey and palette rows unchanged (`pngtrans.c:647-721`).


#### `png_do_check_palette_indexes` (`pngtrans.c:727-826`)

```c
void png_do_check_palette_indexes(png_structrp png_ptr, png_row_infop row_info);
```

exported internal (not part of the public API); declared `pngpriv.h:1920`. Guard: `PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED` or `PNG_WRITE_CHECK_FOR_INVALID_INDEX_SUPPORTED`.

- Row check (not part of the public API): if `0 < num_palette < 2^bit_depth`, scans `png_ptr->row_buf[1 .. rowbytes]` (the byte at index 0 is the filter byte) for indices of depth 1, 2, 4, 8 (ignoring the padding bits of the last byte) and raises `png_ptr->num_palette_max` to the largest seen (for depth 1 it only ever sets it to 1) (`pngtrans.c:727-826`). Read by `png_get_palette_max`.


#### `png_set_user_transform_info` (`pngtrans.c:832-854`)

```c
void png_set_user_transform_info(png_structrp png_ptr, png_voidp user_transform_ptr, int user_transform_depth, int user_transform_channels);
```

public API; declared `png.h:1699`. Guard: (`PNG_READ_USER_TRANSFORM_SUPPORTED` or `PNG_WRITE_USER_TRANSFORM_SUPPORTED`) and `PNG_USER_TRANSFORM_PTR_SUPPORTED`.

- Stores the application's pointer and the depth/channels its transform will produce (`user_transform_ptr`, `user_transform_depth`, `user_transform_channels`, the last two as `png_byte`, no range check) (`pngtrans.c:832-854`). On a read struct after the rows were initialised (`PNG_FLAG_ROW_INIT`, i.e. after `png_start_read_image` or `png_read_update_info`) it is `png_app_error` "info change after png_start_read_image or png_read_update_info" and nothing is stored.


#### `png_get_user_transform_ptr` (`pngtrans.c:863-870`)

```c
png_voidp png_get_user_transform_ptr(png_const_structrp png_ptr);
```

public API; declared `png.h:1704`. Guard: same.

- Returns `png_ptr->user_transform_ptr`; `NULL` for a `NULL` `png_ptr` (`pngtrans.c:863-870`).


#### `png_get_current_row_number` (`pngtrans.c:874-884`)

```c
png_uint_32 png_get_current_row_number(png_const_structrp png_ptr);
```

public API; declared `png.h:1720`. Guard: (`PNG_READ_USER_TRANSFORM_SUPPORTED` or `PNG_WRITE_USER_TRANSFORM_SUPPORTED`) and `PNG_USER_TRANSFORM_INFO_SUPPORTED`.

- Returns `png_ptr->row_number` (for an interlaced image the row within the current pass's sub-image); `PNG_UINT_32_MAX` for a `NULL` `png_ptr` (`pngtrans.c:874-884`). For use inside a user transform callback.


#### `png_get_current_pass_number` (`pngtrans.c:886-892`)

```c
png_byte png_get_current_pass_number(png_const_structrp png_ptr);
```

public API; declared `png.h:1722`. Guard: same.

- Returns `png_ptr->pass` (0..6; 0 for non-interlaced images), or 8 for a `NULL` `png_ptr` (`pngtrans.c:886-892`).


### 6.5 pngget.c: the `png_get_*` accessors


#### `png_get_valid` (`pngget.c:18-37`)

```c
png_uint_32 png_get_valid(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32 flag);
```

public API; declared `png.h:1934`. Guard: none.

- Returns `info_ptr->valid & flag` (a non-zero value, not necessarily 1, if any requested bit is set); 0 if either pointer is `NULL`. **Except** `flag == PNG_INFO_tRNS` (exactly that value): returns 0 when `png_ptr->num_trans == 0` (`PNG_READ_tRNS_SUPPORTED`, `pngget.c:24-30`); see the note after the table in section 4. `flag` may combine bits (`pngget.c:18-37`).


#### `png_get_rowbytes` (`pngget.c:39-46`)

```c
size_t png_get_rowbytes(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1938`. Guard: none.

- Returns `info_ptr->rowbytes`: the bytes in one row of the *file's* image, filter byte excluded, set by `png_set_IHDR` / the reader's IHDR handler (`png_set_IHDR`: `PNG_ROWBYTES(pixel_depth, width)`); **not** updated by the read transforms until `png_read_update_info` runs `png_read_transform_info`, which recomputes it for the transformed image (`pngread.c:183`, `pngrtran.c:2269`). 0 for a `NULL` pointer (`pngget.c:39-46`).


#### `png_get_rows` (`pngget.c:49-56`)

```c
png_bytepp png_get_rows(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1945`. Guard: `PNG_INFO_IMAGE_SUPPORTED`.

- Returns `info_ptr->row_pointers` (`NULL` if none or a `NULL` pointer): the array of `height` row pointers that `png_read_image`/`png_read_png`/`png_set_rows` use; the array is owned by libpng only if `PNG_FREE_ROWS` is in `free_me` (`pngget.c:48-56`).


#### `png_get_image_width` (`pngget.c:61-68`)

```c
png_uint_32 png_get_image_width(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1961`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->width` (`png_uint_32`); 0 for a `NULL` pointer (`pngget.c:61-68`).


#### `png_get_image_height` (`pngget.c:70-77`)

```c
png_uint_32 png_get_image_height(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1965`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->height`; 0 for a `NULL` pointer (`pngget.c:70-77`).


#### `png_get_bit_depth` (`pngget.c:79-86`)

```c
png_byte png_get_bit_depth(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1969`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->bit_depth` (`png_byte`); 0 for a `NULL` pointer (`pngget.c:79-86`).


#### `png_get_color_type` (`pngget.c:88-95`)

```c
png_byte png_get_color_type(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1973`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->color_type`; 0 for a `NULL` pointer, which is indistinguishable from greyscale (`pngget.c:88-95`).


#### `png_get_filter_type` (`pngget.c:97-104`)

```c
png_byte png_get_filter_type(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1977`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->filter_type`; 0 for a `NULL` pointer (`pngget.c:97-104`).


#### `png_get_interlace_type` (`pngget.c:106-113`)

```c
png_byte png_get_interlace_type(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1981`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->interlace_type` (0 none, 1 Adam7); 0 for a `NULL` pointer (`pngget.c:106-113`).


#### `png_get_compression_type` (`pngget.c:115-122`)

```c
png_byte png_get_compression_type(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1985`. Guard: `PNG_EASY_ACCESS_SUPPORTED`.

- Returns `info_ptr->compression_type`; 0 for a `NULL` pointer (`pngget.c:115-122`).


#### `png_get_x_pixels_per_meter` (`pngget.c:124-143`)

```c
png_uint_32 png_get_x_pixels_per_meter(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1991`. Guard: `PNG_EASY_ACCESS_SUPPORTED`; the body needs `PNG_pHYs_SUPPORTED`.

- Returns `info_ptr->x_pixels_per_unit` if `PNG_INFO_pHYs` is valid **and** `phys_unit_type == PNG_RESOLUTION_METER` (1); otherwise 0 (including the unit-unknown case and a `NULL` pointer) (`pngget.c:124-143`).


#### `png_get_y_pixels_per_meter` (`pngget.c:145-164`)

```c
png_uint_32 png_get_y_pixels_per_meter(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1993`. Guard: same.

- As above for `y_pixels_per_unit` (`pngget.c:145-164`).


#### `png_get_pixels_per_meter` (`pngget.c:166-185`)

```c
png_uint_32 png_get_pixels_per_meter(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1989`. Guard: same.

- Returns `x_pixels_per_unit` if `pHYs` is valid, the unit is the metre **and** `x_pixels_per_unit == y_pixels_per_unit`; else 0 (`pngget.c:166-185`).


#### `png_get_pixel_aspect_ratio` (`pngget.c:188-208`)

```c
float png_get_pixel_aspect_ratio(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1997`. Guard: `PNG_EASY_ACCESS_SUPPORTED`, `PNG_FLOATING_POINT_SUPPORTED`; body needs `PNG_READ_pHYs_SUPPORTED`.

- Returns `(float) y_pixels_per_unit / (float) x_pixels_per_unit` if `pHYs` is valid and `x_pixels_per_unit != 0` (whatever the unit); else 0.0 (`pngget.c:188-208`). Note it is guarded by `PNG_READ_pHYs_SUPPORTED`, not `PNG_pHYs_SUPPORTED`.


#### `png_get_pixel_aspect_ratio_fixed` (`pngget.c:212-240`)

```c
png_fixed_point png_get_pixel_aspect_ratio_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1999`. Guard: `PNG_EASY_ACCESS_SUPPORTED`, `PNG_FIXED_POINT_SUPPORTED`; body needs `PNG_READ_pHYs_SUPPORTED`.

- The same ratio as a fixed-point value (x 100000) via `png_muldiv(y, PNG_FP_1, x)`; 0 unless `pHYs` is valid and both counts are in 1..`PNG_UINT_31_MAX`, or if the ratio overflows (`pngget.c:212-240`).


#### `png_get_x_offset_microns` (`pngget.c:243-261`)

```c
png_int_32 png_get_x_offset_microns(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2007`. Guard: `PNG_EASY_ACCESS_SUPPORTED`; body needs `PNG_oFFs_SUPPORTED`.

- Returns `info_ptr->x_offset` if `PNG_INFO_oFFs` is valid and `offset_unit_type == PNG_OFFSET_MICROMETER` (1); else 0 (`pngget.c:243-261`). Return type `png_int_32`.


#### `png_get_y_offset_microns` (`pngget.c:263-281`)

```c
png_int_32 png_get_y_offset_microns(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2009`. Guard: same.

- As above for `y_offset` (`pngget.c:263-281`).


#### `png_get_x_offset_pixels` (`pngget.c:283-301`)

```c
png_int_32 png_get_x_offset_pixels(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2003`. Guard: same.

- Returns `x_offset` if `oFFs` is valid and `offset_unit_type == PNG_OFFSET_PIXEL` (0); else 0 (`pngget.c:283-301`).


#### `png_get_y_offset_pixels` (`pngget.c:303-321`)

```c
png_int_32 png_get_y_offset_pixels(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2005`. Guard: same.

- As above for `y_offset` (`pngget.c:303-321`).


#### `png_get_pixels_per_inch` (`pngget.c:356-360`)

```c
png_uint_32 png_get_pixels_per_inch(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2619`. Guard: `PNG_EASY_ACCESS_SUPPORTED` and `PNG_INCH_CONVERSIONS_SUPPORTED`.

- `ppi_from_ppm(png_get_pixels_per_meter(...))`: pixels per metre x 127 / 5000, rounded (`png_muldiv`), i.e. x 0.0254; 0 if the input is 0 or exceeds `PNG_UINT_31_MAX` or the product overflows (`pngget.c:324-360`).


#### `png_get_x_pixels_per_inch` (`pngget.c:362-366`)

```c
png_uint_32 png_get_x_pixels_per_inch(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2622`. Guard: same.

- As above from `png_get_x_pixels_per_meter` (`pngget.c:362-366`).


#### `png_get_y_pixels_per_inch` (`pngget.c:368-372`)

```c
png_uint_32 png_get_y_pixels_per_inch(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2625`. Guard: same.

- As above from `png_get_y_pixels_per_meter` (`pngget.c:368-372`).


#### `png_get_x_offset_inches_fixed` (`pngget.c:392-398`)

```c
png_fixed_point png_get_x_offset_inches_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2631`. Guard: `PNG_INCH_CONVERSIONS_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- The micron offset converted to inches x 100000 (`png_muldiv(microns, 500, 127)`); on overflow `png_warning` "fixed point overflow ignored" and returns 0 (`pngget.c:375-398`).


#### `png_get_y_offset_inches_fixed` (`pngget.c:402-408`)

```c
png_fixed_point png_get_y_offset_inches_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2638`. Guard: same.

- As above for the y offset (`pngget.c:402-408`).


#### `png_get_x_offset_inches` (`pngget.c:412-419`)

```c
float png_get_x_offset_inches(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2628`. Guard: `PNG_INCH_CONVERSIONS_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `(float)(png_get_x_offset_microns(...) * .00003937)` (`pngget.c:412-419`); 0 when the offset is not in micrometres.


#### `png_get_y_offset_inches` (`pngget.c:423-430`)

```c
float png_get_y_offset_inches(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2635`. Guard: same.

- As above for y (`pngget.c:423-430`).


#### `png_get_pHYs_dpi` (`pngget.c:434-471`)

```c
png_uint_32 png_get_pHYs_dpi(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32 * res_x, png_uint_32 * res_y, int * unit_type);
```

public API; declared `png.h:2643`. Guard: `PNG_INCH_CONVERSIONS_SUPPORTED` and `PNG_pHYs_SUPPORTED`.

- If `pHYs` is valid: stores `x_pixels_per_unit` in `*res_x`, `y_pixels_per_unit` in `*res_y`, `phys_unit_type` in `*unit_type` (each output may be `NULL`; each non-`NULL` one adds `PNG_INFO_pHYs` to the result), and, **only if `unit_type` is non-NULL and equals 1 (metre)**, converts the resolutions in place to dots per inch, `(png_uint_32)(res * .0254 + .50)`; returns `PNG_INFO_pHYs` if anything was stored, else 0 (`pngget.c:434-471`). Beware: with `unit_type == NULL` the values are returned unconverted.


#### `png_get_channels` (`pngget.c:480-487`)

```c
png_byte png_get_channels(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:1956`. Guard: none.

- Returns `info_ptr->channels` (1..4; for the file's image, set by `png_set_IHDR`; recomputed for the transformed image by `png_read_transform_info`, `pngrtran.c:2221-2262`); 0 for a `NULL` pointer (`pngget.c:480-487`).


#### `png_get_signature` (`pngget.c:490-497`)

```c
png_const_bytep png_get_signature(png_const_structrp png_ptr, png_const_inforp info_ptr);
```

public API; declared `png.h:2016`. Guard: `PNG_READ_SUPPORTED`.

- Returns `info_ptr->signature`, the 8 bytes the reader saw at the start of the file (`png_const_bytep`, valid as long as the `png_info`); `NULL` for a `NULL` pointer (`pngget.c:490-497`). Meaningful only on an info filled by a reader.


#### `png_get_bKGD` (`pngget.c:501-516`)

```c
png_uint_32 png_get_bKGD(png_const_structrp png_ptr, png_inforp info_ptr, png_color_16p * background);
```

public API; declared `png.h:2021`. Guard: `PNG_bKGD_SUPPORTED`.

- If `bKGD` is valid and `background != NULL`: `*background = &info_ptr->background` (pointer into the info; `png_color_16`: `index` for palette images, `gray` or `red/green/blue` otherwise) and returns `PNG_INFO_bKGD`; else 0 and no write (`pngget.c:501-516`).


#### `png_get_cHRM` (`pngget.c:525-556`)

```c
png_uint_32 png_get_cHRM(png_const_structrp png_ptr, png_const_inforp info_ptr, double * white_x, double * white_y, double * red_x, double * red_y, double * green_x, double * green_y, double * blue_x, double * blue_y);
```

public API; declared `png.h:2033`. Guard: `PNG_cHRM_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- If `cHRM` is valid: each non-`NULL` output gets the stored chromaticity as a `double` (`.00001 * fixed`); returns `PNG_INFO_cHRM`; else 0 (`pngget.c:525-556`). All eight outputs may be `NULL`.


#### `png_get_cHRM_XYZ` (`pngget.c:558-593`)

```c
png_uint_32 png_get_cHRM_XYZ(png_const_structrp png_ptr, png_const_inforp info_ptr, double * red_X, double * red_Y, double * red_Z, double * green_X, double * green_Y, double * green_Z, double * blue_X, double * blue_Y, double * blue_Z);
```

public API; declared `png.h:2039`. Guard: same.

- If `cHRM` is valid **and** `png_XYZ_from_xy` succeeds, gives the XYZ of the primaries as doubles and returns `PNG_INFO_cHRM`; returns 0 (outputs untouched) if the chromaticities are degenerate (`pngget.c:558-593`).


#### `png_get_cHRM_XYZ_fixed` (`pngget.c:597-625`)

```c
png_uint_32 png_get_cHRM_XYZ_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, png_fixed_point * int_red_X, png_fixed_point * int_red_Y, png_fixed_point * int_red_Z, png_fixed_point * int_green_X, png_fixed_point * int_green_Y, png_fixed_point * int_green_Z, png_fixed_point * int_blue_X, png_fixed_point * int_blue_Y, png_fixed_point * int_blue_Z);
```

public API; declared `png.h:2050`. Guard: `PNG_cHRM_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- As above, fixed point (x 100000) (`pngget.c:597-625`).


#### `png_get_cHRM_fixed` (`pngget.c:627-651`)

```c
png_uint_32 png_get_cHRM_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, png_fixed_point * int_white_x, png_fixed_point * int_white_y, png_fixed_point * int_red_x, png_fixed_point * int_red_y, png_fixed_point * int_green_x, png_fixed_point * int_green_y, png_fixed_point * int_blue_x, png_fixed_point * int_blue_y);
```

public API; declared `png.h:2044`. Guard: same.

- The stored white, red, green, blue x/y as fixed-point values; `PNG_INFO_cHRM` or 0 (`pngget.c:627-651`).


#### `png_get_gAMA_fixed` (`pngget.c:657-672`)

```c
png_uint_32 png_get_gAMA_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, png_fixed_point * int_file_gamma);
```

public API; declared `png.h:2148`. Guard: `PNG_gAMA_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- `*file_gamma = info_ptr->gamma` (x 100000, the file's gAMA value, i.e. the *encoding* exponent reciprocal: 45455 for sRGB-ish files) if `gAMA` is valid; returns `PNG_INFO_gAMA`; `file_gamma` may be `NULL` (`pngget.c:657-672`).


#### `png_get_gAMA` (`pngget.c:676-693`)

```c
png_uint_32 png_get_gAMA(png_const_structrp png_ptr, png_const_inforp info_ptr, double * file_gamma);
```

public API; declared `png.h:2145`. Guard: `PNG_gAMA_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- The same as a `double` (`.00001 * gamma`) (`pngget.c:676-693`).


#### `png_get_sRGB` (`pngget.c:698-713`)

```c
png_uint_32 png_get_sRGB(png_const_structrp png_ptr, png_const_inforp info_ptr, int * file_srgb_intent);
```

public API; declared `png.h:2298`. Guard: `PNG_sRGB_SUPPORTED`.

- If `sRGB` is valid: `*file_srgb_intent = info_ptr->rendering_intent` (0 perceptual, 1 relative colorimetric, 2 saturation, 3 absolute colorimetric) and returns `PNG_INFO_sRGB` (`pngget.c:698-713`); `file_srgb_intent` may be `NULL`.


#### `png_get_iCCP` (`pngget.c:717-740`)

```c
png_uint_32 png_get_iCCP(png_const_structrp png_ptr, png_inforp info_ptr, png_charpp name, int * compression_type, png_bytepp profile, png_uint_32 * proflen);
```

public API; declared `png.h:2311`. Guard: `PNG_iCCP_SUPPORTED`.

- If `iCCP` is valid and `name`, `profile`, `proflen` are all non-`NULL`: `*name = iccp_name` (NUL-terminated keyword), `*profile = iccp_profile` (the **decompressed** profile), `*proflen =` the first four bytes of the profile read as a big-endian integer (`png_get_uint_32(iccp_profile)`, not `iccp_proflen`; they are equal for a profile accepted by `png_icc_check_header`), `*compression_type = PNG_COMPRESSION_TYPE_BASE` (0) if non-`NULL`; returns `PNG_INFO_iCCP`; else 0 (`pngget.c:717-740`). All pointers are into the info.


#### `png_get_sPLT` (`pngget.c:744-757`)

```c
int png_get_sPLT(png_const_structrp png_ptr, png_inforp info_ptr, png_sPLT_tpp entries);
```

public API; declared `png.h:2325`. Guard: `PNG_sPLT_SUPPORTED`.

- If `spalettes != NULL`: `*spalettes = info_ptr->splt_palettes` and returns the number of suggested palettes (`int`, 0 if none; this one returns the **count**, not a `PNG_INFO_` bit) (`pngget.c:744-757`).


#### `png_get_cICP` (`pngget.c:761-782`)

```c
png_uint_32 png_get_cICP(png_const_structrp png_ptr, png_const_inforp info_ptr, png_bytep colour_primaries, png_bytep transfer_function, png_bytep matrix_coefficients, png_bytep video_full_range_flag);
```

public API; declared `png.h:2089`. Guard: `PNG_cICP_SUPPORTED`.

- If `cICP` is valid and all four outputs are non-`NULL`: stores colour primaries, transfer function, matrix coefficients, full-range flag and returns `PNG_INFO_cICP`; else 0 (**no output may be `NULL`**) (`pngget.c:761-782`).


#### `png_get_cLLI_fixed` (`pngget.c:787-803`)

```c
png_uint_32 png_get_cLLI_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32p maximum_content_light_level_scaled_by_10000, png_uint_32p maximum_frame_average_light_level_scaled_by_10000);
```

public API; declared `png.h:2107`. Guard: `PNG_cLLI_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- If `cLLI` is valid: `*maxCLL`, `*maxFALL` as stored, in units of 0.0001 cd/m² (`png-3.md §11.3.2.8`); `PNG_INFO_cLLI` (`pngget.c:787-803`). Outputs may be `NULL`.


#### `png_get_cLLI` (`pngget.c:807-822`)

```c
png_uint_32 png_get_cLLI(png_const_structrp png_ptr, png_const_inforp info_ptr, double * maximum_content_light_level, double * maximum_frame_average_light_level);
```

public API; declared `png.h:2103`. Guard: `PNG_cLLI_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- As above in cd/m² as `double` (`stored * .0001`) (`pngget.c:807-822`).


#### `png_get_mDCV_fixed` (`pngget.c:828-855`)

```c
png_uint_32 png_get_mDCV_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, png_fixed_point * int_white_x, png_fixed_point * int_white_y, png_fixed_point * int_red_x, png_fixed_point * int_red_y, png_fixed_point * int_green_x, png_fixed_point * int_green_y, png_fixed_point * int_blue_x, png_fixed_point * int_blue_y, png_uint_32p mastering_display_maximum_luminance_scaled_by_10000, png_uint_32p mastering_display_minimum_luminance_scaled_by_10000);
```

public API; declared `png.h:2196`. Guard: `PNG_mDCV_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- If `mDCV` is valid: the eight chromaticities as fixed-point x 100000 (**the stored 0.00002-unit value times 2**, so a value that was halved when set loses its last digit) and `*mastering_maxDL`, `*mastering_minDL` as stored (0.0001 cd/m² units, `png-3.md §11.3.2.7`); `PNG_INFO_mDCV` (`pngget.c:828-855`).


#### `png_get_mDCV` (`pngget.c:859-886`)

```c
png_uint_32 png_get_mDCV(png_const_structrp png_ptr, png_const_inforp info_ptr, double * white_x, double * white_y, double * red_x, double * red_y, double * green_x, double * green_y, double * blue_x, double * blue_y, double * mastering_display_maximum_luminance, double * mastering_display_minimum_luminance);
```

public API; declared `png.h:2182`. Guard: `PNG_mDCV_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- As above as `double`: chromaticities `stored * .00002`, luminances `stored * .0001` (`pngget.c:859-886`).


#### `png_get_eXIf` (`pngget.c:891-899`)

```c
png_uint_32 png_get_eXIf(png_const_structrp png_ptr, png_inforp info_ptr, png_bytep * exif);
```

public API; declared `png.h:2131`. Guard: `PNG_eXIf_SUPPORTED`.

- **Does not work**: always `png_warning` "png_get_eXIf does not work; use png_get_eXIf_1" and returns 0 (`pngget.c:891-899`; `png_ptr` unchecked).


#### `png_get_eXIf_1` (`pngget.c:901-916`)

```c
png_uint_32 png_get_eXIf_1(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32 * num_exif, png_bytep * exif);
```

public API; declared `png.h:2136`. Guard: `PNG_eXIf_SUPPORTED`.

- If `eXIf` is valid and `exif != NULL`: `*num_exif = info_ptr->num_exif` and `*exif = info_ptr->exif` (the raw Exif bytes, owned by the info); returns `PNG_INFO_eXIf` (`pngget.c:901-916`). `num_exif` must be non-`NULL` when the valid bit is set (it is dereferenced unchecked, `pngget.c:910`).


#### `png_get_hIST` (`pngget.c:920-934`)

```c
png_uint_32 png_get_hIST(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_16p * hist);
```

public API; declared `png.h:2163`. Guard: `PNG_hIST_SUPPORTED`.

- If `hIST` is valid and `hist != NULL`: `*hist = info_ptr->hist` (256 `png_uint_16` allocated, `num_palette` meaningful); `PNG_INFO_hIST` (`pngget.c:920-934`).


#### `png_get_IHDR` (`pngget.c:937-979`)

```c
png_uint_32 png_get_IHDR(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32 * width, png_uint_32 * height, int * bit_depth, int * color_type, int * interlace_method, int * compression_method, int * filter_method);
```

public API; declared `png.h:2169`. Guard: none.

- Stores width, height, bit depth, colour type, interlace, compression and filter type in the non-`NULL` outputs and returns 1; returns 0 (writing nothing) for a `NULL` pointer. **Before returning 1 it re-validates the values with `png_check_IHDR`** (`pngget.c:974-977`), so a corrupt `png_info` raises `png_error` "Invalid IHDR data" here (`pngget.c:937-979`).


#### `png_get_oFFs` (`pngget.c:982-999`)

```c
png_uint_32 png_get_oFFs(png_const_structrp png_ptr, png_const_inforp info_ptr, png_int_32 * offset_x, png_int_32 * offset_y, int * unit_type);
```

public API; declared `png.h:2240`. Guard: `PNG_oFFs_SUPPORTED`.

- If `oFFs` is valid and **all three** outputs are non-`NULL`: `*offset_x`, `*offset_y` (`png_int_32`), `*unit_type` (0 pixel, 1 micrometre); `PNG_INFO_oFFs` (`pngget.c:982-999`).


#### `png_get_pCAL` (`pngget.c:1003-1026`)

```c
png_uint_32 png_get_pCAL(png_const_structrp png_ptr, png_inforp info_ptr, png_charp * purpose, png_int_32 * X0, png_int_32 * X1, int * type, int * nparams, png_charp * units, png_charpp * params);
```

public API; declared `png.h:2252`. Guard: `PNG_pCAL_SUPPORTED`.

- If `pCAL` is valid and all seven outputs are non-`NULL`: purpose, `X0`, `X1`, equation type (0..3), `nparams`, units string and the `params` string array (all pointers into the info); `PNG_INFO_pCAL` (`pngget.c:1003-1026`).


#### `png_get_sCAL_fixed` (`pngget.c:1033-1054`)

```c
png_uint_32 png_get_sCAL_fixed(png_const_structrp png_ptr, png_const_inforp info_ptr, int * unit, png_fixed_point * width, png_fixed_point * height);
```

public API; declared `png.h:2393`. Guard: `PNG_sCAL_SUPPORTED`, `PNG_FIXED_POINT_SUPPORTED` and (`PNG_FLOATING_ARITHMETIC_SUPPORTED` or `PNG_FLOATING_POINT_SUPPORTED`).

- If `sCAL` is valid: `*unit` and the width/height strings converted with `atof` and `png_fixed` (so an out-of-range value raises `png_error` "fixed point overflow in sCAL width" / "... sCAL height", `pngget.c:1047-1049`); `PNG_INFO_sCAL`. All three outputs are dereferenced unchecked (`pngget.c:1033-1054`).


#### `png_get_sCAL` (`pngget.c:1058-1074`)

```c
png_uint_32 png_get_sCAL(png_const_structrp png_ptr, png_const_inforp info_ptr, int * unit, double * width, double * height);
```

public API; declared `png.h:2383`. Guard: `PNG_sCAL_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- As above as doubles (`atof` of the stored strings, `pngget.c:1067-1069`); outputs unchecked (`pngget.c:1058-1074`). `atof` is locale-dependent.


#### `png_get_sCAL_s` (`pngget.c:1076-1092`)

```c
png_uint_32 png_get_sCAL_s(png_const_structrp png_ptr, png_const_inforp info_ptr, int * unit, png_charpp swidth, png_charpp sheight);
```

public API; declared `png.h:2397`. Guard: `PNG_sCAL_SUPPORTED`.

- As above but returns the width and height **strings** (`scal_s_width`, `scal_s_height`, pointers into the info) (`pngget.c:1076-1092`); outputs unchecked.


#### `png_get_pHYs` (`pngget.c:1096-1127`)

```c
png_uint_32 png_get_pHYs(png_const_structrp png_ptr, png_const_inforp info_ptr, png_uint_32 * res_x, png_uint_32 * res_y, int * unit_type);
```

public API; declared `png.h:2266`. Guard: `PNG_pHYs_SUPPORTED`.

- Stores `x_pixels_per_unit`, `y_pixels_per_unit`, `phys_unit_type` into the non-`NULL` outputs (unit 0 unknown, 1 metre); returns `PNG_INFO_pHYs` if at least one was stored, else 0 (`pngget.c:1096-1127`).


#### `png_get_PLTE` (`pngget.c:1130-1146`)

```c
png_uint_32 png_get_PLTE(png_const_structrp png_ptr, png_inforp info_ptr, png_colorp * palette, int * num_palette);
```

public API; declared `png.h:2277`. Guard: none.

- If `PLTE` is valid and `palette != NULL`: `*palette = info_ptr->palette` (256 entries allocated, `*num_palette` of them meaningful) and `*num_palette = info_ptr->num_palette` (**`num_palette` must be non-`NULL`**, unchecked, `pngget.c:1140`); returns `PNG_INFO_PLTE` (`pngget.c:1130-1146`).


#### `png_get_sBIT` (`pngget.c:1149-1163`)

```c
png_uint_32 png_get_sBIT(png_const_structrp png_ptr, png_inforp info_ptr, png_color_8p * sig_bit);
```

public API; declared `png.h:2286`. Guard: `PNG_sBIT_SUPPORTED`.

- If `sBIT` is valid and `sig_bit != NULL`: `*sig_bit = &info_ptr->sig_bit`; `PNG_INFO_sBIT` (`pngget.c:1149-1163`).


#### `png_get_text` (`pngget.c:1167-1189`)

```c
int png_get_text(png_const_structrp png_ptr, png_inforp info_ptr, png_textp * text_ptr, int * num_text);
```

public API; declared `png.h:2338`. Guard: `PNG_TEXT_SUPPORTED`.

- If the info holds at least one text entry: `*text_ptr = info_ptr->text`, `*num_text = info_ptr->num_text` (each may be `NULL`) and returns the count; otherwise sets `*num_text = 0` if non-`NULL` and returns 0 (`pngget.c:1167-1189`). Returns a **count**, not a bit; there is no `PNG_INFO_` bit for text. Entries are `png_text` (`compression`, `key`, `text`, `text_length`, `itxt_length`, `lang`, `lang_key`).


#### `png_get_tIME` (`pngget.c:1193-1207`)

```c
png_uint_32 png_get_tIME(png_const_structrp png_ptr, png_inforp info_ptr, png_timep * mod_time);
```

public API; declared `png.h:2357`. Guard: `PNG_tIME_SUPPORTED`.

- If `tIME` is valid and `mod_time != NULL`: `*mod_time = &info_ptr->mod_time`; `PNG_INFO_tIME` (`pngget.c:1193-1207`).


#### `png_get_tRNS` (`pngget.c:1211-1254`)

```c
png_uint_32 png_get_tRNS(png_const_structrp png_ptr, png_inforp info_ptr, png_bytep * trans_alpha, int * num_trans, png_color_16p * trans_color);
```

public API; declared `png.h:2369`. Guard: `PNG_tRNS_SUPPORTED`.

- If `tRNS` is valid (`info_ptr->valid`, not the extra test of `png_get_valid`): for a **palette** image `*trans_alpha = info_ptr->trans_alpha` and `*trans_color` (pointer to `info_ptr->trans_color`, meaningless); for other images `*trans_color` is the pointer to the transparent colour and `*trans_alpha = NULL`; `*num_trans = info_ptr->num_trans` (1 for a colour key). The return is the `PNG_INFO_tRNS` bit iff at least one of the value (`trans_alpha` for palette, `trans_color` otherwise) or `num_trans` was requested, else 0 (`pngget.c:1211-1254`).


#### `png_get_unknown_chunks` (`pngget.c:1258-1269`)

```c
int png_get_unknown_chunks(png_const_structrp png_ptr, png_inforp info_ptr, png_unknown_chunkpp entries);
```

public API; declared `png.h:2542`. Guard: `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`.

- If `unknowns != NULL`: `*unknowns = info_ptr->unknown_chunks` and returns `unknown_chunks_num` (count; 0 if none) (`pngget.c:1258-1269`). Entries: `name[5]`, `data`, `size`, `location`.


#### `png_get_rgb_to_gray_status` (`pngget.c:1273-1277`)

```c
png_byte png_get_rgb_to_gray_status(png_const_structrp png_ptr);
```

public API; declared `png.h:1128`. Guard: `PNG_READ_RGB_TO_GRAY_SUPPORTED`.

- Returns `png_ptr->rgb_to_gray_status` (non-zero once a row had r != g != b while converting); 0 for a `NULL` `png_ptr` (`pngget.c:1273-1277`).


#### `png_get_user_chunk_ptr` (`pngget.c:1281-1285`)

```c
png_voidp png_get_user_chunk_ptr(png_const_structrp png_ptr);
```

public API; declared `png.h:1752`. Guard: `PNG_USER_CHUNKS_SUPPORTED`.

- Returns the pointer given to `png_set_read_user_chunk_fn`; `NULL` for a `NULL` `png_ptr` (`pngget.c:1281-1285`).


#### `png_get_compression_buffer_size` (`pngget.c:1288-1309`)

```c
size_t png_get_compression_buffer_size(png_const_structrp png_ptr);
```

public API; declared `png.h:954`. Guard: none.

- Read struct: `png_ptr->IDAT_read_size` (default 8192) (or `PNG_IDAT_READ_SIZE` without `PNG_SEQUENTIAL_READ_SUPPORTED`); write struct: `png_ptr->zbuffer_size` (default 8192); 0 for a `NULL` `png_ptr` (`pngget.c:1288-1309`).


#### `png_get_user_width_max` (`pngget.c:1314-1318`)

```c
png_uint_32 png_get_user_width_max(png_const_structrp png_ptr);
```

public API; declared `png.h:2602`. Guard: `PNG_SET_USER_LIMITS_SUPPORTED`.

- Returns `png_ptr->user_width_max` (default 1000000); 0 for a `NULL` `png_ptr` (`pngget.c:1314-1318`).


#### `png_get_user_height_max` (`pngget.c:1320-1324`)

```c
png_uint_32 png_get_user_height_max(png_const_structrp png_ptr);
```

public API; declared `png.h:2604`. Guard: same.

- Returns `png_ptr->user_height_max` (default 1000000) (`pngget.c:1320-1324`).


#### `png_get_chunk_cache_max` (`pngget.c:1327-1331`)

```c
png_uint_32 png_get_chunk_cache_max(png_const_structrp png_ptr);
```

public API; declared `png.h:2609`. Guard: same.

- Returns `png_ptr->user_chunk_cache_max` (default 1000; 0 = unlimited) (`pngget.c:1327-1331`).


#### `png_get_chunk_malloc_max` (`pngget.c:1334-1338`)

```c
png_alloc_size_t png_get_chunk_malloc_max(png_const_structrp png_ptr);
```

public API; declared `png.h:2614`. Guard: same.

- Returns `png_ptr->user_chunk_malloc_max` (default 8000000 bytes), a `png_alloc_size_t` (`pngget.c:1334-1338`).


#### `png_get_io_state` (`pngget.c:1343-1347`)

```c
png_uint_32 png_get_io_state(png_const_structrp png_ptr);
```

public API; declared `png.h:2651`. Guard: `PNG_IO_STATE_SUPPORTED`.

- Returns `png_ptr->io_state`, the `PNG_IO_*` flags (`png.h:2663-2671`) saying whether libpng is inside a read or write and at which part of the chunk; meant to be called from inside the application's I/O callback. **No NULL check** (`pngget.c:1343-1347`).


#### `png_get_io_chunk_type` (`pngget.c:1349-1353`)

```c
png_uint_32 png_get_io_chunk_type(png_const_structrp png_ptr);
```

public API; declared `png.h:2659`. Guard: same.

- Returns `png_ptr->chunk_name` (the four chunk-type bytes as a big-endian `png_uint_32`) of the chunk being read or written; **no NULL check** (`pngget.c:1349-1353`).


#### `png_get_palette_max` (`pngget.c:1358-1365`)

```c
int png_get_palette_max(png_const_structp png_ptr, png_const_infop info_ptr);
```

public API; declared `png.h:2862`. Guard: `PNG_CHECK_FOR_INVALID_INDEX_SUPPORTED` and `PNG_GET_PALETTE_MAX_SUPPORTED`.

- Returns `png_ptr->num_palette_max`: -1 if index checking was switched off (`png_set_check_for_invalid_index` with 0), otherwise the largest palette index seen so far (`png_do_check_palette_indexes`); the creation code never sets it, so it starts at 0 and checking is **on by default** (the row code tests `num_palette_max >= 0`, `pngwrite.c:941-943`, `pngrtran.c:5116-5118`); -1 for a `NULL` `png_ptr` or `info_ptr` (`pngget.c:1358-1365`). Takes `png_const_structp` / `png_const_infop` (not `...rp`).


### 6.6 pngset.c: the `png_set_*` setters


#### `png_set_bKGD` (`pngset.c:23-34`)

```c
void png_set_bKGD(png_const_structrp png_ptr, png_inforp info_ptr, png_const_color_16p background);
```

public API; declared `png.h:2027`. Guard: `PNG_bKGD_SUPPORTED`.

- Copies `*background` into `info_ptr->background` and sets `PNG_INFO_bKGD`; no checks (the index/sample ranges are checked by the writer). Does nothing if any pointer is `NULL` (`pngset.c:23-34`).


#### `png_set_cHRM_fixed` (`pngset.c:38-59`)

```c
void png_set_cHRM_fixed(png_const_structrp png_ptr, png_inforp info_ptr, png_fixed_point int_white_x, png_fixed_point int_white_y, png_fixed_point int_red_x, png_fixed_point int_red_y, png_fixed_point int_green_x, png_fixed_point int_green_y, png_fixed_point int_blue_x, png_fixed_point int_blue_y);
```

public API; declared `png.h:2072`. Guard: `PNG_cHRM_SUPPORTED`.

- Stores the eight chromaticities (x 100000) in `info_ptr->cHRM` and sets `PNG_INFO_cHRM`; no validation (`pngset.c:38-59`).


#### `png_set_cHRM_XYZ_fixed` (`pngset.c:61-95`)

```c
void png_set_cHRM_XYZ_fixed(png_const_structrp png_ptr, png_inforp info_ptr, png_fixed_point int_red_X, png_fixed_point int_red_Y, png_fixed_point int_red_Z, png_fixed_point int_green_X, png_fixed_point int_green_Y, png_fixed_point int_green_Z, png_fixed_point int_blue_X, png_fixed_point int_blue_Y, png_fixed_point int_blue_Z);
```

public API; declared `png.h:2078`. Guard: same.

- Converts the nine XYZ values (x 100000) with `png_xy_from_XYZ`; on success stores the result in `info_ptr->cHRM` and sets `PNG_INFO_cHRM`; on failure `png_app_error` "invalid cHRM XYZ" (an error by default) and nothing stored (`pngset.c:61-95`).


#### `png_set_cHRM` (`pngset.c:98-112`)

```c
void png_set_cHRM(png_const_structrp png_ptr, png_inforp info_ptr, double white_x, double white_y, double red_x, double red_y, double green_x, double green_y, double blue_x, double blue_y);
```

public API; declared `png.h:2061`. Guard: `PNG_cHRM_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `png_set_cHRM_fixed` with each value converted by `png_fixed` (error "fixed point overflow in cHRM White X" etc. if out of range) (`pngset.c:98-112`).


#### `png_set_cHRM_XYZ` (`pngset.c:114-129`)

```c
void png_set_cHRM_XYZ(png_const_structrp png_ptr, png_inforp info_ptr, double red_X, double red_Y, double red_Z, double green_X, double green_Y, double green_Z, double blue_X, double blue_Y, double blue_Z);
```

public API; declared `png.h:2067`. Guard: same.

- `png_set_cHRM_XYZ_fixed` with `png_fixed` conversions (messages "cHRM Red X" ... "cHRM Blue Z") (`pngset.c:114-129`).


#### `png_set_cICP` (`pngset.c:135-157`)

```c
void png_set_cICP(png_const_structrp png_ptr, png_inforp info_ptr, png_byte colour_primaries, png_byte transfer_function, png_byte matrix_coefficients, png_byte video_full_range_flag);
```

public API; declared `png.h:2096`. Guard: `PNG_cICP_SUPPORTED`.

- Stores the four bytes and sets `PNG_INFO_cICP`, **except** that when `matrix_coefficients != 0` it only issues `png_warning` "Invalid cICP matrix coefficients" and returns: in that case the four fields **are** already overwritten (`pngset.c:145-152`) but the valid bit is not set (`pngset.c:135-157`). The standard requires 0 (`png-3.md §11.3.2.6`).


#### `png_set_cLLI_fixed` (`pngset.c:161-190`)

```c
void png_set_cLLI_fixed(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_32 maximum_content_light_level_scaled_by_10000, png_uint_32 maximum_frame_average_light_level_scaled_by_10000);
```

public API; declared `png.h:2121`. Guard: `PNG_cLLI_SUPPORTED`.

- Stores `maxCLL`, `maxFALL` (0.0001 cd/m² units) and sets `PNG_INFO_cLLI`; if either exceeds 0x7FFFFFFF: `png_chunk_report("cLLI light level exceeds PNG limit", PNG_CHUNK_WRITE_ERROR)` (write struct: `png_app_error`; read struct: chunk warning) and nothing is stored (`pngset.c:161-190`).


#### `png_set_cLLI` (`pngset.c:193-200`)

```c
void png_set_cLLI(png_const_structrp png_ptr, png_inforp info_ptr, double maximum_content_light_level, double maximum_frame_average_light_level);
```

public API; declared `png.h:2117`. Guard: `PNG_cLLI_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `png_set_cLLI_fixed` with `png_fixed_ITU` conversions (`png_error` "fixed point overflow in png_set_cLLI(maxCLL)" / "png_set_cLLI(maxFALL)") (`pngset.c:193-200`).


#### `png_set_mDCV_fixed` (`pngset.c:224-293`)

```c
void png_set_mDCV_fixed(png_const_structrp png_ptr, png_inforp info_ptr, png_fixed_point int_white_x, png_fixed_point int_white_y, png_fixed_point int_red_x, png_fixed_point int_red_y, png_fixed_point int_green_x, png_fixed_point int_green_y, png_fixed_point int_blue_x, png_fixed_point int_blue_y, png_uint_32 mastering_display_maximum_luminance_scaled_by_10000, png_uint_32 mastering_display_minimum_luminance_scaled_by_10000);
```

public API; declared `png.h:2223`. Guard: `PNG_mDCV_SUPPORTED`.

- Stores the eight chromaticities (given x 100000, kept as `png_uint_16` of 0.00002: `value / 2`) and the two luminances and sets `PNG_INFO_mDCV`. A chromaticity whose half is outside 0..65535: `png_chunk_report("mDCV chromaticities outside representable range", PNG_CHUNK_WRITE_ERROR)`; a luminance above 0x7FFFFFFF: "mDCV display light level exceeds PNG limit"; either way nothing is stored (`pngset.c:205-293`).


#### `png_set_mDCV` (`pngset.c:296-313`)

```c
void png_set_mDCV(png_const_structrp png_ptr, png_inforp info_ptr, double white_x, double white_y, double red_x, double red_y, double green_x, double green_y, double blue_x, double blue_y, double mastering_display_maximum_luminance, double mastering_display_minimum_luminance);
```

public API; declared `png.h:2210`. Guard: `PNG_mDCV_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `png_set_mDCV_fixed` with `png_fixed` (chromaticities) and `png_fixed_ITU` (luminances) conversions; messages "png_set_mDCV(white(x))" etc. (`pngset.c:296-313`).


#### `png_set_eXIf` (`pngset.c:318-325`)

```c
void png_set_eXIf(png_const_structrp png_ptr, png_inforp info_ptr, png_bytep exif);
```

public API; declared `png.h:2133`. Guard: `PNG_eXIf_SUPPORTED`.

- **Does not work**: only `png_warning` "png_set_eXIf does not work; use png_set_eXIf_1" (`pngset.c:318-325`).


#### `png_set_eXIf_1` (`pngset.c:327-356`)

```c
void png_set_eXIf_1(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_32 num_exif, png_bytep exif);
```

public API; declared `png.h:2139`. Guard: same.

- Copies `num_exif` bytes of `exif` into a new buffer (`png_malloc_warn`), frees any previous (`png_free_data(PNG_FREE_EXIF)`), sets `num_exif`, `exif`, `PNG_FREE_EXIF` and `PNG_INFO_eXIf`. Does nothing if a pointer is `NULL`, `exif == NULL`, or the writer already wrote the eXIf chunk (`PNG_WROTE_eXIf`); on allocation failure a warning "Insufficient memory for eXIf chunk data" and nothing is stored (`pngset.c:327-356`). `exif` is not checked for the `II`/`MM` header (the writer does).


#### `png_set_gAMA_fixed` (`pngset.c:360-371`)

```c
void png_set_gAMA_fixed(png_const_structrp png_ptr, png_inforp info_ptr, png_fixed_point int_file_gamma);
```

public API; declared `png.h:2157`. Guard: `PNG_gAMA_SUPPORTED`.

- Stores `info_ptr->gamma = file_gamma` (x 100000) and sets `PNG_INFO_gAMA`; no validation (`pngset.c:360-371`).


#### `png_set_gAMA` (`pngset.c:374-379`)

```c
void png_set_gAMA(png_const_structrp png_ptr, png_inforp info_ptr, double file_gamma);
```

public API; declared `png.h:2154`. Guard: `PNG_gAMA_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- `png_set_gAMA_fixed` with `png_fixed(file_gamma, "png_set_gAMA")` (error "fixed point overflow in png_set_gAMA") (`pngset.c:374-379`).


#### `png_set_hIST` (`pngset.c:384-431`)

```c
void png_set_hIST(png_const_structrp png_ptr, png_inforp info_ptr, png_const_uint_16p hist);
```

public API; declared `png.h:2165`. Guard: `PNG_hIST_SUPPORTED`.

- Needs `info_ptr->num_palette` in 1..256 (so call `png_set_PLTE` first): otherwise `png_warning` "Invalid palette size, hIST allocation skipped" and nothing happens (`pngset.c:396-402`). Copies `num_palette` entries of `hist` (through a stack copy so `hist` may alias the info's own) into a 256-entry buffer (`png_malloc_warn`; failure: warning "Insufficient memory for hIST chunk data"), frees the previous histogram, sets `PNG_FREE_HIST` and `PNG_INFO_hIST` (`pngset.c:384-431`). The unused entries of the 256-entry buffer are **uninitialised** (only `num_palette` are copied).


#### `png_set_IHDR` (`pngset.c:434-472`)

```c
void png_set_IHDR(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_32 width, png_uint_32 height, int bit_depth, int color_type, int interlace_method, int compression_method, int filter_method);
```

public API; declared `png.h:2175`. Guard: none.

- Stores the seven header fields in `info_ptr` (`bit_depth`, `color_type`, `compression_type`, `filter_type`, `interlace_type` truncated to `png_byte`), **validates them with `png_check_IHDR`** (warnings, then `png_error` "Invalid IHDR data", section 1 of `png_check_IHDR`), then computes `channels` (palette 1, colour 3, grey 1, +1 for alpha), `pixel_depth = channels * bit_depth` and `rowbytes = PNG_ROWBYTES(pixel_depth, width)` (`pngset.c:434-472`). Note the fields are stored *before* the check, so a failing call leaves the invalid values in the info. Sets no `valid` bit; the writer's `png_ptr->bit_depth` etc. are set later by `png_write_info`.


#### `png_set_oFFs` (`pngset.c:475-488`)

```c
void png_set_oFFs(png_const_structrp png_ptr, png_inforp info_ptr, png_int_32 offset_x, png_int_32 offset_y, int unit_type);
```

public API; declared `png.h:2246`. Guard: `PNG_oFFs_SUPPORTED`.

- Stores `x_offset`, `y_offset`, `offset_unit_type = (png_byte) unit_type` and sets `PNG_INFO_oFFs`; no range check on `unit_type` (0 pixel, 1 micrometre) (`pngset.c:475-488`).


#### `png_set_pCAL` (`pngset.c:492-604`)

```c
void png_set_pCAL(png_const_structrp png_ptr, png_inforp info_ptr, png_const_charp purpose, png_int_32 X0, png_int_32 X1, int type, int nparams, png_const_charp units, png_charpp params);
```

public API; declared `png.h:2259`. Guard: `PNG_pCAL_SUPPORTED`.

- Copies the purpose and units strings and the `nparams` parameter strings (all NUL-terminated, `png_malloc_warn`). Does nothing for a `NULL` pointer, `purpose`, `units`, or `params` when `nparams > 0`. Reports with `png_chunk_report(..., PNG_CHUNK_WRITE_ERROR)` and stores nothing: `type` outside 0..3 "Invalid pCAL equation type"; `nparams` outside 0..255 "Invalid pCAL parameter count"; a parameter that is `NULL` or not a valid fp string (`png_check_fp_string`) "Invalid format for pCAL parameter"; the purpose copy failing "Insufficient memory for pCAL purpose". Later allocation failures only `png_warning` ("Insufficient memory for pCAL units", "... params", "... parameter") and **leave a partly filled info**: `PNG_FREE_PCAL` set but `PNG_INFO_pCAL` not (`pngset.c:492-604`). `X0`, `X1` are stored unchecked. Calling it twice without `png_free_data(PNG_FREE_PCAL)` leaks the first set.


#### `png_set_sCAL_s` (`pngset.c:608-671`)

```c
void png_set_sCAL_s(png_const_structrp png_ptr, png_inforp info_ptr, int unit, png_const_charp swidth, png_const_charp sheight);
```

public API; declared `png.h:2407`. Guard: `PNG_sCAL_SUPPORTED`.

- Copies the width and height strings. `png_error`s (never `png_chunk_report`): `unit` not 1 or 2 "Invalid sCAL unit"; `swidth` NULL, empty, starting with `-`, or not a valid fp string "Invalid sCAL width"; the same for height "Invalid sCAL height". Allocation failure: `png_warning` "Memory allocation failed while processing sCAL" and nothing valid stored. On success sets `scal_unit`, both strings, `PNG_FREE_SCAL`, `PNG_INFO_sCAL` (`pngset.c:608-671`). Zero is accepted (no positivity check here). It does not free a previous sCAL: a second call without `png_free_data(PNG_FREE_SCAL)` leaks the first strings.


#### `png_set_sCAL` (`pngset.c:674-700`)

```c
void png_set_sCAL(png_const_structrp png_ptr, png_inforp info_ptr, int unit, double width, double height);
```

public API; declared `png.h:2401`. Guard: `PNG_sCAL_SUPPORTED` and `PNG_FLOATING_POINT_SUPPORTED`.

- If `width <= 0` or `height <= 0`: `png_warning` "Invalid sCAL width ignored" / "Invalid sCAL height ignored" and nothing stored. Otherwise formats both with `png_ascii_from_fp(..., PNG_sCAL_PRECISION)` (5 digits) and calls `png_set_sCAL_s` (so its errors apply) (`pngset.c:674-701`).


#### `png_set_sCAL_fixed` (`pngset.c:704-728`)

```c
void png_set_sCAL_fixed(png_const_structrp png_ptr, png_inforp info_ptr, int unit, png_fixed_point width, png_fixed_point height);
```

public API; declared `png.h:2404`. Guard: `PNG_sCAL_SUPPORTED` and `PNG_FIXED_POINT_SUPPORTED`.

- As above with `png_ascii_from_fixed` (`pngset.c:704-729`).


#### `png_set_pHYs` (`pngset.c:733-746`)

```c
void png_set_pHYs(png_const_structrp png_ptr, png_inforp info_ptr, png_uint_32 res_x, png_uint_32 res_y, int unit_type);
```

public API; declared `png.h:2272`. Guard: `PNG_pHYs_SUPPORTED`.

- Stores `x_pixels_per_unit`, `y_pixels_per_unit`, `phys_unit_type = (png_byte) unit_type`, sets `PNG_INFO_pHYs`; no range check on the unit (0 unknown, 1 metre) (`pngset.c:733-746`).


#### `png_set_PLTE` (`pngset.c:749-831`)

```c
void png_set_PLTE(png_structrp png_ptr, png_inforp info_ptr, png_const_colorp palette, int num_palette);
```

public API; declared `png.h:2281`. Guard: none.

- `png_ptr` is non-const. Valid `num_palette`: 1..`(1 << bit_depth)` when `info_ptr->color_type` is palette (the info's colour type must be set first), 1..256 otherwise; 0 is accepted only if `PNG_FLAG_MNG_EMPTY_PLTE` is permitted (`png_permit_mng_features`). Out of range: `png_error` "Invalid palette length" for a palette image, else `png_warning` "Invalid palette length" and return (`pngset.c:761-775`). `palette == NULL` with `num_palette > 0`, or `num_palette == 0` without MNG: `png_error` "Invalid palette" (`pngset.c:777-784`). Then copies through a stack buffer (the argument may alias the info's palette), frees the previous palette (`png_free_data(PNG_FREE_PLTE)` and `png_ptr->palette`), allocates **two** zeroed 256-entry (768-byte) buffers with `png_calloc`, one for the info and one for `png_ptr->palette` (the reader's transforms use that), stores `num_palette` in both (`png_uint_16`), sets `PNG_FREE_PLTE` and `PNG_INFO_PLTE` (`pngset.c:749-831`). The standard limits entries to 2^bit_depth for indexed colour (`png-3.md §11.2.2`).


#### `png_set_sBIT` (`pngset.c:834-845`)

```c
void png_set_sBIT(png_const_structrp png_ptr, png_inforp info_ptr, png_const_color_8p sig_bit);
```

public API; declared `png.h:2292`. Guard: `PNG_sBIT_SUPPORTED`.

- Copies `*sig_bit` to `info_ptr->sig_bit`, sets `PNG_INFO_sBIT`; no check against the bit depth (`pngset.c:834-845`).


#### `png_set_sRGB` (`pngset.c:849-859`)

```c
void png_set_sRGB(png_const_structrp png_ptr, png_inforp info_ptr, int srgb_intent);
```

public API; declared `png.h:2304`. Guard: `PNG_sRGB_SUPPORTED`.

- Stores `info_ptr->rendering_intent = srgb_intent`, sets `PNG_INFO_sRGB`; the intent is **not** range-checked (valid 0..3; `PNG_sRGB_INTENT_LAST` is 4) (`pngset.c:849-859`).


#### `png_set_sRGB_gAMA_and_cHRM` (`pngset.c:861-884`)

```c
void png_set_sRGB_gAMA_and_cHRM(png_const_structrp png_ptr, png_inforp info_ptr, int srgb_intent);
```

public API; declared `png.h:2306`. Guard: same.

- `png_set_sRGB` plus, when those chunks are supported, `png_set_gAMA_fixed(PNG_GAMMA_sRGB_INVERSE)` (45455) and `png_set_cHRM_fixed` with white (31270, 32900), red (64000, 33000), green (30000, 60000), blue (15000, 6000) (`pngset.c:861-884`).


#### `png_set_iCCP` (`pngset.c:889-938`)

```c
void png_set_iCCP(png_const_structrp png_ptr, png_inforp info_ptr, png_const_charp name, int compression_type, png_const_bytep profile, png_uint_32 proflen);
```

public API; declared `png.h:2318`. Guard: `PNG_iCCP_SUPPORTED`.

- Does nothing if any of `png_ptr`, `info_ptr`, `name`, `profile` is `NULL`. `compression_type != PNG_COMPRESSION_TYPE_BASE` (0): `png_app_error` "Invalid iCCP compression method" (an error by default; with `png_set_benign_errors(png_ptr, 1)` the call continues). Copies `name` and the `proflen`-byte profile (`png_malloc_warn`; failure: `png_benign_error` "Insufficient memory to process iCCP chunk" / "... iCCP profile" and return), frees the previous profile (`PNG_FREE_ICCP`), stores `iccp_proflen`, `iccp_name`, `iccp_profile`, sets `PNG_FREE_ICCP` and `PNG_INFO_iCCP` (`pngset.c:889-938`). The profile is not inspected here (the writer checks its header). `compression_type` is not stored.


#### `png_set_text` (`pngset.c:942-951`)

```c
void png_set_text(png_const_structrp png_ptr, png_inforp info_ptr, png_const_textp text_ptr, int num_text);
```

public API; declared `png.h:2351`. Guard: `PNG_TEXT_SUPPORTED`.

- Calls `png_set_text_2`; if that returns non-zero (out of memory or too many text chunks), `png_error` "Insufficient memory to store text" (`pngset.c:942-951`).


#### `png_set_text_2` (`pngset.c:953-1151`)

```c
int png_set_text_2(png_const_structrp png_ptr, png_inforp info_ptr, png_const_textp text_ptr, int num_text);
```

exported internal (not part of the public API); declared `pngpriv.h:1416`. Guard: `PNG_TEXT_SUPPORTED`.

- Not part of the public API. Appends `num_text` entries to `info_ptr->text`; returns 0 on success and 1 on failure; no-op (returns 0) for `NULL` pointers or `num_text <= 0`. The array grows to `old + num_text` rounded up to a multiple of 8 (`pngset.c:971-995`); failure there: `png_chunk_report("too many text chunks", PNG_CHUNK_WRITE_ERROR)` and return 1. Per entry: `key == NULL` skipped silently; `compression` outside `PNG_TEXT_COMPRESSION_NONE` (-1) .. `PNG_ITXT_COMPRESSION_zTXt` (2) `png_chunk_report("text compression mode is out of range", ...)` and the entry is skipped; `compression <= 0` is tEXt/zTXt (no language), `> 0` iTXt (lang and lang_key copied, `NULL` meaning empty); an empty or `NULL` text resets `compression` to `PNG_TEXT_COMPRESSION_NONE` (-1) for tEXt/zTXt or `PNG_ITXT_COMPRESSION_NONE` (1) for iTXt; the key, language, language key and text are copied into one `png_malloc_base` block (`key_len + text_length + lang_len + lang_key_len + 4` bytes; failure: "text chunk: out of memory" and return 1) and each NUL-terminated; for iTXt `text_length = 0`, `itxt_length = length`, else `text_length = length`, `itxt_length = 0` (`pngset.c:1019-1146`). The keyword is **not** validated here. `PNG_FREE_TEXT` set. Does not set any `valid` bit.


#### `png_set_tIME` (`pngset.c:1155-1177`)

```c
void png_set_tIME(png_const_structrp png_ptr, png_inforp info_ptr, png_const_timep mod_time);
```

public API; declared `png.h:2363`. Guard: `PNG_tIME_SUPPORTED`.

- Does nothing if a pointer is `NULL` or the writer already wrote tIME (`PNG_WROTE_tIME`). Invalid time (month not 1..12, day not 1..31, hour > 23, minute > 59, second > 60; the year is not checked): `png_warning` "Ignoring invalid time value", not stored. Else copies `*mod_time`, sets `PNG_INFO_tIME` (`pngset.c:1155-1177`). Ranges as `png-3.md §11.3.5.1`.


#### `png_set_tRNS` (`pngset.c:1181-1271`)

```c
void png_set_tRNS(png_structrp png_ptr, png_inforp info_ptr, png_const_bytep trans_alpha, int num_trans, png_const_color_16p trans_color);
```

public API; declared `png.h:2376`. Guard: `PNG_tRNS_SUPPORTED`.

- `png_ptr` is non-const. If `trans_alpha != NULL`: copies it (through a stack buffer) after freeing the old one (`PNG_FREE_TRNS`), but **only if `0 < num_trans <= 256`**: then allocates two 256-byte buffers (info's and `png_ptr->trans_alpha`, all filled with 0xff first, `png_malloc`: error "Out of memory"), sets `PNG_FREE_TRNS` and `PNG_INFO_tRNS`; outside that range it stores nothing for the alpha array and frees `png_ptr->trans_alpha` (`pngset.c:1191-1238`). If `trans_color != NULL`: `png_warning` "tRNS chunk has out-of-range samples for bit_depth" if a grey or RGB sample exceeds `2^bit_depth - 1` (stored anyway), stores `*trans_color`, and if `num_trans == 0` treats it as 1 (`pngset.c:1240-1262`). Finally `info_ptr->num_trans = (png_uint_16) num_trans` (**not clamped**, so a `num_trans` > 256 with `trans_alpha` is recorded with no data) and, if non-zero, sets `PNG_FREE_TRNS` and `PNG_INFO_tRNS` (`pngset.c:1264-1270`). The colour type is not checked. It does not set `png_ptr->num_trans`.


#### `png_set_sPLT` (`pngset.c:1275-1380`)

```c
void png_set_sPLT(png_const_structrp png_ptr, png_inforp info_ptr, png_const_sPLT_tp entries, int nentries);
```

public API; declared `png.h:2331`. Guard: `PNG_sPLT_SUPPORTED`.

- Appends `nentries` suggested palettes (each a `png_sPLT_t`: `name`, `depth`, `entries`, `nentries`) to the info, deep-copying names and entries (`png_malloc_base`, `png_malloc_array`), and sets `PNG_FREE_SPLT`, `PNG_INFO_sPLT`. `NULL` pointers or `nentries <= 0`: nothing. Array growth failure: `png_chunk_report("too many sPLT chunks", PNG_CHUNK_WRITE_ERROR)`. A palette with a `NULL` name or `entries`: `png_app_error` "png_set_sPLT: invalid sPLT" (an error by default). An allocation failure for a later palette stops the loop and ends with `png_chunk_report("sPLT out of memory", ...)` (`pngset.c:1275-1380`). **Quirk (code vs its comment):** the `continue` for an invalid palette (`pngset.c:1329`) skips `++entries` as well as `++np` (`pngset.c:1371-1372`), so when `png_app_error` returns (benign errors on) the same invalid palette is examined again on every remaining iteration and the palettes after it are never stored. The `depth` is not checked (8 or 16 in the standard, `png-3.md §11.3.4.4`).


#### `png_set_unknown_chunks` (`pngset.c:1421-1524`)

```c
void png_set_unknown_chunks(png_const_structrp png_ptr, png_inforp info_ptr, png_const_unknown_chunkp unknowns, int num_unknowns);
```

public API; declared `png.h:2526`. Guard: `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`.

- Appends `num_unknowns` chunks (`png_unknown_chunk`: `name[5]`, `data`, `size`, `location`) to the info, copying the data; sets `PNG_FREE_UNKN`. `NULL` pointers or `num_unknowns <= 0`: nothing. If the direction is compiled out: `png_app_error` "no unknown chunk support on read/write". Array growth failure: `png_chunk_report("too many unknown chunks", ...)`; data allocation failure: "unknown chunk: out of memory" and that chunk is dropped (`pngset.c:1421-1524`). The 4-byte name is copied and a NUL appended; `location` goes through `check_location` (`pngset.c:1384-1419`): reduced to its top-most set bit among `PNG_HAVE_IHDR` (1), `PNG_HAVE_PLTE` (2), `PNG_AFTER_IDAT` (8); 0 on a write struct: `png_app_warning` "png_set_unknown_chunks now expects a valid location" and `png_ptr->mode`'s bits are used; 0 on a read struct or still 0: `png_error` "invalid location in png_set_unknown_chunks".


#### `png_set_unknown_chunk_location` (`pngset.c:1526-1552`)

```c
void png_set_unknown_chunk_location(png_const_structrp png_ptr, png_inforp info_ptr, int chunk, int location);
```

public API; declared `png.h:2538`. Guard: same.

- Sets the location of unknown chunk number `chunk` (0 <= chunk < `unknown_chunks_num`, else silently nothing). A `location` without any of the three bits: `png_app_error` "invalid unknown chunk location"; if it continues, `PNG_HAVE_IDAT` (0x04) maps to `PNG_AFTER_IDAT`, anything else to `PNG_HAVE_IHDR`; the result goes through `check_location` (`pngset.c:1526-1552`).


#### `png_permit_mng_features` (`pngset.c:1556-1567`)

```c
png_uint_32 png_permit_mng_features(png_structrp png_ptr, png_uint_32 mng_features_permitted);
```

public API; declared `png.h:2578`. Guard: `PNG_MNG_FEATURES_SUPPORTED`.

- Sets `png_ptr->mng_features_permitted = mng_features & PNG_ALL_MNG_FEATURES` (0x05: `PNG_FLAG_MNG_EMPTY_PLTE` 1 and `PNG_FLAG_MNG_FILTER_64` 4) and returns it; 0 for a `NULL` `png_ptr` (`pngset.c:1556-1567`). Allows an empty PLTE in `png_set_PLTE` and MNG filter 64 in `png_check_IHDR`, which `png_check_IHDR` still warns about for PNG datastreams.


#### `png_set_keep_unknown_chunks` (`pngset.c:1599-1757`)

```c
void png_set_keep_unknown_chunks(png_structrp png_ptr, int keep, png_const_bytep chunk_list, int num_chunks);
```

public API; declared `png.h:2512`. Guard: `PNG_HANDLE_AS_UNKNOWN_SUPPORTED`.

- Sets how unknown chunks are handled, globally or per chunk name (read: whether they are stored or discarded; write: whether `png_set_unknown_chunks` chunks are written). `keep` is `PNG_HANDLE_CHUNK_AS_DEFAULT` 0, `PNG_HANDLE_CHUNK_NEVER` 1, `PNG_HANDLE_CHUNK_IF_SAFE` 2 or `PNG_HANDLE_CHUNK_ALWAYS` 3 (`png.h:2583-2587`); any other value: `png_app_error` "png_set_keep_unknown_chunks: invalid keep" and return (`pngset.c:1609-1613`). `num_chunks_in <= 0` also stores `keep` as the global default `png_ptr->unknown_default` (`pngset.c:1616-1619`); 0 stops there; a negative count then applies `keep` to a built-in list of 21 chunks libpng knows (bKGD cHRM cICP cLLI eXIf gAMA hIST iCCP iTXt mDCV oFFs pCAL pHYs sBIT sCAL sPLT sTER sRGB tEXt tIME zTXt, `pngset.c:1630-1652`; IHDR, PLTE, tRNS, IDAT, IEND stay with libpng) and ignores `chunk_list`. `num_chunks_in > 0`: `chunk_list` is `num_chunks_in` records of **5 bytes** (4 name bytes and one more, conventionally NUL; only the 4 are used: `chunk_list + 5*i`, `pngset.c:1716-1719`); `NULL` is `png_app_error` "png_set_keep_unknown_chunks: no chunk list"; more than `UINT_MAX/5` records in all is `png_app_error` "png_set_keep_unknown_chunks: too many chunks". Effect: one record per name in `png_ptr->chunk_list` (5-byte records, `num_chunk_list` of them) is added or updated; a record whose keep is 0 is removed; the list is reallocated with `png_malloc` (error "Out of memory") and the old one freed (`pngset.c:1599-1757`). `png_handle_as_unknown` and `png_chunk_unknown_handling` read the list. The global default for the *progressive* and sequential readers is applied in `read.md`.


#### `png_set_read_user_chunk_fn` (`pngset.c:1761-1772`)

```c
void png_set_read_user_chunk_fn(png_structrp png_ptr, png_voidp user_chunk_ptr, png_user_chunk_ptr read_user_chunk_fn);
```

public API; declared `png.h:1746`. Guard: `PNG_READ_USER_CHUNKS_SUPPORTED`.

- Stores `read_user_chunk_fn` and `user_chunk_ptr` for the reader's callback (`png_user_chunk_ptr`: `int (*)(png_structp, png_unknown_chunkp)`; returns <0 error, 0 not handled, >0 handled: see `read.md`) (`pngset.c:1761-1772`). NULL rule.


#### `png_set_rows` (`pngset.c:1776-1793`)

```c
void png_set_rows(png_const_structrp png_ptr, png_inforp info_ptr, png_bytepp row_pointers);
```

public API; declared `png.h:1951`. Guard: `PNG_INFO_IMAGE_SUPPORTED`.

- Stores `row_pointers` (the array and the rows stay the application's; **no `free_me` bit is set**) in `info_ptr->row_pointers`; if a *different* array was stored, frees it first with `png_free_data(PNG_FREE_ROWS)` (no-op unless libpng owned it). A non-`NULL` argument sets `PNG_INFO_IDAT` (`pngset.c:1776-1793`). The array must hold `height` pointers to `rowbytes` bytes.


#### `png_set_compression_buffer_size` (`pngset.c:1796-1856`)

```c
void png_set_compression_buffer_size(png_structrp png_ptr, size_t size);
```

public API; declared `png.h:957`. Guard: none (read branch `PNG_SEQUENTIAL_READ_SUPPORTED`, write branch `PNG_WRITE_SUPPORTED`).

- `size` 0 or above `PNG_UINT_31_MAX`: `png_error` "invalid compression buffer size". Read struct: sets `IDAT_read_size` (`pngset.c:1807-1812`). Write struct: if the compressor is in use (`png_ptr->zowner != 0`) `png_warning` "Compression buffer size cannot be changed because it is in use" and nothing; above `ZLIB_IO_MAX` (`uInt` max) it is clamped with a warning; below 6 "Compression buffer size cannot be reduced below 6" and nothing; if the size differs, the buffer list is freed and `zbuffer_size` set (`pngset.c:1815-1855`). NULL rule (`pngset.c:1796-1856`).


#### `png_set_invalid` (`pngset.c:1858-1863`)

```c
void png_set_invalid(png_const_structrp png_ptr, png_inforp info_ptr, int mask);
```

public API; declared `png.h:2551`. Guard: none.

- Clears the bits of `mask` in `info_ptr->valid` (`info_ptr->valid &= ~mask`), e.g. to stop a chunk being written; the data stays and is still freed. `mask` is an `int` of `PNG_INFO_*` bits. NULL rule (`pngset.c:1858-1863`).


#### `png_set_user_limits` (`pngset.c:1868-1883`)

```c
void png_set_user_limits(png_structrp png_ptr, png_uint_32 user_width_max, png_uint_32 user_height_max);
```

public API; declared `png.h:2599`. Guard: `PNG_SET_USER_LIMITS_SUPPORTED`.

- Sets `user_width_max` and `user_height_max` (default 1000000 each); checked by `png_check_IHDR` (section 3). `png_uint_32`, so up to 2^32-1; values above `PNG_UINT_31_MAX` do not raise the 2^31-1 cap, which is checked separately. NULL rule on `png_ptr` (`pngset.c:1868-1883`).


#### `png_set_chunk_cache_max` (`pngset.c:1886-1893`)

```c
void png_set_chunk_cache_max(png_structrp png_ptr, png_uint_32 user_chunk_cache_max);
```

public API; declared `png.h:2607`. Guard: same.

- Sets `user_chunk_cache_max` (0 = no limit); section 3. NULL rule (`pngset.c:1886-1893`).


#### `png_set_chunk_malloc_max` (`pngset.c:1896-1920`)

```c
void png_set_chunk_malloc_max(png_structrp png_ptr, png_alloc_size_t user_chunk_cache_max);
```

public API; declared `png.h:2612`. Guard: same.

- Sets `user_chunk_malloc_max`; **0 means unlimited** and is stored as `PNG_SIZE_MAX` (`pngset.c:1909-1914`); section 3 (`pngset.c:1896-1920`). NULL rule.


#### `png_set_benign_errors` (`pngset.c:1925-1943`)

```c
void png_set_benign_errors(png_structrp png_ptr, int allowed);
```

public API; declared `png.h:1909`. Guard: `PNG_BENIGN_ERRORS_SUPPORTED`.

- `allowed != 0`: sets `PNG_FLAG_BENIGN_ERRORS_WARN | PNG_FLAG_APP_WARNINGS_WARN | PNG_FLAG_APP_ERRORS_WARN`; `allowed == 0`: clears all three (`pngset.c:1936-1942`). So `1` makes benign errors **and application errors and warnings** into warnings; `0` makes all of them errors (including the application warnings that are warnings by default). **No NULL check** (`png_ptr` dereferenced, `pngset.c:1925-1943`). Section 2.


#### `png_set_check_for_invalid_index` (`pngset.c:1955-1965`)

```c
void png_set_check_for_invalid_index(png_structrp png_ptr, int allowed);
```

public API; declared `png.h:2859`. Guard: `PNG_CHECK_FOR_INVALID_INDEX_SUPPORTED`.

- `allowed > 0`: `png_ptr->num_palette_max = 0` (turn on tracking of the largest palette index); otherwise -1 (off). **No NULL check** (`pngset.c:1955-1965`). Read with `png_get_palette_max`. Since the zeroed `png_struct` starts with `num_palette_max == 0`, tracking is on until this is called with 0 or less (`pngwrite.c:941-943`, `pngrtran.c:5116-5118`); the call also resets the maximum seen so far.


#### `png_check_keyword` (`pngset.c:1980-2055`)

```c
png_uint_32 png_check_keyword(png_structrp png_ptr, png_const_charp key, png_bytep new_key);
```

exported internal (not part of the public API); declared `pngpriv.h:2393`. Guard: `PNG_TEXT_SUPPORTED`, `PNG_pCAL_SUPPORTED`, `PNG_iCCP_SUPPORTED` or `PNG_sPLT_SUPPORTED`.

- Not part of the public API. Normalises a keyword per `png-3.md §11.3.3.1` into `new_key` (**80 bytes**): keeps characters 33..126 and 161..255, turns runs of space or any other character into **one** space, drops leading spaces, trims one trailing space, at most 79 characters (`pngset.c:1998-2031`). Returns the length (0 if `key` is `NULL`, empty after cleaning, or all invalid: the caller must then `png_error`); `new_key` is NUL-terminated (`*new_key = 0` for a `NULL` key too). Warnings (not errors): "keyword truncated" if more than 79 characters were given; else, if a bad character was replaced or dropped, `keyword "<key>": bad character '0x<hh>'` (`png_formatted_warning`, `pngset.c:2038-2048`; a trailing space counts as bad character 0x20). Reads `png_ptr` only to warn.


## 7. Where the code disagrees with `png.h`, the manual or its own comments

The code wins; each item is also stated in the entry it belongs to.

1. **`PNG_CRC_WARN_USE` on ancillary chunks**: `png.h:1504` says "warn/use data" for ancillary chunks;
   `png_crc_finish` warns "CRC error" and still returns 1 (`pngrutil.c:344-352`), and the handlers
   I checked then discard the chunk (section 5). Only `PNG_CRC_QUIET_USE` skips the CRC check
   (`pngrutil.c:272-276`).
2. **`png_reset_crc`**: the comment at `png.c:136-138` says the CRC is reset to "32 bits of 1's"; the
   code stores `crc32(0, Z_NULL, 0)` (`png.c:143`).
3. **`png_set_benign_errors`**: the manual (`libpng-manual.txt:4307-4317`) describes only benign
   errors; the function also switches `PNG_FLAG_APP_WARNINGS_WARN` and `PNG_FLAG_APP_ERRORS_WARN`
   (`pngset.c:1936-1942`). Both structs get `PNG_FLAG_APP_WARNINGS_WARN` by default in a release build
   (`pngread.c:67-69`, `pngwrite.c:604-608`), so `allowed == 0` turns `png_app_warning` calls into
   errors, and `allowed != 0` also turns `png_app_error` calls into warnings (`pngerror.c:338-361`).
4. **`png_get_valid(..., PNG_INFO_tRNS)`** is 0 whenever `png_ptr->num_trans == 0`, which `png_set_tRNS`
   never changes (section 4).
5. **`png_set_sPLT`**: the comment at `pngset.c:1366-1368` says the `continue` only skips the
   advance of the out pointer and count; it also skips `++entries` (`pngset.c:1372`), so after an
   invalid entry (the `continue` is at `pngset.c:1329`, reachable only when application errors are
   warnings) the loop re-examines the same invalid input entry until `nentries` runs out
   (`pngset.c:1374`), and the entries after it are never added.
6. **`png_get_iCCP`** returns the profile length read from the first four bytes of the profile, not
   `iccp_proflen` (`pngget.c:730`).
7. **`png_get_eXIf`** and **`png_set_eXIf`** do not work and only warn (`pngget.c:895`,
   `pngset.c:322`); the working ones are `png_get_eXIf_1` and `png_set_eXIf_1`.
8. **`png_set_cICP`** and **`png_set_IHDR`** store their fields before validating them, so a rejected
   call still leaves the new values in the info struct (cICP: `pngset.c:145-153`, which then returns
   without setting `PNG_INFO_cICP`; IHDR: `pngset.c:445-455`, where `png_check_IHDR` may longjmp).
9. **`png_get_pixel_aspect_ratio` and `_fixed`** are compiled under `PNG_READ_pHYs_SUPPORTED`, the
   other pHYs getters under `PNG_pHYs_SUPPORTED` (`pngget.c:192`, `pngget.c:216`).
10. **`png_malloc_default`** reports "Out of Memory" with a capital M, `png_malloc` "Out of memory"
    (`pngmem.c:203`, `pngmem.c:184`).
11. **`png_check_keyword`**'s own comment says it only checks tEXt/zTXt keywords per PNG 1.0; the
    same function serves iCCP, sPLT and pCAL (`pngset.c:1970-1971`).

## 8. Uncertain or not examined

- The build configuration is the prebuilt `pnglibconf.h`; the CMake build may generate its own
  (section 0).
- The behaviour of a `png_struct` that is *used* again after a `longjmp` (section 2): only
  destruction is documented as supported.
- `png_ascii_from_fp` (`png.c:2316-2636`): I read the size checks, the clamps and the special values
  but did not trace the digit-generation and rounding loop; the notation rules above (plain between
  decimal exponents -1 and 2, `E` form otherwise) come from `png.c:2551-2567` and are a summary.
- The ICC checks (`png_icc_check_header`) are listed from the code; the comments' rationale (how libpng
  chose them) is not reproduced.
- `png_set_crc_action` with `PNG_CRC_WARN_USE`: I checked a sample of handlers (section 5), not all
  67 call sites of `png_crc_finish`.
- zlib's `crc32(0, Z_NULL, 0)` being 0 is zlib's documented behaviour, not something in this
  repository.
- `png_chunk_error` called with a write struct: nothing prevents it, `chunk_name` is then whatever the
  writer last set; not examined.
- Which of the functions above are reachable from the fuzz harnesses is the business of the fuzz
  tasks.

## 9. Not in this part

`png_create_read_struct(_2)`, `png_create_write_struct(_2)`, `png_destroy_read_struct`,
`png_destroy_write_struct`, `png_set_crc_action`, `png_read_*`, `png_write_*`, `png_set_read_fn` and
`png_set_write_fn` are defined in the reader and writer files and belong to `read.md` and `write.md`;
they are described here only for what they do to the lifetimes, errors and CRC of sections 1, 2 and 5.
