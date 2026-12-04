# libpng 1.6.59: public types and macros

Maintained by the `libpng/surface-area/types` task. Source: `upstream/` (libpng 1.6.59,
commit `cd952f4`), headers `png.h`, `pngconf.h`, `pnglibconf.h`, and `pngpriv.h` / `pngstruct.h` /
`pnginfo.h` for the private structures. The inventory of names is `surface-area.json`; the
functions that use these types are documented by the `read`, `write` and `core` parts. Where
`libpng-manual.txt` or a comment in `png.h` disagrees with the code, the code is followed and the
disagreement is listed in "Discrepancies" at the end.

## 0. Conventions

- **Citations** are `file.c:LINE` into `upstream/`; the line numbers are those of the vendored
  files. a citation of the form png-3.md, section sign, section number, cites the PNG standard (`standard/png-3.md`).
- **Default build.** "Default build" is the configuration `docs/README.md` describes:
  `scripts/pnglibconf.h.prebuilt` (reading and writing), CMake with `-DPNG_HARDWARE_OPTIMIZATIONS=OFF`.
  With an AWK present CMake generates `pnglibconf.h` from `scripts/pnglibconf.dfa` instead of copying
  the prebuilt file (`CMakeLists.txt:459-475`); generating it for this inventory gave a file whose
  `#define` lines are identical to the prebuilt one except `PNG_ZLIB_VERNUM` (`0` in the prebuilt
  file, `0x12d0` for the zlib of the host that generated it, `scripts/pnglibconf.h.prebuilt:226`).
  `pnglibconf.h` is not in `upstream/`; section 7 documents it from the prebuilt file.
- **Types of widths.** `png_uint_32` is `unsigned int` and `png_int_32` is `int` on every platform
  with a 32-bit `int` (`pngconf.h:490-500`); `size_t` is the C type. "uint31" below means a
  `png_uint_32` that PNG limits to 0..2^31-1 (`PNG_UINT_31_MAX`).
- **Errors.** `png_error` calls `error_fn` and, if that is NULL or returns, `png_default_error`,
  which prints `libpng error: <msg>` to stderr when `PNG_CONSOLE_IO_SUPPORTED` and then calls
  `png_longjmp` (`pngerror.c:39-50`, `pngerror.c:658-670`). `png_longjmp` calls `longjmp_fn` on the
  `jmp_buf` if both are set and otherwise `PNG_ABORT()` (`abort()`), so it never returns
  (`pngerror.c:672-692`). A *benign* error is `png_chunk_warning`/`png_warning` when
  `PNG_FLAG_BENIGN_ERRORS_WARN` is set in `png_struct::flags` and `png_chunk_error`/`png_error`
  otherwise (`pngerror.c:300-328`). A read struct gets that flag in `png_create_read_struct_2`
  (`pngread.c:62`), so in the default build a benign error while reading is a **warning**; the
  write struct does not set it (`PNG_BENIGN_WRITE_ERRORS_SUPPORTED` is not defined,
  `scripts/pnglibconf.h.prebuilt:23`), so on write it is an **error**.
- **Uncertain** claims are marked *(uncertain)*.

## 1. Scalar typedefs

Defined in `pngconf.h:453-610` (inside `#ifndef PNG_BUILDING_SYMBOL_TABLE`). Pointer typedefs add
`p` (pointer), `pp` (pointer to pointer), `ppp`; `const_` marks a pointer to `const`.

| Typedef | Definition | Meaning |
|---|---|---|
| `png_byte` | `unsigned char` (`pngconf.h:468`); `#error` unless `CHAR_BIT == 8` | one byte |
| `png_int_16` | `int` if `INT_MIN == -32768`, else `short` (`pngconf.h:473-479`) | signed 16-bit |
| `png_uint_16` | `unsigned int` if `UINT_MAX == 65535`, else `unsigned short` (`pngconf.h:481-487`) | unsigned 16-bit: samples, palette counts, gAMA-style small values |
| `png_int_32` | `int` if `INT_MIN < -2147483646 && INT_MAX > 2147483646`, else `long` (`pngconf.h:489-495`) | signed 32-bit: oFFs offsets, pCAL X0/X1, `png_fixed_point` |
| `png_uint_32` | `unsigned int` if `UINT_MAX > 4294967294U`, else `unsigned long` (`pngconf.h:497-503`) | unsigned 32-bit: image sizes, chunk lengths, chunk names, `mode`/`flags`/`transformations` |
| `png_size_t` | `size_t` (`pngconf.h:510`) | legacy alias, kept for compatibility |
| `png_ptrdiff_t` | `ptrdiff_t` (`pngconf.h:511`) | legacy alias |
| `png_alloc_size_t` | `size_t`, or `png_uint_32` if `PNG_SMALL_SIZE_T` (`pngconf.h:541-545`) | allocation size; never smaller than `size_t` or `png_uint_32`. `PNG_SMALL_SIZE_T` is set only for Turbo C / 64K-segment MSVC (`pngconf.h:529-537`), so in the default build it is `size_t` |
| `png_fixed_point` | `png_int_32` (`pngconf.h:561`) | a real number scaled by 100000 (`PNG_FP_1`) |
| `png_voidp`, `png_const_voidp` | `void *`, `const void *` | opaque user pointers (`error_ptr`, `io_ptr`, `mem_ptr`, `user_chunk_ptr`) |
| `png_bytep`, `png_const_bytep`, `png_bytepp` | `png_byte *`, `const png_byte *`, `png_byte **` | row data, buffers; `png_bytepp` is the `row_pointers` array |
| `png_uint_32p`, `png_const_uint_32p`, `png_uint_32pp` | pointers to `png_uint_32` | |
| `png_int_32p`, `png_const_int_32p`, `png_int_32pp` | pointers to `png_int_32` | |
| `png_uint_16p`, `png_const_uint_16p`, `png_uint_16pp` | pointers to `png_uint_16` | `hist`, 16-bit gamma tables (`png_uint_16pp`) |
| `png_int_16p`, `png_const_int_16p`, `png_int_16pp` | pointers to `png_int_16` | |
| `png_charp`, `png_const_charp`, `png_charpp`, `png_const_charpp`, `png_charppp` | `char *`, `const char *`, `char **`, `const char **`, `char ***` | strings; `png_charpp` is `pcal_params`; `png_charppp` is the out-parameter of `png_get_pCAL`'s `params` |
| `png_fixed_point_p`, `png_const_fixed_point_p`, `png_fixed_point_pp` | pointers to `png_fixed_point` | |
| `png_size_tp`, `png_const_size_tp` | `size_t *`, `const size_t *` | |
| `png_doublep`, `png_const_doublep`, `png_doublepp` | `double *`, `const double *`, `double **` | only with `PNG_FLOATING_POINT_SUPPORTED` (`pngconf.h:582-586`, `pngconf.h:597-599`), set in the default build |
| `png_FILE_p` | `FILE *` (`pngconf.h:610`); deprecated | only with `PNG_STDIO_SUPPORTED` (default build: set) |
| `png_libpng_version_1_6_59` | `char *` (`png.h:429`) | exists only so that `png.c` fails to compile against a `png.h` of another version (`png.c:16`); never used at run time |

Range facts that other parts rely on: `PNG_UINT_31_MAX` is `0x7fffffff`, `PNG_UINT_32_MAX` is
`0xffffffff`, `PNG_SIZE_MAX` is `(size_t)-1` (`png.h:647-649`); `PNG_FP_MAX` is `0x7fffffff` and
`PNG_FP_MIN` is `-PNG_FP_MAX`, i.e. `-0x7fffffff`, not `INT32_MIN` (`png.h:656-657`).

### 1.1 Restrict-qualified aliases

`png_structrp`, `png_const_structrp`, `png_inforp`, `png_const_inforp` are `png_struct *`,
`const png_struct *`, `png_info *`, `const png_info *` each qualified with `PNG_RESTRICT`
(`png.h:467-470`); `PNG_RESTRICT` is `__restrict` under clang and GCC >= 3.1 and expands to nothing
otherwise (`pngconf.h:352`, `pngconf.h:380`, `pngconf.h:405`, `pngconf.h:411`, empty default `pngconf.h:431-433`). Applications should use
`png_structp` / `png_infop`; passing a `p` pointer to an `rp` parameter is always valid
(`png.h:455-466`). **No callback type uses `rp`.**

## 2. Callback typedefs

All are declared with `PNG_CALLBACK(type, *name, args)`, i.e. `type (PNGCBAPI *name) args`
(`pngconf.h:306`); `PNGCBAPI` is `PNGCAPI`, empty in the default build (`pngconf.h:242-250`). The
first parameter of every callback is the `png_structp` that was passed to the API call that
caused it. A callback that is not set (NULL) is skipped by the library, except where noted.

| Typedef (`png.h`) | Signature | Set with | Called by, and contract |
|---|---|---|---|
| `png_error_ptr` (`png.h:788`) | `void (*)(png_structp, png_const_charp)` | `error_fn`/`warn_fn` of `png_create_*_struct[_2]`, `png_set_error_fn` | `error_fn` is called by `png_error` (`pngerror.c:39-45`) with the message. It **must not return**: if it does, `png_default_error` runs and longjmps/aborts (`pngerror.c:47-50`). Typically it `longjmp`s, with `png_jmpbuf`. `warn_fn` is called by `png_warning` and the benign-error warning path; it may return. With `PNG_WARNINGS_SUPPORTED` removed `png_struct::warning_fn` does not exist (`pngstruct.h:131-133`) |
| `png_rw_ptr` (`png.h:790`) | `void (*)(png_structp, png_bytep, size_t)` | `png_set_read_fn` (read), `png_set_write_fn` (write) | read: `png_read_data` calls `read_data_fn(png_ptr, data, length)` (`pngrio.c:35-36`) and must fill exactly `length` bytes into `data`; on a short read it must raise the error itself (the comment at `pngrio.c:76-82`). If `read_data_fn` is NULL `png_read_data` raises `Call to NULL read function` (`pngrio.c:39`). The default (`png_default_read_data`, used when `png_set_read_fn` gets a NULL function) is `fread` on `io_ptr` (a `FILE *`) and raises `Read Error` if fewer than `length` bytes arrive (`pngrio.c:59-62`, `pngrio.c:95-99`). write: the function must not modify the buffer (`png.h:782-786`) |
| `png_flush_ptr` (`png.h:792`) | `void (*)(png_structp)` | `png_set_write_fn` | writer only (`PNG_WRITE_FLUSH_SUPPORTED`); stored in `output_flush_fn` |
| `png_read_status_ptr` (`png.h:794`) | `void (*)(png_structp, png_uint_32 row, int pass)` | `png_set_read_status_fn` | `png_read_row` calls it after each row is delivered, with `png_ptr->row_number` and `png_ptr->pass` (`pngread.c:522-523`). On a non-interlaced image `pass` stays 0; the row number counts within the pass |
| `png_write_status_ptr` (`png.h:796`) | `void (*)(png_structp, png_uint_32, int)` | `png_set_write_status_fn` | writer only |
| `png_progressive_info_ptr` (`png.h:800`) | `void (*)(png_structp, png_infop)` | `png_set_progressive_read_fn` | push reader, once, after all chunks before the first IDAT have been read (`png_push_have_info`, `pngpread.c:886-887`). Only with `PNG_PROGRESSIVE_READ_SUPPORTED` (default: set) |
| `png_progressive_row_ptr` (`png.h:815`) | `void (*)(png_structp, png_bytep new_row, png_uint_32 row_num, int pass)` | `png_set_progressive_read_fn` | push reader, per row (`png_push_have_row`, `pngpread.c:900-902`); `new_row` is NULL on the extra calls the push reader makes for rows that the expansion of an earlier interlace pass has already supplied (`pngpread.c:667-690`, `pngpread.c:906-909`); otherwise it is `png_ptr->row_buf + 1`. For interlaced images `row_num` counts within the pass: map it with `PNG_ROW_FROM_PASS_ROW` (`png.h:2716-2717`) |
| `png_progressive_end_ptr` (`png.h:802`) | `void (*)(png_structp, png_infop)` | `png_set_progressive_read_fn` | push reader, once after IEND (`png_push_have_end`, `pngpread.c:893-894`) |
| `png_user_transform_ptr` (`png.h:821`) | `void (*)(png_structp, png_row_infop, png_bytep)` | `png_set_read_user_transform_fn`, `png_set_write_user_transform_fn` | read: called from `png_do_read_transformations` for every row, **after** all other read transformations, when `png_ptr->transformations` has `PNG_USER_TRANSFORM` (`pngrtran.c:5151-5155`). `row_info` is the row's current format (see `png_row_info`); the callback may change `row_info` fields to describe the new format (`png_set_user_transform_info` records the final depth and channels in `user_transform_depth`/`user_transform_channels`, `pngstruct.h:150-154`). Exists if `PNG_READ_USER_TRANSFORM_SUPPORTED` or `PNG_WRITE_USER_TRANSFORM_SUPPORTED` |
| `png_user_chunk_ptr` (`png.h:826`) | `int (*)(png_structp, png_unknown_chunkp)` | `png_set_read_user_chunk_fn` | `png_handle_unknown` calls it for a chunk libpng does not handle itself, if `read_user_chunk_fn` is set (`pngrutil.c:2803-2810`). Return **< 0**: `png_chunk_error(png_ptr, "error in user chunk")`; **0**: not handled, falls back to the `png_set_keep_unknown_chunks` setting (a critical chunk then errors unless saved; for `keep < PNG_HANDLE_CHUNK_IF_SAFE` it is forced to `IF_SAFE` with warnings, `pngrutil.c:2812-2840`); **> 0**: handled, libpng discards it (`pngrutil.c:2812-2820`). The `png_unknown_chunk` is `png_ptr->unknown_chunk` (reader-owned, valid only during the call). Needs `PNG_USER_CHUNKS_SUPPORTED` |
| `png_longjmp_ptr` (`png.h:846`) | `void (*)(jmp_buf, int)` (`PNGCAPI`) | third-from-last argument of `png_set_longjmp_fn`; `png_jmpbuf` passes `longjmp` | `png_longjmp` calls it with `*jmp_buf_ptr` (`pngerror.c:672-692`); must not return, else `abort()`. Only with `PNG_SETJMP_SUPPORTED` (default: set). Declared with `PNG_FUNCTION(void, (PNGCAPI *png_longjmp_ptr), (jmp_buf, int), typedef)` |
| `png_malloc_ptr` (`png.h:885`) | `png_voidp (*)(png_structp, png_alloc_size_t)` | `malloc_fn` of `png_create_*_struct_2`, `png_set_mem_fn` | `png_malloc_base` calls it (instead of `malloc`) for every libpng allocation after `png_ptr` exists (`pngmem.c:91-92`), only if `png_ptr` is not NULL. Returns NULL on failure: `png_malloc` then raises `Out of memory` (`pngmem.c:184`), `png_malloc_warn` returns NULL. The `png_alloc_size_t` argument is already checked against `PNG_SIZE_MAX` (`pngmem.c:85`). Needs `PNG_USER_MEM_SUPPORTED` (default: set) |
| `png_free_ptr` (`png.h:887`) | `void (*)(png_structp, png_voidp)` | `free_fn` as above | `png_free` calls it for a non-NULL pointer, `free` otherwise (`pngmem.c:240-244`) |

The unused `png_unknown_chunk_ptr` is commented out (`png.h:829-832`), not a type.

## 3. `png_struct` and `png_info` as the API sees them

`png_struct` is `typedef struct png_struct_def png_struct` (`png.h:437`) and `png_info` is
`typedef struct png_info_def png_info` (`png.h:451`); the structure bodies are in `pngstruct.h` and
`pnginfo.h`, which `png.h` does not include, so an application sees **incomplete types**: it can
only hold pointers (`png_structp`, `png_const_structp`, `png_structpp`, `png_infop`,
`png_const_infop`, `png_infopp`, and the `rp` forms of section 1.1) and must use functions to
reach any field. The private layout is section 8.

Ownership and lifetime (functions are documented in the `core`/`read`/`write` parts):

- A `png_struct` comes from `png_create_read_struct[_2]` / `png_create_write_struct[_2]` and is freed
  by `png_destroy_read_struct` / `png_destroy_write_struct`; the library allocates it with the
  user's `malloc_fn` if given. It is the cache of everything that is in flight for one datastream.
- A `png_info` comes from `png_create_info_struct` (tied to a `png_struct`) and is freed by
  `png_destroy_info_struct` or by the destroy calls above; `png_free_data` frees parts of it by the
  `PNG_FREE_*` masks (section 6.10).
- During read, `png_get_*` read what the chunk handlers stored in the `png_info`. During write the
  application stores with `png_set_*` and the writer emits what the `valid` bits (`PNG_INFO_*`,
  section 6.4) select. The reader does not use `png_info` after storing into it; the transformations
  use copies cached in the png_struct (`pnginfo.h:18-26`).

### 3.1 What each get/set pair exposes

"valid" is the `PNG_INFO_*` bit (`png_info::valid`) set by the setter (`pngset.c`) and tested by
`png_get_valid`. On read the chunk handler named in the last column of the table fills the field
through the setter at the cited line of `pngrutil.c` (iCCP writes the `png_info` fields directly).
Chunks have **no** `PNG_INFO_*` bit for tEXt/zTXt/iTXt (presence is `num_text > 0`) or for
unknown chunks (presence is `unknown_chunks_num > 0`).

| Chunk / data | `png_info` fields (`pnginfo.h`) | Getter(s) | Setter(s) | valid | Read handler |
|---|---|---|---|---|---|
| IHDR | `width`, `height`, `bit_depth`, `color_type`, `compression_type`, `filter_type`, `interlace_type`, `channels`, `pixel_depth`, `rowbytes` (`pnginfo.h:34-52`) | `png_get_IHDR`, `png_get_image_width`, `png_get_image_height`, `png_get_bit_depth`, `png_get_color_type`, `png_get_filter_type`, `png_get_interlace_type`, `png_get_compression_type`, `png_get_channels`, `png_get_rowbytes` | `png_set_IHDR` | none | `png_handle_IHDR` (`pngrutil.c:975`) |
| PLTE | `palette`, `num_palette` | `png_get_PLTE` | `png_set_PLTE` | `PNG_INFO_PLTE` | `png_handle_PLTE` (`pngrutil.c:1063`) |
| tRNS | `trans_alpha`, `num_trans`, `trans_color` | `png_get_tRNS` | `png_set_tRNS` | `PNG_INFO_tRNS` | `png_handle_tRNS` (`pngrutil.c:1771`) |
| bKGD | `background` | `png_get_bKGD` | `png_set_bKGD` | `PNG_INFO_bKGD` | `png_handle_bKGD` (`pngrutil.c:1883`) |
| hIST | `hist` (`num_palette` entries) | `png_get_hIST` | `png_set_hIST` | `PNG_INFO_hIST` | `png_handle_hIST` (`pngrutil.c:2087`) |
| pHYs | `x_pixels_per_unit`, `y_pixels_per_unit`, `phys_unit_type` | `png_get_pHYs`, `png_get_x_pixels_per_meter`, `png_get_y_pixels_per_meter`, `png_get_pixels_per_meter`, `png_get_pixel_aspect_ratio`, `png_get_pHYs_dpi` | `png_set_pHYs` | `PNG_INFO_pHYs` | `png_handle_pHYs` (`pngrutil.c:2112`) |
| oFFs | `x_offset`, `y_offset`, `offset_unit_type` | `png_get_oFFs`, `png_get_x_offset_pixels` and the `_microns` / `_inches` forms | `png_set_oFFs` | `PNG_INFO_oFFs` | `png_handle_oFFs` (`pngrutil.c:2138`) |
| tIME | `mod_time` (`png_time`) | `png_get_tIME` | `png_set_tIME` | `PNG_INFO_tIME` | `png_handle_tIME` (`pngrutil.c:2373`) |
| pCAL | `pcal_purpose`, `pcal_X0`, `pcal_X1`, `pcal_units`, `pcal_params`, `pcal_type`, `pcal_nparams` | `png_get_pCAL` | `png_set_pCAL` | `PNG_INFO_pCAL` | `png_handle_pCAL` (`pngrutil.c:2254`) |
| sCAL | `scal_unit`, `scal_s_width`, `scal_s_height` (strings) | `png_get_sCAL`, `png_get_sCAL_fixed`, `png_get_sCAL_s` | `png_set_sCAL`, `png_set_sCAL_fixed`, `png_set_sCAL_s` | `PNG_INFO_sCAL` | `png_handle_sCAL` (`pngrutil.c:2333`, via `png_set_sCAL_s`) |
| sBIT | `sig_bit` (`png_color_8`) | `png_get_sBIT` | `png_set_sBIT` | `PNG_INFO_sBIT` | `png_handle_sBIT` (`pngrutil.c:1207`) |
| gAMA | `gamma` (`png_fixed_point`) | `png_get_gAMA`, `png_get_gAMA_fixed` | `png_set_gAMA`, `png_set_gAMA_fixed` | `PNG_INFO_gAMA` | `png_handle_gAMA` (`pngrutil.c:1129`) |
| cHRM | `cHRM` (a `png_xy`, private type) | `png_get_cHRM`, `png_get_cHRM_fixed`, `png_get_cHRM_XYZ`, `png_get_cHRM_XYZ_fixed` | `png_set_cHRM`, `png_set_cHRM_fixed`, `png_set_cHRM_XYZ`, `png_set_cHRM_XYZ_fixed` | `PNG_INFO_cHRM` | `png_handle_cHRM` (`pngrutil.c:1266`) |
| sRGB | `rendering_intent` | `png_get_sRGB` | `png_set_sRGB`, `png_set_sRGB_gAMA_and_cHRM` | `PNG_INFO_sRGB` | `png_handle_sRGB` (`pngrutil.c:1311`) |
| iCCP | `iccp_name`, `iccp_profile`, `iccp_proflen` | `png_get_iCCP` | `png_set_iCCP` | `PNG_INFO_iCCP` | `png_handle_iCCP`, which stores into `info_ptr` directly (`pngrutil.c:1475-1487`) |
| cICP | `cicp_colour_primaries`, `cicp_transfer_function`, `cicp_matrix_coefficients`, `cicp_video_full_range_flag` | `png_get_cICP` | `png_set_cICP` | `PNG_INFO_cICP` | `png_handle_cICP` (`pngrutil.c:1903`) |
| cLLI | `maxCLL`, `maxFALL` | `png_get_cLLI`, `png_get_cLLI_fixed` | `png_set_cLLI`, `png_set_cLLI_fixed` | `PNG_INFO_cLLI` | `png_handle_cLLI` (`pngrutil.c:1943`) |
| mDCV | `mastering_red_x` ... `mastering_white_y`, `mastering_maxDL`, `mastering_minDL` | `png_get_mDCV`, `png_get_mDCV_fixed` | `png_set_mDCV`, `png_set_mDCV_fixed` | `PNG_INFO_mDCV` | `png_handle_mDCV` (`pngrutil.c:1986`) |
| eXIf | `num_exif`, `exif` | `png_get_eXIf`, `png_get_eXIf_1` | `png_set_eXIf`, `png_set_eXIf_1` | `PNG_INFO_eXIf` | `png_handle_eXIf` (`pngrutil.c:2043`) |
| tEXt, zTXt, iTXt | `num_text`, `max_text`, `text` (array of `png_text`) | `png_get_text` | `png_set_text` | none | `png_handle_tEXt` (`pngrutil.c:2443`), `png_handle_zTXt` (`pngrutil.c:2551`), `png_handle_iTXt` (`pngrutil.c:2700`), via the internal `png_set_text_2` |
| sPLT | `splt_palettes`, `splt_palettes_num` | `png_get_sPLT` | `png_set_sPLT` | `PNG_INFO_sPLT` | `png_handle_sPLT` (`pngrutil.c:1685`) |
| unknown chunks | `unknown_chunks`, `unknown_chunks_num` | `png_get_unknown_chunks` | `png_set_unknown_chunks` | none | `png_handle_unknown` (`pngrutil.c:2937`). Stored only with `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED` |
| image rows | `row_pointers` | `png_get_rows` | `png_set_rows` | `PNG_INFO_IDAT` | `png_read_png` (`pngread.c:1065`); `png_set_rows` sets it (`pngset.c:1792`) |
| signature | `signature[8]` | `png_get_signature` | none | none | `png_read_sig` / `png_read_info` |
| acTL/fcTL/fdAT | not stored | none | none | the bits `PNG_INFO_acTL`, `PNG_INFO_fcTL`, `PNG_INFO_fdAT` are **never set** (`png.h:750-761`); the chunks are known to the chunk table (`pngrutil.c:3081-3083`) but handled as unknown |

Further `png_info` fields are internal: `valid`, `free_me`, `spare_byte`.

## 4. Data structures

Each structure has a tag (`struct png_color_struct` ...), a typedef, and pointer typedefs
(`p`, `const_...p`, `pp`); the inventory lists the tags as separate names, and they are all the
`struct` tags named below: `struct png_color_struct` (`png.h:476`), `struct png_color_16_struct`
(`png.h:486`), `struct png_color_8_struct` (`png.h:498`), `struct png_sPLT_entry_struct`
(`png.h:514`), `struct png_sPLT_struct` (`png.h:531`), `struct png_text_struct` (`png.h:560`),
`struct png_time_struct` (`png.h:598`), `struct png_unknown_chunk_t` (`png.h:620`) and
`struct png_row_info_struct` (`png.h:767`). `struct*` stands for the nine tags: the check tool
matches the tags by that prefix.

### 4.1 `png_color`, `png_color_16`, `png_color_8`

| Type (`png.h`) | Fields in order | Use |
|---|---|---|
| `png_color` (`png.h:476-484`); `png_colorp`, `png_const_colorp`, `png_colorpp` | `png_byte red, green, blue` | one palette entry of PLTE, 8 bits per component. `png_struct::palette` / `png_info::palette` are arrays of up to `PNG_MAX_PALETTE_LENGTH` (256) of them; the simplified API's `background` argument is a `png_const_colorp` |
| `png_color_16` (`png.h:486-496`); `png_color_16p`, `png_const_color_16p`, `png_color_16pp` | `png_byte index; png_uint_16 red, green, blue, gray` | a 16-bit-wide colour: the tRNS colour (`trans_color`: `gray` for colour type 0, `red`/`green`/`blue` for colour type 2), the bKGD colour (`index` is the palette index for colour type 3, `gray` for types 0/4, `red/green/blue` for 2/6) and the `png_set_background` colour. The unused members are not defined by the standard; libpng copies them as read |
| `png_color_8` (`png.h:498-508`); `png_color_8p`, `png_const_color_8p`, `png_color_8pp` | `png_byte red, green, blue, gray, alpha` | the sBIT significant-bit counts (`png_info::sig_bit`, `png_struct::sig_bit`, `png_struct::shift`) |

The field layout is `png_byte` then three `png_uint_16` for `png_color_16`, so the structure has a
padding byte after `index` on a typical ABI. The sBIT, tRNS and bKGD chunks are specified in
png-3.md §11.3.2.4, png-3.md §11.3.1.1 and png-3.md §11.3.4.1; the PLTE chunk in png-3.md §11.2.2.

### 4.2 `png_sPLT_entry`, `png_sPLT_t`

| Type (`png.h`) | Fields | Meaning |
|---|---|---|
| `png_sPLT_entry` (`png.h:514-524`); `png_sPLT_entryp`, `png_const_sPLT_entryp`, `png_sPLT_entrypp` | `png_uint_16 red, green, blue, alpha, frequency` | one entry of a suggested palette. For depth 8 the colour and alpha samples are in the low byte and the high byte is zero; `frequency` always uses 16 bits (`png.h:526-529`) |
| `png_sPLT_t` (`png.h:531-540`); `png_sPLT_tp`, `png_const_sPLT_tp`, `png_sPLT_tpp` | `png_charp name; png_byte depth; png_sPLT_entryp entries; png_int_32 nentries` | the sPLT chunk: palette name, sample depth (8 or 16), the entries and their count. Stored in `png_info::splt_palettes` (`splt_palettes_num` entries); set by `png_set_sPLT`, read by `png_get_sPLT`. Chunk layout: png-3.md §11.3.4.4 |

`nentries` is a signed 32-bit count (it is `png_int_32`), the sPLT counts are also limited by the
`user_chunk_cache_max` of `png_struct` (section 8).

### 4.3 `png_text`

Defined only with `PNG_TEXT_SUPPORTED` (`png.h:542-580`; default build: set).

Pointer typedefs: `png_textp` is `png_text *`, `png_const_textp` is `const png_text *`, and `png_textpp` is
`png_text **` (`png.h:577-579`). `png_get_text` takes a `png_textp *`, `png_set_text` a `png_const_textp` (`png.h:2340`, `png.h:2353`).

| Field | Type | Meaning |
|---|---|---|
| `compression` | `int` | `PNG_TEXT_COMPRESSION_NONE` (-1) tEXt, `PNG_TEXT_COMPRESSION_zTXt` (0) zTXt, `PNG_ITXT_COMPRESSION_NONE` (1) iTXt uncompressed, `PNG_ITXT_COMPRESSION_zTXt` (2) iTXt compressed (`png.h:560-566`, `png.h:584-590`). It is the *libpng* value, not the chunk's compression flag (0/1) or method (0) |
| `key` | `png_charp` | keyword, 1-79 characters (`PNG_KEYWORD_MAX_LENGTH`) |
| `text` | `png_charp` | text, possibly empty. Never NULL in what `png_get_text` returns (`png.h:543-551`) |
| `text_length` | `size_t` | length of `text` for tEXt/zTXt; 0 for iTXt |
| `itxt_length` | `size_t` | length of `text` for iTXt; 0 for tEXt/zTXt |
| `lang` | `png_charp` | iTXt language tag, 0-79 chars; NULL for tEXt/zTXt |
| `lang_key` | `png_charp` | iTXt translated keyword (UTF-8); NULL for tEXt/zTXt |

Behaviour of `png_set_text_2` (the storage routine behind both `png_set_text` and the reader's
chunk handlers, `pngset.c:954-1148`):

- an entry with `key == NULL` is skipped silently (`pngset.c:1025-1026`);
- `compression` outside `PNG_TEXT_COMPRESSION_NONE ..< PNG_TEXT_COMPRESSION_LAST` is rejected with
  `text compression mode is out of range` through `png_chunk_report(..., PNG_CHUNK_WRITE_ERROR)`
  (`pngset.c:1028-1034`): a **warning** on a read struct and an application error (benign if
  `PNG_FLAG_APP_ERRORS_WARN`) on a write struct (`pngerror.c:477-507`). Hence `png_set_text` never
  stores the `_WR` values;
- an empty or NULL `text` is stored as `compression` `-1` (tEXt) or `1` (iTXt), i.e. uncompressed
  (`pngset.c:1069-1082`);
- key, lang, lang_key and text are copied into **one** allocation owned by the png_info
  (`key` is the start, `pngset.c:1087-1127`), so only `key` is freed;
- if the array is full, `max_text` grows to `num_text + incoming` and then to `(n + 8) & ~7` (so a count that is already a
  multiple of 8 grows by a further 8; `INT_MAX` when `n >= INT_MAX-8`; `pngset.c:976-989`); allocation failure reports `too many text chunks` and returns 1
  (`pngset.c:996-1004`), which `png_set_text` turns into `png_error` `Insufficient memory to store
  text` (`pngset.c:943-950`).

`PNG_TEXT_COMPRESSION_NONE_WR` (-3) and `PNG_TEXT_COMPRESSION_zTXt_WR` (-2) are writer-internal:
`png_write_info`/`png_write_end` overwrite the application's `info_ptr->text[i].compression` with
them to remember that the chunk has been written (`pngwrite.c:342-372`, `pngwrite.c:440-468`); the
reader never produces them.

### 4.4 `png_time`

`png_time` (`png.h:598-609`; `png_timep`, `png_const_timep`, `png_timepp`):
`png_uint_16 year` (full year), `png_byte month` (1-12), `day` (1-31), `hour` (0-23), `minute`
(0-59), `second` (0-60, leap second). The ranges are the comments of `png.h`, not enforced by the
type; the tIME chunk is png-3.md §11.3.5.1. Stored in `png_info::mod_time`
(`PNG_INFO_tIME`, needs `PNG_tIME_SUPPORTED`).

### 4.5 `png_unknown_chunk`

Defined only if `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED` or `PNG_USER_CHUNKS_SUPPORTED`
(`png.h:610-639`; both set in the default build). The structure tag is `png_unknown_chunk_t`
(the typedef is `png_unknown_chunk`; pointer typedefs `png_unknown_chunkp`,
`png_const_unknown_chunkp`, `png_unknown_chunkpp`).

| Field | Type | Meaning |
|---|---|---|
| `name` | `png_byte[5]` | the four chunk-type bytes plus `'\0'` (set by `PNG_CSTRING_FROM_CHUNK`, `pngrutil.c:2733`) |
| `data` | `png_byte *` | chunk data, `size` bytes; must not be modified by a read-side user callback; NULL for a zero-length chunk (`pngrutil.c:2738-2741`) |
| `size` | `size_t` | data length |
| `location` | `png_byte` | where in the datastream the chunk was/is to be written: a bit mask of `PNG_HAVE_IHDR` (0x01: after IHDR, before PLTE), `PNG_HAVE_PLTE` (0x02: after PLTE, before IDAT), `PNG_AFTER_IDAT` (0x08: after IDAT) (`png.h:641-644`). **On read** `png_cache_unknown_chunk` sets it to the low byte of `png_ptr->mode`, which can carry more bits than those three (`png.h:625-632`, `pngrutil.c:2737`); `png_set_unknown_chunks` then keeps only the top-most of the three listed bits (`pngset.c:1385-1418`) and errors `invalid location in png_set_unknown_chunks` when none is set on a read struct (`pngset.c:1406-1407`) |

### 4.6 `png_row_info`

`png_row_info` (`png.h:767-775`; `png_row_infop`, `png_row_infopp`): the format of one row at the
point of a transformation, passed to `png_user_transform_ptr` callbacks:
`png_uint_32 width` (pixels in the row), `size_t rowbytes`, `png_byte color_type`, `bit_depth`,
`channels` (1-4), `pixel_depth` (`bit_depth * channels`). The reader builds it as a local for every
row from the `png_struct` fields `iwidth`, `color_type`, `bit_depth`, `channels`, `pixel_depth`
and `rowbytes = PNG_ROWBYTES(pixel_depth, width)` (`pngread.c:304-310`; push reader
`pngpread.c:614-620`), then each transformation updates it in place (`png_do_*` in `pngrtran.c`).
`width` is the width of the current *pass*'s row for an interlaced image, not `png_struct::width`.

## 5. The simplified API's `png_image` and `png_control`

Both exist only with `PNG_SIMPLIFIED_READ_SUPPORTED` or `PNG_SIMPLIFIED_WRITE_SUPPORTED` (default:
both set).

### 5.1 `png_image`

`png_image` (and `png_imagep`) is an anonymous struct typedef (`png.h:2919-2955`; `sizeof` is 104
on LP64). `PNG_IMAGE_VERSION` is `1` (`png.h:2916`).

| Field | Type | Who sets it | Who reads it | Meaning |
|---|---|---|---|---|
| `opaque` | `png_controlp` | the application sets it to NULL before the first call; `png_image_read_init` / `png_image_write_init` set it to the new control structure (`pngread.c:1160`, `pngwrite.c:1556`); `png_image_free` sets it back to NULL (`png.c:4019-4030`) | every simplified call; `png_image_free` | the private state. The read init **fails** with `png_image_read: opaque pointer not NULL` if it is not NULL (`pngread.c:1174`); the write init does **not** look at the old value and overwrites it (`pngwrite.c:1556`), contrary to `png.h:3293` *(the comment says it must be initialized to NULL)* |
| `version` | `png_uint_32` | the application: `PNG_IMAGE_VERSION`. `png_image_read_init` re-sets it after its `memset` of the whole struct (`pngread.c:1140-1141`) | each entry point compares it with `PNG_IMAGE_VERSION`; a mismatch is `png_image_error` with a message ending `incorrect PNG_IMAGE_VERSION` (`pngread.c:1363`, `pngread.c:1401`, `pngread.c:1466`, `pngwrite.c:2338`, `pngwrite.c:2388`, `pngwrite.c:2455`), or `png_image_finish_read: damaged PNG_IMAGE_VERSION` (`pngread.c:4201`) | 1 |
| `width` | `png_uint_32` | read: `png_image_read_header` from `png_ptr->width` (`pngread.c:1290`); write: the application | `png_image_finish_*`, the write code, the size macros | image width in pixels |
| `height` | `png_uint_32` | read: from `png_ptr->height` (`pngread.c:1291`); write: the application | as above | image height in rows |
| `format` | `png_uint_32` | read: set to the PNG's natural format by `png_image_format` (`pngread.c:1296`); the application may then **change** it to the format wanted in memory, before `png_image_finish_read`; write: the application | `png_image_finish_read`, `png_image_read_colormap`, the write code | a combination of `PNG_FORMAT_FLAG_*` (section 6.7). For a palette PNG `png_image_format` sets `PNG_FORMAT_FLAG_COLORMAP` itself (`pngread.c:1176-1202`), although `png.h` says the application must not set that bit directly (`png.h:3010-3013`) |
| `flags` | `png_uint_32` | read: `png_image_read_init` zeroes it, `png_image_read_header` sets `PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB` for colour images (`pngread.c:1301-1304`); the application may then set `PNG_IMAGE_FLAG_16BIT_sRGB`; write: the application | `png_image_read_colormap`/`png_image_read_direct` (`PNG_IMAGE_FLAG_16BIT_sRGB`, `pngread.c:2035`, `pngread.c:3693`); the write code (`PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB`, `PNG_IMAGE_FLAG_FAST`, `pngwrite.c:2094-2104`, `pngwrite.c:2173`) | informational bit mask, section 6.7 |
| `colormap_entries` | `png_uint_32` | read: the maximum entries the colour map could need: `1 << bit_depth` capped at 256 for gray, `num_palette` for palette, 256 for the others (`pngread.c:1306-1331`); updated by `png_image_finish_read` to the number actually written (`pngread.c:2770`); write: the application (0..256) | `png_image_finish_read` (`pngread.c:4147`) and the write code (clamped to 256, `pngwrite.c:1856-1857`; updated at `pngwrite.c:1994`) | number of entries of the colour map |
| `warning_or_error` | `png_uint_32` | `png_safe_warning` sets `PNG_IMAGE_WARNING` (1) only if it is 0 (`pngerror.c:806-809`); `png_safe_error` and `png_image_error` OR in `PNG_IMAGE_ERROR` (2) (`pngerror.c:776`, `png.c:4038`) | `PNG_IMAGE_FAILED(png_cntrl)` and the application | bits 0-1: 0 none, 1 warning, 2 error, 3 error after warning; bits 2-31 reserved and never set by libpng |
| `message` | `char[64]` | `png_safecat` copies the libpng message, truncated to 63 characters plus `'\0'` (`pngerror.c:73-86`, `pngerror.c:772`, `png.c:4037`). A warning is not stored if there is already a warning or error; an error always overwrites (`pngerror.c:768-776`) | the application | the message of the first warning or of the error |

`png_image_error` is the common failure return: it writes `message`, ORs in `PNG_IMAGE_ERROR`,
**frees the image** (`png_image_free`) and returns 0 (`png.c:4034-4041`). After any failing
simplified call `opaque` is therefore NULL, unless the failure happened inside a `png_safe_execute`
that was itself nested, in which case the outermost one frees (`pngerror.c:815-846`).

### 5.2 `png_control`

the control structure that `png_image::opaque` points to is `typedef struct png_control`
(`pngpriv.h:2283-2294`, `png.h:2918`); `png_controlp` is `struct png_control *`. It is private
and allocated with `png_malloc_warn` on the image's own `png_struct`, so the user's `malloc_fn` is
not involved (the simplified API creates the `png_struct` without `malloc_fn`).

| Field | Type | Set by | Read by | Meaning |
|---|---|---|---|---|
| `png_ptr` | `png_structp` | `png_image_read_init` (`pngread.c:1156`), `png_image_write_init` (`pngwrite.c:1552`) | all simplified-API code; `png_image_free_function` (`png.c:3959-3968`) | the read or write `png_struct` created with `png_safe_error`/`png_safe_warning` as error/warning functions and `image` as `error_ptr` (`pngread.c:1134-1135`, `pngwrite.c:1536-1537`) |
| `info_ptr` | `png_infop` | as above (`pngread.c:1157`, `pngwrite.c:1553`) | as above | the `png_info` |
| `error_buf` | `png_voidp` | `png_safe_execute` stores the address of a local `jmp_buf` for the duration of the call and restores the saved value (`pngerror.c:815-846`) | `png_safe_error` longjmps to it (`pngerror.c:781-783`); `png_image_free` refuses to free while it is non-NULL (`png.c:4019-4030`) | the active `jmp_buf`; NULL outside a protected region. If a `png_error` occurs while it is NULL, `png_safe_error` ends in `abort()` (`pngerror.c:764-796`) |
| `memory` | `png_const_bytep` | `png_image_begin_read_from_memory` (`pngread.c:1450`), advanced by `png_image_memory_read` (`pngread.c:1424`) | `png_image_memory_read` | read cursor in the user's memory buffer; only for memory reads |
| `size` | `size_t` | `png_image_begin_read_from_memory` (`pngread.c:1451`); decreased by `png_image_memory_read` (`pngread.c:1425`) | `png_image_memory_read`, which errors `read beyond end of data` when fewer than the requested bytes remain (`pngread.c:1420-1428`) | bytes left in `memory` |
| `for_write` | `unsigned int : 1` | the init functions: 0 for read (`pngread.c:1158`), 1 for write (`pngwrite.c:1554`) | `png_image_free_function` chooses `png_destroy_write_struct` or `png_destroy_read_struct` (`png.c:3997-4012`) | write or read structure |
| `owned_file` | `unsigned int : 1` | `png_image_begin_read_from_file` sets it after `fopen` (`pngread.c:1382`); `png_image_free_function` clears it | `png_image_free_function`, which `fclose`s `io_ptr` when set (`png.c:3972-3984`) | libpng opened the `FILE`, so it closes it |

`png_control_jmp_buf(pc)` (`pngpriv.h:2296-2303`) is `(pc)->error_buf` in C and
`((jmp_buf*)((pc)->error_buf))[0]` in C++: it yields the `jmp_buf` for `longjmp`.
`png_safe_execute(image, function, arg)` is the only user of `error_buf`; the callback must return
non-zero for success; it returns 1 on success and, on a `png_error` or false result, restores the
buffer, frees the image if it was the outermost region, and returns 0 (`pngerror.c:815-846`).

## 6. Macros

Values are those of the default build; a macro that exists only under a configuration macro says
so. "Dec" is the decimal value.

### 6.1 Version and build identification (`png.h`, `pnglibconf.h`)

| Macro | Value | Notes |
|---|---|---|
| `PNG_LIBPNG_VER_STRING` | `"1.6.59"` (`png.h:277`) | must match `png_libpng_ver` (`png.c`'s `png_libpng_ver`, `png.h:372`) |
| `PNG_HEADER_VERSION_STRING` | `" libpng version 1.6.59\n"` (`png.h:278`) | |
| `PNG_LIBPNG_VER_SHAREDLIB` | 16 (`png.h:281`) | shared-library number; `PNG_LIBPNG_VER_SONUM` and `PNG_LIBPNG_VER_DLLNUM` alias it, deprecated (`png.h:282-283`) |
| `PNG_LIBPNG_VER_MAJOR`, `PNG_LIBPNG_VER_MINOR`, `PNG_LIBPNG_VER_RELEASE` | 1, 6, 59 (`png.h:286-288`) | the three components of the string |
| `PNG_LIBPNG_VER_BUILD` | 0 (`png.h:293`) | zero for a public release |
| `PNG_LIBPNG_VER` | 10659 (`png.h:319`) | `XXYYZZ` with XX major, YY minor, ZZ release, no leading zeros; the version the application passes as `user_png_ver` is compared with `PNG_LIBPNG_VER_STRING` character by character up to and including the second `.` (so major and minor must match, the release number may differ); a mismatch (or a NULL `user_png_ver`) sets `PNG_FLAG_LIBRARY_MISMATCH` on the *temporary* structure, warns `Application built with libpng-<user> but running with 1.6.59` through the user's `warn_fn`, and `png_create_*_struct` then returns NULL (`png.c:206-246`, `png.c:329`) |
| `PNG_LIBPNG_BUILD_ALPHA`, `PNG_LIBPNG_BUILD_BETA`, `PNG_LIBPNG_BUILD_RC`, `PNG_LIBPNG_BUILD_STABLE` | 1, 2, 3, 4 (`png.h:296-299`) | release status; `PNG_LIBPNG_BUILD_RELEASE_STATUS_MASK` = 7 (`png.h:300`) |
| `PNG_LIBPNG_BUILD_PATCH`, `PNG_LIBPNG_BUILD_PRIVATE`, `PNG_LIBPNG_BUILD_SPECIAL` | 8, 16, 32 (`png.h:303-307`) | flags; PATCH only with STABLE, PRIVATE and SPECIAL exclusive |
| `PNG_LIBPNG_BUILD_BASE_TYPE` | `PNG_LIBPNG_BUILD_STABLE` (`png.h:310`) | |
| `PNG_LIBPNG_BUILD_TYPE` | `PNG_LIBPNG_BUILD_BASE_TYPE`, or `| PRIVATE` under `PNG_USER_PRIVATEBUILD`, or `| SPECIAL` under `PNG_LIBPNG_SPECIALBUILD` (`png.h:350-359`) | default build: `PNG_LIBPNG_BUILD_STABLE` (4) |
| `png_libpng_ver` | `png_get_header_ver(NULL)` (`png.h:372`) | the library's version string, as a macro |
| `PNG_H`, `PNGCONF_H` | empty include guards (`png.h:263`, `pngconf.h:21`) | |

The `PNG_RELEASE_BUILD` macro that decides some warning-versus-error defaults is private:
`PNG_LIBPNG_BUILD_BASE_TYPE >= PNG_LIBPNG_BUILD_RC`, i.e. true in the default build
(`pngpriv.h:446-447`).

### 6.2 Limits and fixed point

| Macro | Value | Meaning |
|---|---|---|
| `PNG_UINT_31_MAX` | `((png_uint_32)0x7fffffffL)` (`png.h:647`) | the PNG limit on sizes and chunk lengths (png-3.md §7.1) |
| `PNG_UINT_32_MAX` | `((png_uint_32)(-1))` = 0xffffffff (`png.h:648`) | |
| `PNG_SIZE_MAX` | `((size_t)(-1))` (`png.h:649`) | |
| `PNG_FP_1` | 100000 (`png.h:654`) | fixed-point 1.0 (`png_fixed_point`) |
| `PNG_FP_HALF` | 50000 (`png.h:655`) | |
| `PNG_FP_MAX` | `((png_fixed_point)0x7fffffffL)` (`png.h:656`) | |
| `PNG_FP_MIN` | `(-PNG_FP_MAX)` (`png.h:657`) | -2147483647, not INT32_MIN |
| `PNG_MAX_PALETTE_LENGTH` | 256 (`png.h:723`) | maximum number of PLTE/sPLT/tRNS entries (png-3.md §11.2.2) |
| `PNG_KEYWORD_MAX_LENGTH` | 79 (`png.h:720`) | maximum keyword length of a text chunk (png-3.md §11.3.3.1) |

### 6.3 Colour type, compression, filter and interlace codes (IHDR)

| Macro | Value | Meaning |
|---|---|---|
| `PNG_COLOR_MASK_PALETTE` | 1 (`png.h:661`) | colour type bit "palette used" |
| `PNG_COLOR_MASK_COLOR` | 2 (`png.h:662`) | colour type bit "truecolor" |
| `PNG_COLOR_MASK_ALPHA` | 4 (`png.h:663`) | colour type bit "alpha" |
| `PNG_COLOR_TYPE_GRAY` | 0 (`png.h:666`) | greyscale; bit depths 1, 2, 4, 8, 16 |
| `PNG_COLOR_TYPE_PALETTE` | `MASK_COLOR | MASK_PALETTE` = 3 (`png.h:667`) | indexed; bit depths 1, 2, 4, 8 |
| `PNG_COLOR_TYPE_RGB` | `MASK_COLOR` = 2 (`png.h:668`) | truecolour; 8, 16 |
| `PNG_COLOR_TYPE_RGB_ALPHA` | `MASK_COLOR | MASK_ALPHA` = 6 (`png.h:669`) | 8, 16; alias `PNG_COLOR_TYPE_RGBA` (`png.h:672`) |
| `PNG_COLOR_TYPE_GRAY_ALPHA` | `MASK_ALPHA` = 4 (`png.h:670`) | 8, 16; alias `PNG_COLOR_TYPE_GA` (`png.h:673`) |
| `PNG_COMPRESSION_TYPE_BASE` | 0 (`png.h:676`) | the only compression method: deflate, window <= 32 KiB (png-3.md §10.1); `PNG_COMPRESSION_TYPE_DEFAULT` is the same (`png.h:677`) |
| `PNG_FILTER_TYPE_BASE` | 0 (`png.h:680`) | the only filter method: adaptive, five filter types (png-3.md §9.1); `PNG_FILTER_TYPE_DEFAULT` is the same (`png.h:682`) |
| `PNG_INTRAPIXEL_DIFFERENCING` | 64 (`png.h:681`) | MNG's filter method 64; accepted by `png_check_IHDR` only under `PNG_MNG_FEATURES_SUPPORTED` when the application passed `PNG_FLAG_MNG_FILTER_64` to `png_permit_mng_features`, the datastream had no PNG signature and the colour type is RGB or RGBA; independently, whenever `PNG_HAVE_PNG_SIGNATURE` is set in `mode`, any filter method other than 0 raises `Invalid filter method in IHDR` (`png.c:2079-2118`), so a stream whose signature libpng itself read (`png_read_sig` sets that bit, `pngrutil.c:144`) never accepts it; in that same situation, if `png_permit_mng_features` was called with a non-zero mask, `png_check_IHDR` first also warns `MNG features are not allowed in a PNG datastream` (`png.c:2089-2091`) |
| `PNG_INTERLACE_NONE` | 0 (`png.h:685`) | no interlace (png-3.md §8.1) |
| `PNG_INTERLACE_ADAM7` | 1 (`png.h:686`) | Adam7, seven passes |
| `PNG_INTERLACE_LAST` | 2 (`png.h:687`) | not a valid value; `png_check_IHDR` rejects `interlace_type >= PNG_INTERLACE_LAST` with `Unknown interlace method in IHDR` (`png.c:2067-2071`) |
| `PNG_FLAG_MNG_EMPTY_PLTE`, `PNG_FLAG_MNG_FILTER_64` | 0x01, 0x04 (`png.h:875-876`) | bits for `png_permit_mng_features`; `PNG_ALL_MNG_FEATURES` = 0x05 (`png.h:877`); stored masked in `png_struct::mng_features_permitted` (`pngset.c:1564`). Only with `PNG_MNG_FEATURES_SUPPORTED` (default: set). `PNG_FLAG_MNG_EMPTY_PLTE` lets `png_set_PLTE` accept an empty palette for a non-palette image (`pngset.c:780`) |

`png_check_IHDR` (`png.c:1961-2123`) reports each failed IHDR check as a *warning* and then
`png_error(png_ptr, "Invalid IHDR data")`: width 0 or above `PNG_UINT_31_MAX` or the user limit,
height likewise, bit depth not in {1, 2, 4, 8, 16}, colour type 1, 5 or above 6 or negative, a
colour type/bit depth combination of Table 12 of the standard violated (palette with depth > 8, or
colour types 2, 4, 6 with depth < 8), the interlace and compression checks above, and the filter
check (png-3.md §11.2.1).

### 6.4 `PNG_INFO_*`: the `png_info::valid` bits (`png.h:730-761`)

Each bit says that the corresponding chunk's data in the `png_info` is valid (read) or is to be
written (write). The values never change (`png.h:724-729`). The type is `png_uint_32`.

| Macro | Value | | Macro | Value |
|---|---|---|---|---|
| `PNG_INFO_gAMA` | 0x0001 | | `PNG_INFO_sRGB` | 0x0800 |
| `PNG_INFO_sBIT` | 0x0002 | | `PNG_INFO_iCCP` | 0x1000 |
| `PNG_INFO_cHRM` | 0x0004 | | `PNG_INFO_sPLT` | 0x2000 |
| `PNG_INFO_PLTE` | 0x0008 | | `PNG_INFO_sCAL` | 0x4000 |
| `PNG_INFO_tRNS` | 0x0010 | | `PNG_INFO_IDAT` | 0x8000 |
| `PNG_INFO_bKGD` | 0x0020 | | `PNG_INFO_eXIf` | 0x10000 |
| `PNG_INFO_hIST` | 0x0040 | | `PNG_INFO_cICP` | 0x20000 |
| `PNG_INFO_pHYs` | 0x0080 | | `PNG_INFO_cLLI` | 0x40000 |
| `PNG_INFO_oFFs` | 0x0100 | | `PNG_INFO_mDCV` | 0x80000 |
| `PNG_INFO_tIME` | 0x0200 | | `PNG_INFO_acTL` | 0x100000 |
| `PNG_INFO_pCAL` | 0x0400 | | `PNG_INFO_fcTL` | 0x200000 |
| | | | `PNG_INFO_fdAT` | 0x400000 |

`PNG_INFO_acTL`, `PNG_INFO_fcTL` and `PNG_INFO_fdAT` are "never set"; they exist so APNG
implementations need not patch `png.h` (`png.h:750-757`). `PNG_INFO_IDAT` means `row_pointers`
holds image data (`png_set_rows` with non-NULL rows, `pngset.c:1790-1792`; `png_read_png`,
`pngread.c:1065`). Section 3.1 lists the setter of each bit.

### 6.5 Ancillary-chunk code families

| Family | Members (value) | Used by |
|---|---|---|
| oFFs unit (`png.h:690-692`) | `PNG_OFFSET_PIXEL` 0, `PNG_OFFSET_MICROMETER` 1, `PNG_OFFSET_LAST` 2 (not valid) | `png_info::offset_unit_type`. oFFs is not in png-3.md (PNG extensions) |
| pCAL equation (`png.h:695-699`) | `PNG_EQUATION_LINEAR` 0, `PNG_EQUATION_BASE_E` 1, `PNG_EQUATION_ARBITRARY` 2, `PNG_EQUATION_HYPERBOLIC` 3, `PNG_EQUATION_LAST` 4 (not valid) | `png_info::pcal_type`. Not in png-3.md |
| sCAL unit (`png.h:702-705`) | `PNG_SCALE_UNKNOWN` 0, `PNG_SCALE_METER` 1, `PNG_SCALE_RADIAN` 2, `PNG_SCALE_LAST` 3 (not valid) | `png_info::scal_unit`. Not in png-3.md |
| pHYs unit (`png.h:708-710`) | `PNG_RESOLUTION_UNKNOWN` 0, `PNG_RESOLUTION_METER` 1, `PNG_RESOLUTION_LAST` 2 (not valid) | `png_info::phys_unit_type`; the chunk's unit specifier values are 0 and 1 (png-3.md §11.3.4.3) |
| sRGB rendering intent (`png.h:713-717`) | `PNG_sRGB_INTENT_PERCEPTUAL` 0, `PNG_sRGB_INTENT_RELATIVE` 1, `PNG_sRGB_INTENT_SATURATION` 2, `PNG_sRGB_INTENT_ABSOLUTE` 3, `PNG_sRGB_INTENT_LAST` 4 (not valid) | `png_info::rendering_intent`; values 0-3 are the standard's (png-3.md §11.3.2.5) |
| text compression (`png.h:584-590`) | `PNG_TEXT_COMPRESSION_NONE_WR` -3, `_zTXt_WR` -2, `PNG_TEXT_COMPRESSION_NONE` -1, `_zTXt` 0, `PNG_ITXT_COMPRESSION_NONE` 1, `_zTXt` 2, `PNG_TEXT_COMPRESSION_LAST` 3 (not valid) | `png_text::compression` (section 4.3). `PNG_ITXT_COMPRESSION_NONE` is 1 and `PNG_ITXT_COMPRESSION_zTXt` is 2 |
| unknown-chunk location (`png.h:641-644`) | `PNG_HAVE_IHDR` 0x01, `PNG_HAVE_PLTE` 0x02, `PNG_AFTER_IDAT` 0x08 | `png_unknown_chunk::location` and bits of `png_struct::mode` (section 8.2) |

### 6.6 `PNG_TRANSFORM_*`: the high-level interface (`png.h:850-871`)

Bit masks for the `transforms` argument of `png_read_png` and `png_write_png`
(`PNG_INFO_IMAGE_SUPPORTED`, default: set). Each selects a `png_set_*` call, made by
`png_read_png` (`pngread.c:894-1030`) or `png_write_png` (`pngwrite.c:1427-1515`). When the
transform's support (`PNG_READ_*_SUPPORTED` / `PNG_WRITE_*_SUPPORTED`) has been compiled out, the call
`png_app_error`s `PNG_TRANSFORM_<NAME> not supported` instead; that cannot happen in the default build.

| Macro | Value | Read | Write |
|---|---|---|---|
| `PNG_TRANSFORM_IDENTITY` | 0x0000 | no transformation | no transformation |
| `PNG_TRANSFORM_STRIP_16` | 0x0001 | `png_set_strip_16` | not used |
| `PNG_TRANSFORM_STRIP_ALPHA` | 0x0002 | `png_set_strip_alpha` | not used |
| `PNG_TRANSFORM_PACKING` | 0x0004 | `png_set_packing` | `png_set_packing` |
| `PNG_TRANSFORM_PACKSWAP` | 0x0008 | `png_set_packswap` | `png_set_packswap` |
| `PNG_TRANSFORM_EXPAND` | 0x0010 | `png_set_expand` | not used |
| `PNG_TRANSFORM_INVERT_MONO` | 0x0020 | `png_set_invert_mono` | `png_set_invert_mono` |
| `PNG_TRANSFORM_SHIFT` | 0x0040 | `png_set_shift(png_ptr, &info_ptr->sig_bit)`, only if `PNG_INFO_sBIT` is valid (`pngread.c:973-977`) | likewise |
| `PNG_TRANSFORM_BGR` | 0x0080 | `png_set_bgr` | `png_set_bgr` |
| `PNG_TRANSFORM_SWAP_ALPHA` | 0x0100 | `png_set_swap_alpha` | `png_set_swap_alpha` |
| `PNG_TRANSFORM_SWAP_ENDIAN` | 0x0200 | `png_set_swap` | `png_set_swap` |
| `PNG_TRANSFORM_INVERT_ALPHA` | 0x0400 | `png_set_invert_alpha` | `png_set_invert_alpha` |
| `PNG_TRANSFORM_STRIP_FILLER` | 0x0800 | ignored ("we don't handle adding filler bytes") | STRIP_FILLER (as `PNG_TRANSFORM_STRIP_FILLER_BEFORE`): `png_set_filler(png_ptr, 0, PNG_FILLER_BEFORE)` |
| `PNG_TRANSFORM_STRIP_FILLER_BEFORE` | = `PNG_TRANSFORM_STRIP_FILLER` | | alias (`png.h:864`) |
| `PNG_TRANSFORM_STRIP_FILLER_AFTER` | 0x1000 | ignored | `png_set_filler(png_ptr, 0, PNG_FILLER_AFTER)`; both BEFORE and AFTER: `png_app_error` `PNG_TRANSFORM_STRIP_FILLER: BEFORE+AFTER not supported` (`pngwrite.c:1465-1482`) |
| `PNG_TRANSFORM_GRAY_TO_RGB` | 0x2000 | `png_set_gray_to_rgb` | not used |
| `PNG_TRANSFORM_EXPAND_16` | 0x4000 | `png_set_expand_16` | not used |
| `PNG_TRANSFORM_SCALE_16` | 0x8000 | `png_set_scale_16`; defined only if `~0U > 0xffffU` (`png.h:870-872`), i.e. always | not used |

On read, `png_read_png` also calls `png_set_interlace_handling` and `png_read_update_info`,
allocates `row_pointers`, calls `png_read_image` and `png_read_end` (`pngread.c:1030-1075`); it
raises `Image is too high to process with png_read_png()` when `height > PNG_UINT_32_MAX /
sizeof(png_bytep)` (`pngread.c:882-883`). The `png.h` comments name each flag "read only"/"write
only"/"read and write"; they match the table, except that `STRIP_FILLER*` are "write only" and
silently ignored on read.

### 6.7 The simplified API: `PNG_FORMAT_*`, `PNG_IMAGE_*`

All exist only under `PNG_SIMPLIFIED_READ_SUPPORTED` or `PNG_SIMPLIFIED_WRITE_SUPPORTED`
(`png.h:2913-2914`, default: both set).  They are defined between `png.h:2916` and `png.h:3421`.

**Format flags** (`png_image::format`, type `png_uint_32`; `png.h:3025-3038`):

| Macro | Value | Meaning |
|---|---|---|
| `PNG_FORMAT_FLAG_ALPHA` | 0x01U | has an alpha channel |
| `PNG_FORMAT_FLAG_COLOR` | 0x02U | colour; otherwise greyscale |
| `PNG_FORMAT_FLAG_LINEAR` | 0x04U | 2-byte linear channels; otherwise 1-byte sRGB-encoded |
| `PNG_FORMAT_FLAG_COLORMAP` | 0x08U | pixel data are byte indices into a colour map (set by `png_image_format` for palette PNGs, or by choosing a `*_COLORMAP` format) |
| `PNG_FORMAT_FLAG_BGR` | 0x10U | blue-green-red order; exists only with `PNG_FORMAT_BGR_SUPPORTED` (default: set) |
| `PNG_FORMAT_FLAG_AFIRST` | 0x20U | alpha before the colour channels; exists only with `PNG_FORMAT_AFIRST_SUPPORTED` (default: set) |
| `PNG_FORMAT_FLAG_ASSOCIATED_ALPHA` | 0x40U | alpha is associated (colour premultiplied); not part of any predefined format and not described in `png.h` beyond its definition (`png.h:3038`). `png_image_read_direct` tests it in the requested format (`pngread.c:3724-3728`: it selects `PNG_ALPHA_OPTIMIZED`) and copies it into the format given to libpng (`pngread.c:3964-3966`) *(uncertain: the full effect)* |

**Predefined formats** (`png.h:3044-3073`): single-byte sRGB formats `PNG_FORMAT_GRAY` 0,
`PNG_FORMAT_GA` 0x01 (`= FLAG_ALPHA`), `PNG_FORMAT_AG` 0x21, `PNG_FORMAT_RGB` 0x02,
`PNG_FORMAT_BGR` 0x12, `PNG_FORMAT_RGBA` 0x03, `PNG_FORMAT_ARGB` 0x23, `PNG_FORMAT_BGRA` 0x13,
`PNG_FORMAT_ABGR` 0x33; linear 2-byte formats `PNG_FORMAT_LINEAR_Y` 0x04,
`PNG_FORMAT_LINEAR_Y_ALPHA` 0x05, `PNG_FORMAT_LINEAR_RGB` 0x06, `PNG_FORMAT_LINEAR_RGB_ALPHA`
0x07; colour-mapped formats (a single-byte format plus `FLAG_COLORMAP`) `PNG_FORMAT_RGB_COLORMAP`
0x0a, `PNG_FORMAT_BGR_COLORMAP` 0x1a, `PNG_FORMAT_RGBA_COLORMAP` 0x0b,
`PNG_FORMAT_ARGB_COLORMAP` 0x2b, `PNG_FORMAT_BGRA_COLORMAP` 0x1b, `PNG_FORMAT_ABGR_COLORMAP`
0x3b. (The values were computed from the `#define`s and checked by compiling them.) Every
combination of flags is valid (`png.h:3004-3010`). The comments of `png.h` contradict each other on
alpha: one paragraph says the 8-bit colour channels are not premultiplied, another that alpha is
always "returned as an associated alpha channel" (`png.h:2966-2990`). The read code premultiplies
only for linear formats (`PNG_ALPHA_STANDARD`) and uses `PNG_ALPHA_PNG` for the 8-bit ones unless
`PNG_FORMAT_FLAG_ASSOCIATED_ALPHA` was requested (`pngread.c:3703-3728`).

**Sample and image size macros.** `fmt` is a `png_uint_32` format; `image` is an lvalue
`png_image`. All results are `png_uint_32`-typed unsigned arithmetic (`png_uint_32` operands, int
constants), so they wrap modulo 2^32 and **cannot be used safely on untrusted dimensions**:

| Macro | Exact expansion (`png.h`) | Value / overflow |
|---|---|---|
| `PNG_IMAGE_SAMPLE_CHANNELS` `(fmt)` (3093) | `(((fmt)&(PNG_FORMAT_FLAG_COLOR|PNG_FORMAT_FLAG_ALPHA))+1)` | 1..4; ignores `COLORMAP` |
| `PNG_IMAGE_SAMPLE_COMPONENT_SIZE` `(fmt)` (3097) | `((((fmt) & PNG_FORMAT_FLAG_LINEAR) >> 2)+1)` | 1 or 2 bytes |
| `PNG_IMAGE_SAMPLE_SIZE` `(fmt)` (3103) | `(PNG_IMAGE_SAMPLE_CHANNELS(fmt) * PNG_IMAGE_SAMPLE_COMPONENT_SIZE(fmt))` | 1..8 bytes: one pixel, or one colour-map entry |
| `PNG_IMAGE_MAXIMUM_COLORMAP_COMPONENTS` `(fmt)` (3110) | `(PNG_IMAGE_SAMPLE_CHANNELS(fmt) * 256)` | components of a full colour map |
| `PNG_IMAGE_PIXEL_` `(test,fmt)` (3126) | `(((fmt)&PNG_FORMAT_FLAG_COLORMAP)?1:test(fmt))` | helper: 1 for colour-mapped formats |
| `PNG_IMAGE_PIXEL_CHANNELS` `(fmt)` (3129), `PNG_IMAGE_PIXEL_COMPONENT_SIZE(fmt)` (3135), `PNG_IMAGE_PIXEL_SIZE(fmt)` (3141) | `PNG_IMAGE_PIXEL_(PNG_IMAGE_SAMPLE_CHANNELS,fmt)`, `...(PNG_IMAGE_SAMPLE_COMPONENT_SIZE,fmt)`, `...(PNG_IMAGE_SAMPLE_SIZE,fmt)` | 1 for colour-mapped |
| `PNG_IMAGE_ROW_STRIDE` `(image)` (3145) | `(PNG_IMAGE_PIXEL_CHANNELS((image).format) * (image).width)` | components per row; **wraps mod 2^32**: for `PNG_FORMAT_RGBA` and `width = 0x40000000` it is 0 (checked by compiling it). libpng refuses such images: `png_image_finish_read` requires `width <= 0x7fffffff / channels` (`pngread.c:4107`) else `row_stride too large` (`pngread.c:4196`); the write side errors `image row stride too large` (`pngwrite.c:2024-2053`) |
| `PNG_IMAGE_BUFFER_SIZE` `(image, row_stride)` (3157) | `(PNG_IMAGE_PIXEL_COMPONENT_SIZE((image).format)*(image).height*(row_stride))` | bytes; wraps mod 2^32; `png_image_finish_read` guards with `height <= 0xffffffff / component_size / |row_stride|` else `image too large` (`pngread.c:4144`, `pngread.c:4186`); the write side `memory image too large` (`pngwrite.c:2045`) |
| `PNG_IMAGE_SIZE` `(image)` (3166) | `PNG_IMAGE_BUFFER_SIZE(image, PNG_IMAGE_ROW_STRIDE(image))` | bytes of the minimal-stride image |
| `PNG_IMAGE_COLORMAP_SIZE` `(image)` (3172) | `(PNG_IMAGE_SAMPLE_SIZE((image).format) * (image).colormap_entries)` | bytes of the colour map; for a non-colour-map format "a size for 256 entries" only if `colormap_entries` is 256 (the comment at `png.h:3174-3178` is looser than the expansion) |
| `PNG_IMAGE_DATA_SIZE` `(image)` (3383) | `(PNG_IMAGE_SIZE(image)+(image).height)` | uncompressed PNG bytes (one filter byte per row); wraps; may overflow before `PNG_IMAGE_SIZE` does when the image approaches 2^30 in a dimension (`png.h:3387-3393`) |
| `PNG_ZLIB_MAX_SIZE` `(b)` (3394), defined only `#ifndef PNG_ZLIB_MAX_SIZE` | `((b)+(((b)+7U)>>3)+(((b)+63U)>>6)+11U)` | upper bound on deflate output for `b` bytes (`deflateBound`) |
| `PNG_IMAGE_COMPRESSED_SIZE_MAX` `(image)` (3403) | `PNG_ZLIB_MAX_SIZE((png_alloc_size_t)PNG_IMAGE_DATA_SIZE(image))` | the cast is after `PNG_IMAGE_DATA_SIZE` has wrapped |
| `PNG_IMAGE_PNG_SIZE_MAX_` `(image, image_size)` (3407) | `((8U+25U+16U+44U+12U+(((image).format&PNG_FORMAT_FLAG_COLORMAP)?12U+3U*(image).colormap_entries+(((image).format&PNG_FORMAT_FLAG_ALPHA)?12U+(image).colormap_entries:0U):0U)+12U)+(12U*((image_size)/PNG_ZBUF_SIZE))+(image_size))` | signature 8 + IHDR 25 + gAMA 16 + cHRM 44 + IEND 12 + (PLTE/tRNS) + 12 + IDAT headers `12 * (image_size / PNG_ZBUF_SIZE)` + data; `PNG_ZBUF_SIZE` is 8192 in the default `pnglibconf.h` |
| `PNG_IMAGE_PNG_SIZE_MAX` `(image)` (3420) | `PNG_IMAGE_PNG_SIZE_MAX_(image, PNG_IMAGE_COMPRESSED_SIZE_MAX(image))` | upper bound on the whole PNG stream |

The size macros evaluate `image` and `fmt` more than once. `fmt` must not have side effects.

**Image flags** (`png_image::flags`; `png.h:3185-3201`): `PNG_IMAGE_FLAG_COLORSPACE_NOT_sRGB` 0x01
(the RGB values do not correspond to the sRGB primaries; set on read for colour images by
`png_image_read_header`, honoured on write), `PNG_IMAGE_FLAG_FAST` 0x02 (write: faster, larger;
`pngwrite.c:2173`), `PNG_IMAGE_FLAG_16BIT_sRGB` 0x04 (read: treat 16-bit data without gAMA/sRGB as
sRGB; the application must set it **after** `png_image_begin_read_*`, which zeroes `flags`).

**Status:** `PNG_IMAGE_WARNING` 1 and `PNG_IMAGE_ERROR` 2 (`png.h:2939-2940`) are the low two bits of
`png_image::warning_or_error`; `PNG_IMAGE_FAILED(png_cntrl)` is
`((((png_cntrl).warning_or_error)&0x03)>1)` (`png.h:2950`), true for 2 and 3. Its parameter is the
`png_image` itself, not a pointer.

### 6.8 CRC actions, filter flags, error actions, gamma, alpha, background, unknown-chunk handling, options

**`PNG_CRC_*`** (`png.h:1501-1506`), arguments of `png_set_crc_action(png_ptr, crit_action,
ancil_action)` (`pngrtran.c:55-105`). They set the `PNG_FLAG_CRC_*` bits of `png_struct::flags`
(section 8.3) that `png_crc_error`/`png_crc_finish_critical` read (`pngrutil.c:240-300`,
`pngrutil.c:330-352`):

| Macro | Value | Critical chunk | Ancillary chunk | Flags set |
|---|---|---|---|---|
| `PNG_CRC_DEFAULT` | 0 | error/quit | warn/discard | (flag group cleared) |
| `PNG_CRC_ERROR_QUIT` | 1 | error/quit | error/quit | critical: cleared; ancillary: `NOWARN` |
| `PNG_CRC_WARN_DISCARD` | 2 | invalid: `png_warning` `Can't discard critical data on CRC error`, then as ERROR_QUIT | warn/discard | critical: cleared; ancillary: cleared (same as DEFAULT) |
| `PNG_CRC_WARN_USE` | 3 | warn/use data | warn/use data | `USE` |
| `PNG_CRC_QUIET_USE` | 4 | quiet/use data (no CRC computed) | quiet/use data (no CRC computed) | critical: `USE|IGNORE`; ancillary: `USE|NOWARN` |
| `PNG_CRC_NO_CHANGE` | 5 | leave the setting | leave the setting | unchanged |

Any other value acts as `PNG_CRC_DEFAULT` (the `default:` label). The CRC error itself is
`png_chunk_warning(png_ptr, "CRC error")` or `png_chunk_error(png_ptr, "CRC error")`
(`pngrutil.c:343-352`). In the default build the CRC of an ancillary chunk is checked and a bad one
makes the chunk be dropped with a warning; a bad CRC of a critical chunk is an error. The standard
leaves the reaction to decoders (png-3.md §4.10; CRC algorithm png-3.md §5.5).

**Filter flags and values** (`png.h:1529-1546`, under `PNG_WRITE_SUPPORTED`). *Flags* for
`png_set_filter`: `PNG_NO_FILTERS` 0x00, `PNG_FILTER_NONE` 0x08, `PNG_FILTER_SUB` 0x10,
`PNG_FILTER_UP` 0x20, `PNG_FILTER_AVG` 0x40, `PNG_FILTER_PAETH` 0x80 (each is `1 << (type + 3)`, so
that the flags cannot be confused with the filter type bytes 0-4), `PNG_FAST_FILTERS` =
`NONE|SUB|UP` (0x38), `PNG_ALL_FILTERS` = `PNG_FAST_FILTERS | AVG | PAETH` (0xf8). *Values*, the
filter-type byte that begins each scanline (png-3.md §9.2): `PNG_FILTER_VALUE_NONE` 0,
`PNG_FILTER_VALUE_SUB` 1, `PNG_FILTER_VALUE_UP` 2, `PNG_FILTER_VALUE_AVG` 3,
`PNG_FILTER_VALUE_PAETH` 4, `PNG_FILTER_VALUE_LAST` 5 (not a valid value; also the size bound of
`png_struct::read_filter`, which has `PNG_FILTER_VALUE_LAST-1` entries, `pngstruct.h:461-463`). The
reader tests `row_buf[0]` against `PNG_FILTER_VALUE_NONE` and `PNG_FILTER_VALUE_LAST`
(`pngread.c:450-456`, `pngpread.c:621-627`) and an out-of-range value gives
`png_error` `bad adaptive filter value`. Filter heuristics (deprecated, "no longer used",
`png.h:1562-1566`): `PNG_FILTER_HEURISTIC_DEFAULT` 0, `PNG_FILTER_HEURISTIC_UNWEIGHTED` 1, `PNG_FILTER_HEURISTIC_WEIGHTED` 2, `PNG_FILTER_HEURISTIC_LAST` 3 (not
valid).

**`png_set_rgb_to_gray` error actions** (`PNG_READ_RGB_TO_GRAY_SUPPORTED`; `png.h:1116-1119`):
`PNG_ERROR_ACTION_NONE` 1, `PNG_ERROR_ACTION_WARN` 2, `PNG_ERROR_ACTION_ERROR` 3 (what to do when a
pixel with red, green and blue different is met); `PNG_RGB_TO_GRAY_DEFAULT` is `(-1)`, meaning
"use the default coefficient" for the `red`/`green` arguments. `png_set_rgb_to_gray_fixed` maps the
three actions to `PNG_RGB_TO_GRAY_WARN`/`_ERR` bits of `transformations` (`pngrtran.c:1059-1068`).

**Filler position** (`png.h:1293-1294`, `PNG_READ_FILLER_SUPPORTED` or `PNG_WRITE_FILLER_SUPPORTED`):
`PNG_FILLER_BEFORE` 0, `PNG_FILLER_AFTER` 1, the `flags` argument of `png_set_filler` and
`png_set_add_alpha`; `AFTER` sets `PNG_FLAG_FILLER_AFTER` (`pngtrans.c:224-228`).

**Gamma** (`png.h:1189-1192`, with `PNG_GAMMA_SUPPORTED` or `PNG_READ_ALPHA_MODE_SUPPORTED`):
`PNG_DEFAULT_sRGB` -1 ("sRGB gamma and colour space"), `PNG_GAMMA_MAC_18` -2 (old Mac 1.8),
`PNG_GAMMA_sRGB` 220000 (gamma 2.2 as fixed point: "Television standards - matches sRGB gamma"),
`PNG_GAMMA_LINEAR` = `PNG_FP_1` (100000). `png_set_alpha_mode_fixed` maps `PNG_DEFAULT_sRGB` (and
`PNG_FP_1 / PNG_DEFAULT_sRGB`) to the sRGB gamma and `PNG_GAMMA_MAC_18` likewise (`pngrtran.c:286-296`).
`PNG_GAMMA_THRESHOLD` is `(PNG_GAMMA_THRESHOLD_FIXED*.00001)` (`png.h:1392`, a `double` expression,
0.05 with the configured `PNG_GAMMA_THRESHOLD_FIXED` of 5000); `png_gamma_significant` treats
a gamma within that distance of `PNG_FP_1` as insignificant (`png.c:2923-2924`). It exists under
`PNG_READ_GAMMA_SUPPORTED`.

**Alpha modes** (`png_set_alpha_mode`, `png.h:1172-1177`): `PNG_ALPHA_PNG` 0 (the PNG standard's
composition: decode, composite, encode), `PNG_ALPHA_STANDARD` 1 = `PNG_ALPHA_ASSOCIATED` 1 =
`PNG_ALPHA_PREMULTIPLIED` 1 (Porter-Duff, colour channels premultiplied), `PNG_ALPHA_OPTIMIZED` 2
(`PNG` for opaque pixels, otherwise `STANDARD`), `PNG_ALPHA_BROKEN` 3 (the alpha channel is gamma
encoded; kept only for broken workflows). `png_set_alpha_mode_fixed` maps them to the
`PNG_COMPOSE`, `PNG_ENCODE_ALPHA`, `PNG_FLAG_OPTIMIZE_ALPHA` bits (`pngrtran.c:401-432`).

**Background gamma codes** (`png.h:1359-1362`, `PNG_READ_BACKGROUND_SUPPORTED`):
`PNG_BACKGROUND_GAMMA_UNKNOWN` 0, `PNG_BACKGROUND_GAMMA_SCREEN` 1, `PNG_BACKGROUND_GAMMA_FILE` 2, `PNG_BACKGROUND_GAMMA_UNIQUE` 3, the `background_gamma_code`
of `png_set_background`. `UNKNOWN` makes `png_set_background_fixed` warn `Application must supply a
known background gamma` and return without doing anything (`pngrtran.c:151-155`).

**Unknown-chunk handling** (`png.h:2583-2587`), the `keep` argument of
`png_set_keep_unknown_chunks`: `PNG_HANDLE_CHUNK_AS_DEFAULT` 0 (use the default for the chunk),
`PNG_HANDLE_CHUNK_NEVER` 1 (discard), `PNG_HANDLE_CHUNK_IF_SAFE` 2 (keep if the chunk is safe to
copy), `PNG_HANDLE_CHUNK_ALWAYS` 3 (keep), `PNG_HANDLE_CHUNK_LAST` 4 (not valid). The values are also
stored in `png_struct::unknown_default` and `chunk_list` (section 8).

**`png_set_option`** (`PNG_SET_OPTION_SUPPORTED`, default: set; `png.h:3462-3499`): `PNG_OPTION_*`
return values `PNG_OPTION_UNSET` 0, `PNG_OPTION_INVALID` 1, `PNG_OPTION_OFF` 2, `PNG_OPTION_ON` 3;
options are even numbers below `PNG_OPTION_NEXT` (16), each a two-bit field of
`png_struct::options` (`png.c:3769-3784`). Defined in the default build: `PNG_MAXIMUM_INFLATE_WINDOW`
2 (read: use the maximum zlib window, `pngrutil.c:464-466`) and `PNG_SKIP_sRGB_CHECK_PROFILE` 4,
which **no code in `upstream/*.c` references** (`png.h:3465`). The SIMD options
(`PNG_ARM_NEON` 0, `PNG_MIPS_MSA` 6, `PNG_IGNORE_ADLER32` 8, `PNG_POWERPC_VSX` 10, `PNG_MIPS_MMI` 12,
`PNG_RISCV_RVV` 14) exist only when the matching `*_API_SUPPORTED` macro is defined, which none is
in the default build (`scripts/pnglibconf.h.prebuilt:19-20,24,45-48,51-52`);
`PNG_IGNORE_ADLER32` needs `PNG_DISABLE_ADLER32_CHECK_SUPPORTED`.

### 6.9 Interlace pass macros (`png.h:2678-2734`)

Always defined, even without libpng's interlace support, "so that if libpng interlace handling is
turned off the macros may be used to handle interlaced images" (`png.h:2672-2676`).
`PNG_INTERLACE_ADAM7_PASSES` is 7. `pass` is 0-6 (the standard numbers passes 1-7, png-3.md §8.1,
png-3.md §4.6.1); arguments are evaluated several times, and the arithmetic is `int`.

| Macro (exact expansion) | Meaning |
|---|---|
| `PNG_PASS_START_ROW` `(pass)` = `(((1&~(pass))<<(3-((pass)>>1)))&7)` | first row (0-7) of the 8x8 tile in this pass |
| `PNG_PASS_START_COL` `(pass)` = `(((1& (pass))<<(3-(((pass)+1)>>1)))&7)` | first column |
| `PNG_PASS_ROW_OFFSET` `(pass)` = `((pass)>2?(8>>(((pass)-1)>>1)):8)` | distance between rows of the pass |
| `PNG_PASS_COL_OFFSET` `(pass)` = `(1<<((7-(pass))>>1))` | distance between columns |
| `PNG_PASS_ROW_SHIFT` `(pass)` = `((pass)>2?(8-(pass))>>1:3)` | log2 of `ROW_OFFSET` |
| `PNG_PASS_COL_SHIFT` `(pass)` = `((pass)>1?(7-(pass))>>1:3)` | log2 of `COL_OFFSET` |
| `PNG_PASS_ROWS` `(height, pass)` = `(((height)+(((1<<PNG_PASS_ROW_SHIFT(pass))-1)-PNG_PASS_START_ROW(pass)))>>PNG_PASS_ROW_SHIFT(pass))` | rows of the pass's reduced image; may be non-zero while the other dimension is zero, so the sub-image can still be empty |
| `PNG_PASS_COLS` `(width, pass)` = the same with `COL` | columns of the reduced image |
| `PNG_ROW_FROM_PASS_ROW` `(y_in, pass)` = `(((y_in)<<PNG_PASS_ROW_SHIFT(pass))+PNG_PASS_START_ROW(pass))` | row in the full image |
| `PNG_COL_FROM_PASS_COL` `(x_in, pass)` = `(((x_in)<<PNG_PASS_COL_SHIFT(pass))+PNG_PASS_START_COL(pass))` | column in the full image |
| `PNG_PASS_MASK` `(pass,off)` = `( ((0x110145AF>>(((7-(off))-(pass))<<2)) & 0xF) | ((0x01145AF0>>(((7-(off))-(pass))<<2)) & 0xF0))` | bit mask, bit `i` set when row (`off` = 0) or column (`off` = 1) `i` of the 8x8 tile is in the pass |
| `PNG_ROW_IN_INTERLACE_PASS` `(y, pass)` = `((PNG_PASS_MASK(pass,0) >> ((y)&7)) & 1)` | 0/1 |
| `PNG_COL_IN_INTERLACE_PASS` `(x, pass)` = `((PNG_PASS_MASK(pass,1) >> ((x)&7)) & 1)` | 0/1 |

Values for pass 0-6 (computed by compiling the macros and compared with the 8x8 pattern of
png-3.md §8.1):

| pass | start row | start col | row offset | col offset | row shift | col shift | row mask | col mask |
|---|---|---|---|---|---|---|---|---|
| 0 | 0 | 0 | 8 | 8 | 3 | 3 | 0x01 | 0x01 |
| 1 | 0 | 4 | 8 | 8 | 3 | 3 | 0x01 | 0x10 |
| 2 | 4 | 0 | 8 | 4 | 3 | 2 | 0x10 | 0x11 |
| 3 | 0 | 2 | 4 | 4 | 2 | 2 | 0x11 | 0x44 |
| 4 | 2 | 0 | 4 | 2 | 2 | 1 | 0x44 | 0x55 |
| 5 | 0 | 1 | 2 | 2 | 1 | 1 | 0x55 | 0xaa |
| 6 | 1 | 0 | 2 | 1 | 1 | 0 | 0xaa | 0xff |

The reader's own table of the same data is private; `png_ptr->pass` counts 0-6.

### 6.10 `free_me` masks, data-freer codes, I/O state

**`png_free_data` masks and `png_info::free_me`** (`png.h:1834-1853`; type `png_uint_32`): `PNG_FREE_HIST`
0x0008, `PNG_FREE_ICCP` 0x0010, `PNG_FREE_SPLT` 0x0020, `PNG_FREE_ROWS` 0x0040, `PNG_FREE_PCAL`
0x0080, `PNG_FREE_SCAL` 0x0100, `PNG_FREE_UNKN` 0x0200 (only with
`PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED`), `PNG_FREE_PLTE` 0x1000, `PNG_FREE_TRNS` 0x2000,
`PNG_FREE_TEXT` 0x4000, `PNG_FREE_EXIF` 0x8000, `PNG_FREE_ALL` 0xffff, `PNG_FREE_MUL` 0x4220
(`SPLT|TEXT|UNKN`, the chunks that may occur more than once). `0x0400` was `PNG_FREE_LIST`, removed in
1.6.0. A bit in `png_info::free_me` means libpng owns that allocation and `png_free_data` will free it.
The setters set the bit (`pngset.c:354`, `pngset.c:429`, `pngset.c:551`, ...).
**Discrepancy:** `png.h:1837` calls them flags for "`png_ptr->free_me` and `info_ptr->free_me`", but
nothing in the C sources reads or writes `png_struct::free_me`; `png_data_freer` changes only
`info_ptr->free_me` (`png.c:463-478`). `PNG_DESTROY_WILL_FREE_DATA` and `PNG_SET_WILL_FREE_DATA` are 1,
`PNG_USER_WILL_FREE_DATA` is 2: the `freer` argument of `png_data_freer`; 1 ORs the mask into
`free_me`, 2 clears it, anything else is `png_error` `Unknown freer parameter in png_data_freer`
(`png.c:463-478`).

**I/O state** (`PNG_IO_STATE_SUPPORTED`, default: set; `png.h:2663-2671`): bits returned by
`png_get_io_state`: operation `PNG_IO_NONE` 0x0000, `PNG_IO_READING` 0x0001, `PNG_IO_WRITING`
0x0002 (mask `PNG_IO_MASK_OP` 0x000f); location `PNG_IO_SIGNATURE` 0x0010, `PNG_IO_CHUNK_HDR` 0x0020,
`PNG_IO_CHUNK_DATA` 0x0040, `PNG_IO_CHUNK_CRC` 0x0080 (mask `PNG_IO_MASK_LOC` 0x00f0). The reader
stores `PNG_IO_READING | <location>` in `png_struct::io_state` immediately before each `png_read_data`
for the signature (`pngrutil.c:128`), chunk header (`pngrutil.c:189`), chunk data (`pngrutil.c:218`)
and CRC (`pngrutil.c:285`), so a read callback can ask where it is.

### 6.11 Function-like macros of `png.h`

All are evaluated in the caller's translation unit. None checks overflow; arithmetic is done in the
types named below and wraps (unsigned) or is implementation-defined (signed narrowing).

**`PNG_get_uint_32(buf)`, `PNG_get_uint_16(buf)`, `PNG_get_int_32(buf)`** (`png.h:2822-2839`). These
exist only if `PNG_USE_READ_MACROS` is defined (`png.h:2817`; section 6.12 says when). `buf` is a
pointer to `png_byte`-like data; it is **evaluated several times** (4, 2 and 5 times respectively), so
it must not have side effects.
- `PNG_get_uint_32`: `((png_uint_32)buf[0]<<24) + ((png_uint_32)buf[1]<<16) + ((png_uint_32)buf[2]<<8) + (png_uint_32)buf[3]`,
  big-endian, result `png_uint_32`, never overflows (every byte contributes disjoint bits).
  `buf` elements are read through `*(buf)` without a cast, so a pointer to a *signed* `char` would
  sign-extend; libpng's own callers pass `png_bytep`/`png_const_bytep`.
- `PNG_get_uint_16`: `(png_uint_16)(((unsigned int)buf[0] << 8) + (unsigned int)buf[1])`, result `png_uint_16`.
  Versions 1.4.0 to 1.4.4 returned `png_uint_32` (comment at `png.h:2827-2829`).
- `PNG_get_int_32`: `((png_int_32)((*(buf) & 0x80) ? -((png_int_32)(((png_get_uint_32(buf)^0xffffffffU)+1U)&0x7fffffffU)) : (png_int_32)png_get_uint_32(buf)))`.
  If the top bit of `buf[0]` is clear the result is the unsigned value cast to `png_int_32` (0..2^31-1).
  If it is set the result is minus the two's-complement magnitude masked to 31 bits, so the value
  `0x80000000` (INT32_MIN) gives magnitude `0x80000000 & 0x7fffffff` = 0, i.e. **0**, not -2^31
  (compiled and run in this session; the function in `pngrutil.c` gives the same, section 9).
  The macro refers to the lowercase `png_get_uint_32`, which is itself the macro unless `PNG_PREFIX`
  is defined.

**`png_get_uint_32`, `png_get_uint_16`, `png_get_int_32`** (`png.h:2845-2847`): when `PNG_USE_READ_MACROS`
is defined and `PNG_PREFIX` is not, these are `#define`d to the upper-case macros, so the same name is
a macro in the application but a function (exported by the library, `PNG_READ_INT_FUNCTIONS_SUPPORTED`)
elsewhere. With `PNG_PREFIX` and without `PNG_USE_READ_MACROS`, `PNG_get_*` are defined as the
parenthesised function name (`png.h:2852-2854`). Without `PNG_PREFIX` and without `PNG_USE_READ_MACROS`
the upper-case names are not defined at all.

**`png_composite(composite, fg, alpha, bg)`** and **`png_composite_16(composite, fg, alpha, bg)`**
(`png.h:2736-2782`). Defined unconditionally; the form is selected by `PNG_READ_COMPOSITE_NODIV_SUPPORTED` (default: **set**,
`scripts/pnglibconf.h.prebuilt:60`). Blends `fg` over `bg` with opacity `alpha` (0..255, or 0..65535 for
`_16`) and stores into the lvalue `composite`.
- No-division form (default build): `png_composite` is a *braced block* (`png.h:2751-2758`) that computes
  `png_uint_16 temp = fg*alpha + bg*(255-alpha) + 128` (all operands cast to `png_uint_16`) and stores
  `(png_byte)(((temp + (temp>>8)) >> 8) & 0xff)`. `png_composite_16` (`png.h:2760-2766`) does the same in
  `png_uint_32` with 65535, rounding constant 32768 and shift 16, storing `(png_uint_16)(0xffff & ...)`.
  Because it is a `{ ... }` block, `png_composite(a,b,c,d);` followed by `else` is a syntax error
  (the extra `;` ends the `if`).
- Division form (`PNG_NO_READ_COMPOSITE_NODIV` / unset): a single expression
  `(composite) = (png_byte)(0xff & ((fg*alpha + bg*(255-alpha) + 127) / 255))` (`png.h:2771-2775`), and
  the 16-bit one with 65535 and 32767 (`png.h:2777-2781`). This is an expression statement, usable
  without braces.
- Overflow: for in-range inputs (`fg`, `bg`, `alpha` in 0..255 resp. 0..65535) the sum is at most
  `255*255 + 128` = 65153 < 65536, and at most `65535*65535 + 32768` < 2^32, so neither form overflows.
  Out-of-range arguments are cast to `png_uint_16`/`png_uint_32` and wrap (the 8-bit result is then
  not a meaningful blend). The arguments are evaluated more than once.
- Both forms differ slightly in rounding: the divide form uses 127, the no-divide 128 plus the
  `(temp + (temp>>8))>>8` approximation of `/255`; they can differ by 1 for some inputs *(uncertain: not
  exhaustively compared)*.

**`png_check_sig(sig, n)`** (`png.h:940`): `(png_sig_cmp((sig), 0, (n)) == 0)`; 1 if the first `n` bytes
of `sig` equal the PNG signature, so `png_check_sig` is *true* for a valid signature while `png_sig_cmp`
returns 0. Marked DEPRECATED in a comment only. `sig` and `n` are evaluated once each.

**`png_jmpbuf(png_ptr)`** (`png.h:973-977`). With `PNG_SETJMP_SUPPORTED` (default: set,
`scripts/pnglibconf.h.prebuilt:113`) it expands to `(*png_set_longjmp_fn((png_ptr), longjmp, (sizeof (jmp_buf))))`,
an lvalue of type `jmp_buf`: the one built into the struct, or a `png_malloc_warn` allocation when the
application's `jmp_buf` is larger than the library's. `png_set_longjmp_fn` returns NULL, so the
dereference crashes, on an out-of-memory failure (`pngerror.c:571-573`) or if a `jmp_buf` was already
set up with a different size (`pngerror.c:598-601`, warning "Application jmp_buf size changed"). Without `PNG_SETJMP_SUPPORTED` it expands to the
undeclared identifier `LIBPNG_WAS_COMPILED_WITH__PNG_NO_SETJMP`, deliberately a compile error.
`png_ptr` is evaluated once, and `<setjmp.h>` must be included first.

**`png_image_write_get_memory_size(image, size, convert_to_8_bit, buffer, row_stride, colormap)`**
(`png.h:3364-3367`): `png_image_write_to_memory(&(image), 0, &(size), convert_to_8_bit, buffer, row_stride, colormap)`,
that is, a write to a NULL `memory` pointer to learn the size. `image` and `size` must be lvalues
(their address is taken); `size` need not be initialized (comment `png.h:3368-3373`). Declared
only with `PNG_SIMPLIFIED_WRITE_SUPPORTED` (`png.h:3285`); unlike `png_image_write_to_file` it does not
need `PNG_SIMPLIFIED_WRITE_STDIO_SUPPORTED`.

**`PNG_ROWBYTES(pixel_bits, width)`** (private, `pngpriv.h:754-757`):
`(pixel_bits) >= 8 ? (size_t)width * ((size_t)pixel_bits >> 3) : (((size_t)width * (size_t)pixel_bits) + 7) >> 3`.
Computed in `size_t`; wraps on overflow, so callers must bound `width` first (`PNG_UINT_31_MAX` and the
user width/height limits do this on 64-bit; on a 32-bit `size_t` a 16-bit RGBA row of width 2^29 wraps
*(uncertain: depends on caller checks I did not trace)*). Evaluates `width` once on each branch but
`pixel_bits` up to twice.

### 6.12 Linkage, calling-convention and attribute macros (`pngconf.h`)

These control how declarations in `png.h` are spelled. All default as shown unless the compiler or
build predefines them; none changes run-time behaviour except calling convention.

- **`PNGARG`**`(arglist)` (`pngconf.h:93`): `arglist`. Pre-1.6 prototype protector, deprecated; no effect.
- **`PNG_CONST`** (`pngconf.h:63`): `const`, "backward compatibility only"; `PNG_NO_CONST` is no longer honoured.
- **`PNGCAPI`, `PNGCBAPI`, `PNGAPI`** (`pngconf.h:241-249`): calling conventions for C-library-style functions,
  callbacks and API functions. Each defaults to empty (`PNGCAPI`), `PNGCAPI` (`PNGCBAPI`) and `PNGCAPI`
  (`PNGAPI`), so on a normal Unix build all three are empty. On Windows/x86 and OS/2 the
  compiler-specific block (`pngconf.h:186-235`) sets `__cdecl`/`__stdcall`/`_System` depending on `PNG_API_RULE`;
  the default build's `PNG_API_RULE` is 0 (`scripts/pnglibconf.h.prebuilt:206`).
- **`PNG_FUNCTION`**`(type, name, args, attributes)` (`pngconf.h:274`): `attributes type name args`.
  Used for definitions such as `png_create_read_struct` (`pngread.c:24`).
- **`PNG_EXPORT_TYPE`**`(type)` (`pngconf.h:278`): `PNG_IMPEXP type`.
- **`PNG_EXPORTA`**`(ordinal, type, name, args, attributes)` (`pngconf.h:287-289`):
  `PNG_FUNCTION(PNG_EXPORT_TYPE(type), (PNGAPI name), args, PNG_LINKAGE_API attributes)`. The ordinal is discarded
  by the compiler and used only by the `scripts/*.dfn` symbol-list generators.
- **`PNG_EXPORT`**`(ordinal, type, name, args)` (`pngconf.h:297-298`): `PNG_EXPORTA(..., PNG_EMPTY)`.
  Every public function in `png.h` is declared this way, so the ordinals (1 to 259) identify exported symbols.
- **`PNG_EMPTY`** (`pngconf.h:295`): an empty comment, a non-empty macro argument for C90.
- **`PNG_REMOVED`**`(ordinal, type, name, args, attributes)` (`pngconf.h:302`): expands to nothing; marks
  removed API in `png.h` while retaining the ordinal.
- **`PNG_CALLBACK`**`(type, name, args)` (`pngconf.h:306`): `type (PNGCBAPI name) args`; the form of every
  callback typedef in section 2.
- **`PNG_FP_EXPORT(ordinal, type, name, args)`** (`pngconf.h:437-438`): `PNG_EXPORT(...);` with
  `PNG_FLOATING_POINT_SUPPORTED` (default set), else nothing (`pngconf.h:440`). **`PNG_FIXED_EXPORT`**
  (`pngconf.h:445-446`): the same for `PNG_FIXED_POINT_SUPPORTED` (default set).
- **`PNG_PEDANTIC_WARNINGS_SUPPORTED`** (`pngconf.h:318`): defined unless `PNG_NO_PEDANTIC_WARNINGS`;
  enables the compiler-attribute macros below.
- **`PNG_USE_RESULT`**, **`PNG_NORETURN`**, **`PNG_ALLOCATED`**, **`PNG_DEPRECATED`**, **`PNG_PRIVATE`**,
  **`PNG_RESTRICT`**: with clang, or GCC (`PNG_ALLOCATED`, `PNG_DEPRECATED` and `PNG_PRIVATE` need GCC >= 3, `PNG_RESTRICT` GCC >= 3.1) they are `__attribute__((__warn_unused_result__))`,
  `__noreturn__`, `__malloc__`, `__deprecated__`, an `unavailable`/`deprecated` message, and `__restrict`
  (`pngconf.h:330-352` for clang, `pngconf.h:355-381` for GCC); with MSVC >= 13.0 `__declspec(noreturn)`, `__declspec(restrict)` (>= 14.0),
  `__declspec(deprecated)`, `__restrict`, and `PNG_USE_RESULT` empty (`pngconf.h:384-411`); otherwise (or without `PNG_PEDANTIC_WARNINGS_SUPPORTED`) they
  are empty (`pngconf.h:417-432`). They only affect diagnostics and optimisation. `png_error`/`png_chunk_error`
  carry `PNG_NORETURN`, so code after them is dead.
- **`PNG_USE_READ_MACROS`** (`pngconf.h:70-77`): selects the inline `PNG_get_*` macros (section 6.11) over library calls.
  Defined if the library lacks `PNG_READ_INT_FUNCTIONS_SUPPORTED` (default build: has it), or, unless the application
  defines `PNG_NO_USE_READ_MACROS`, if `PNG_DEFAULT_READ_MACROS` is non-zero (default build: **1**,
  `scripts/pnglibconf.h.prebuilt:207`). So in the default build an application that includes `png.h` gets
  the macros.
- **`PNG_READ_16_TO_8_SUPPORTED`** (`png.h:1372`): alias for `PNG_READ_STRIP_16_TO_8_SUPPORTED`, defined inside
  that `#ifdef` (name before 1.5.4); default build: set.

## 7. `pnglibconf.h`: configuration macros

`pnglibconf.h` is generated from `scripts/pnglibconf.dfa` (or copied from
`scripts/pnglibconf.h.prebuilt`, see section 0) and lists one `#define PNG_<name>_SUPPORTED` per
enabled option, then a block of `settings`. A disabled option appears in the file as
`/*#undef PNG_<name>_SUPPORTED*/` and the macro is simply not defined. The file is not part of
`upstream/`; the line numbers below into `scripts/pnglibconf.h.prebuilt` and `scripts/pnglibconf.dfa` are
those of the vendored copies. The **default build** (section 0) defines every option below
except those marked **unset**: `PNG_ARM_NEON_API_SUPPORTED`, `PNG_ARM_NEON_CHECK_SUPPORTED`,
`PNG_BENIGN_WRITE_ERRORS_SUPPORTED`, `PNG_DISABLE_ADLER32_CHECK_SUPPORTED`, `PNG_ERROR_NUMBERS_SUPPORTED`,
`PNG_MIPS_MMI_API_SUPPORTED`, `PNG_MIPS_MMI_CHECK_SUPPORTED`, `PNG_MIPS_MSA_API_SUPPORTED`,
`PNG_MIPS_MSA_CHECK_SUPPORTED`, `PNG_POWERPC_VSX_API_SUPPORTED`, `PNG_POWERPC_VSX_CHECK_SUPPORTED`.
(With `-DPNG_HARDWARE_OPTIMIZATIONS=OFF` the architecture-specific ones stay unset; on x86 the
Intel SSE options are *not* in `pnglibconf.h` at all in 1.6.59 beyond what the dfa lists
*(uncertain: not checked against a full x86 CMake configure)*.)

### 7.1 Settings (`scripts/pnglibconf.h.prebuilt:205-231`)

Values in the default build. All are plain `#define`s with a value; each can be overridden at build time
(the dfa's `setting` mechanism).

| Macro | Value | Meaning and use |
|---|---|---|
| `PNG_API_RULE` | 0 | Calling-convention rule (the values are documented at `pngconf.h:115-122`; see section 6.12 for `PNGAPI` and `PNGCBAPI`); 0 = C convention throughout |
| `PNG_DEFAULT_READ_MACROS` | 1 | If non-zero, `png.h` defines `PNG_USE_READ_MACROS` unless the application defines `PNG_NO_USE_READ_MACROS` (`pngconf.h:74-77`) |
| `PNG_GAMMA_THRESHOLD_FIXED` | 5000 | A gamma within 5000/100000 of 1.0 (that is, 0.95..1.05) is treated as "no gamma" (`png.c:2923-2924`); `png.h:1392` derives `PNG_GAMMA_THRESHOLD` from it |
| `PNG_IDAT_READ_SIZE` | `PNG_ZBUF_SIZE` (8192) | Initial `png_struct::IDAT_read_size` on a read struct (`pngread.c:58`); also the value `png_get_compression_buffer_size` returns without `PNG_SEQUENTIAL_READ_SUPPORTED` (`pngget.c:1301`) |
| `PNG_INFLATE_BUF_SIZE` | 1024 | Size of the stack buffers used to skip or inflate chunk data (`pngrutil.c:321`, `pngrutil.c:595`, `pngrutil.c:1386`, `pngrutil.c:4194`) |
| `PNG_LINKAGE_API`, `PNG_LINKAGE_CALLBACK`, `PNG_LINKAGE_DATA`, `PNG_LINKAGE_FUNCTION` | `extern` | Linkage keywords: API functions (`pngconf.h:289`), internal callbacks (`pngpriv.h:395`), internal data (`pngpriv.h:385`), internal functions (`pngpriv.h:390`) |
| `PNG_MAX_GAMMA_8` | 11 | Number of significant bits kept in an 8-bit output when gamma correcting, so the shift is at least `16 - 11` (`png.c:3722-3727`) |
| `PNG_QUANTIZE_RED_BITS`, `PNG_QUANTIZE_GREEN_BITS`, `PNG_QUANTIZE_BLUE_BITS` | 5 each | Bits per channel of the colour cube `png_set_quantize` indexes (`pngrtran.c:832-849`) |
| `PNG_TEXT_Z_DEFAULT_COMPRESSION` | `(-1)` | zlib level for text chunks if the app does not set one (`pngwrite.c:585`) |
| `PNG_TEXT_Z_DEFAULT_STRATEGY` | 0 | zlib strategy (`Z_DEFAULT_STRATEGY`) for text chunks (`pngwrite.c:584`) |
| `PNG_USER_CHUNK_CACHE_MAX` | 1000 | Default `png_struct::user_chunk_cache_max` (`png.c:279-280`); 0 would mean unlimited |
| `PNG_USER_CHUNK_MALLOC_MAX` | 8000000 | Default `user_chunk_malloc_max`: bytes `libpng` will allocate for one ancillary chunk (`png.c:283-284`); `png_chunk_max` (`pngpriv.h:1128-1129`) |
| `PNG_USER_WIDTH_MAX`, `PNG_USER_HEIGHT_MAX` | 1000000 each | Default width/height limits (`png.c:276-277`); `png_check_IHDR` compares with the constant directly if `PNG_SET_USER_LIMITS_SUPPORTED` is unset (`png.c:2011-2015`) |
| `PNG_ZBUF_SIZE` | 8192 | Size of the write struct's zlib output buffer, `zbuffer_size` (`pngwrite.c:571`); it also bounds the IDAT chunks the writer emits *(uncertain: not traced in `pngwutil.c`)* |
| `PNG_ZLIB_VERNUM` | 0 (prebuilt) | Value of `ZLIB_VERNUM` when `pnglibconf.h` was generated; 0 means "unknown, do not check". `pngpriv.h:1026` is `#error` if it is non-zero and differs from the `zlib.h` being compiled against; so a generated header ties the build to one zlib |
| `PNG_Z_DEFAULT_COMPRESSION` | `(-1)` | zlib level for IDAT if not set (`pngwrite.c:578`) |
| `PNG_Z_DEFAULT_STRATEGY` | 1 | `Z_FILTERED`, used for IDAT when row filtering is on (`pngwutil.c:357`, `pngwrite.c:577`) |
| `PNG_Z_DEFAULT_NOFILTER_STRATEGY` | 0 | `Z_DEFAULT_STRATEGY`, used for IDAT when filter is `PNG_FILTER_NONE` (`pngwutil.c:360`) |
| `PNG_sCAL_PRECISION` | 5 | Significant digits `png_set_sCAL` (floating) formats with (`pngset.c:694-696`); `PNG_sCAL_MAX_DIGITS` is derived (`pngpriv.h:2066`) |
| `PNG_sRGB_PROFILE_CHECKS` | 2 | The dfa documents levels -1..2 for the sRGB ICC profile check (`pnglibconf.dfa:716-752`); **no `.c` or `.h` file in `upstream/` references the macro** (grep), so changing it has no effect in 1.6.59 *(uncertain: it may be used by build scripts)* |

### 7.2 Options: `PNG_*_SUPPORTED`

Column "dfa" is the line in `scripts/pnglibconf.dfa` that defines the option and its dependencies
("requires" = it is only set if those are set; "enables" = setting it sets those). Column "What unsetting
it removes" lists the API in `png.h` or code guarded by it, as found by reading the `#ifdef` guards;
rows marked *(uncertain)* were not traced. The dfa also cascades: unsetting an option that another
requires unsets that too, which this table does not expand. "Default" is the default build.

| Macro | Default | dfa | What unsetting it removes |
|---|---|---|---|
| `PNG_16BIT_SUPPORTED` | set | `pnglibconf.dfa:556`, `pnglibconf.dfa:629` | derived: enabled by `READ_16BIT` and `WRITE_16BIT`; internal, no API |
| `PNG_ALIGNED_MEMORY_SUPPORTED` | set | `pnglibconf.dfa:764`  | internal alignment code (`pngrutil.c:4623`, `pngpriv.h:139`); no API |
| `PNG_ARM_NEON_API_SUPPORTED` | **unset** | `pnglibconf.dfa:235` disabled requires ALIGNED_MEMORY enables SET_OPTION, sets ARM_NEON_OPT 1 | (not set) |
| `PNG_ARM_NEON_CHECK_SUPPORTED` | **unset** | `pnglibconf.dfa:237` disabled requires ALIGNED_MEMORY, sets ARM_NEON_OPT 1 | (not set) |
| `PNG_BENIGN_ERRORS_SUPPORTED` | set | `pnglibconf.dfa:411`  | `png_benign_error`, `png_chunk_benign_error`, `png_set_benign_errors` |
| `PNG_BENIGN_READ_ERRORS_SUPPORTED` | set | `pnglibconf.dfa:413` requires BENIGN_ERRORS | the read struct no longer sets `PNG_FLAG_BENIGN_ERRORS_WARN` in `png_create_read_struct_2` (`pngread.c:61-69`), so benign read errors become errors |
| `PNG_BENIGN_WRITE_ERRORS_SUPPORTED` | **unset** | `pnglibconf.dfa:412` requires BENIGN_ERRORS disabled | (not set) when set the write struct would treat benign errors as warnings; unset: they are errors |
| `PNG_bKGD_SUPPORTED` | set | `chunk bKGD` (`pnglibconf.dfa:849`) | umbrella for `READ_bKGD` and `WRITE_bKGD`: also `png_get_bKGD`, `png_set_bKGD` and the `bKGD` fields of `png_info` |
| `PNG_BUILD_GRAYSCALE_PALETTE_SUPPORTED` | set | `pnglibconf.dfa:621`  | `png_build_grayscale_palette` |
| `PNG_CHECK_FOR_INVALID_INDEX_SUPPORTED` | set | `pnglibconf.dfa:975` enables READ_CHECK_FOR_INVALID_INDEX | `png_set_check_for_invalid_index`, `png_get_palette_max` and the `num_palette_max` tracking |
| `PNG_cHRM_SUPPORTED` | set | `chunk cHRM` (`pnglibconf.dfa:850`) | umbrella for `READ_cHRM` and `WRITE_cHRM`: also `png_get_cHRM`, `png_get_cHRM_XYZ`, `png_get_cHRM_XYZ_fixed`, `png_get_cHRM_fixed`, `png_set_cHRM`, `png_set_cHRM_XYZ`, `png_set_cHRM_XYZ_fixed`, `png_set_cHRM_fixed` and the `cHRM` fields of `png_info` |
| `PNG_cICP_SUPPORTED` | set | `chunk cICP` (`pnglibconf.dfa:851`) | umbrella for `READ_cICP` and `WRITE_cICP`: also `png_get_cICP`, `png_set_cICP` and the `cICP` fields of `png_info` |
| `PNG_cLLI_SUPPORTED` | set | `chunk cLLI` (`pnglibconf.dfa:852`) | umbrella for `READ_cLLI` and `WRITE_cLLI`: also `png_get_cLLI`, `png_get_cLLI_fixed`, `png_set_cLLI`, `png_set_cLLI_fixed` and the `cLLI` fields of `png_info` |
| `PNG_COLORSPACE_SUPPORTED` | set | `pnglibconf.dfa:714` disabled | derived (`pnglibconf.dfa:714`): set because of `READ_RGB_TO_GRAY` etc.; internal colour-space handling of the gAMA/cHRM/sRGB/iCCP/cICP/mDCV chunks |
| `PNG_CONSOLE_IO_SUPPORTED` | set | `pnglibconf.dfa:470` requires STDIO | the default error and warning handlers stop printing to `stderr` (`pngerror.c:661-665`) |
| `PNG_CONVERT_tIME_SUPPORTED` | set | `pnglibconf.dfa:934` requires WRITE_ANCILLARY_CHUNKS | `png_convert_from_struct_tm`, `png_convert_from_time_t` |
| `PNG_DISABLE_ADLER32_CHECK_SUPPORTED` | **unset** | `pnglibconf.dfa:435` requires READ enables SET_OPTION disabled | (not set) `PNG_IGNORE_ADLER32` |
| `PNG_EASY_ACCESS_SUPPORTED` | set | `pnglibconf.dfa:486`  | the "easy access" getters `png_get_image_width`, `png_get_image_height`, `png_get_bit_depth`, `png_get_color_type`, `png_get_filter_type`, `png_get_interlace_type`, `png_get_compression_type`, the pixels-per-meter and offset getters (so applications cannot read `png_info` header fields except via `png_get_IHDR`) |
| `PNG_ERROR_NUMBERS_SUPPORTED` | **unset** | `pnglibconf.dfa:409` disabled | (not set) the body of `png_set_strip_error_numbers`, which is an empty function even when the macro is set (`pngerror.c:748-753`) |
| `PNG_ERROR_TEXT_SUPPORTED` | set | `pnglibconf.dfa:408`  | the text of every `png_error`/`png_chunk_error`: `png_err` replaces `png_error` and the handlers receive an empty string (`pngerror.c:39-67`) |
| `PNG_eXIf_SUPPORTED` | set | `chunk eXIf` (`pnglibconf.dfa:853`) | umbrella for `READ_eXIf` and `WRITE_eXIf`: also `png_get_eXIf`, `png_get_eXIf_1`, `png_set_eXIf`, `png_set_eXIf_1` and the `eXIf` fields of `png_info` |
| `PNG_FIXED_POINT_SUPPORTED` | set | `pnglibconf.dfa:458`  | `png_get_x_offset_inches_fixed`, `png_get_y_offset_inches_fixed` and every `PNG_FIXED_EXPORT` API (`png_set_gAMA_fixed`, `png_set_cHRM_fixed`, ...; `pngconf.h:445-446`) |
| `PNG_FLOATING_ARITHMETIC_SUPPORTED` | set | `pnglibconf.dfa:456`  | the big switch that chooses floating-point internals over fixed-point ones; removes no API |
| `PNG_FLOATING_POINT_SUPPORTED` | set | `pnglibconf.dfa:457`  | every `PNG_FP_EXPORT` API (`png_set_gAMA`, `png_get_cHRM`, `png_set_rgb_to_gray`, `png_set_alpha_mode`, ...; `pngconf.h:437-438`) and the types `png_doublep`, `png_const_doublep` (`pngconf.h:584-585`) and `png_doublepp` (`pngconf.h:598`) |
| `PNG_FORMAT_AFIRST_SUPPORTED` | set | `pnglibconf.dfa:1029` disabled | `PNG_FORMAT_FLAG_AFIRST` and the `ARGB`/`ABGR`/`AG` formats (`png.h:3034-3036`) |
| `PNG_FORMAT_BGR_SUPPORTED` | set | `pnglibconf.dfa:1030` disabled | `PNG_FORMAT_FLAG_BGR` and the `BGR*` formats (`png.h:3030-3032`) |
| `PNG_gAMA_SUPPORTED` | set | `chunk gAMA` (`pnglibconf.dfa:854`) | umbrella for `READ_gAMA` and `WRITE_gAMA`: also `png_get_gAMA`, `png_get_gAMA_fixed`, `png_set_gAMA`, `png_set_gAMA_fixed` and the `gAMA` fields of `png_info` |
| `PNG_GAMMA_SUPPORTED` | set | `pnglibconf.dfa:713` disabled | derived (`pnglibconf.dfa:713`): set because of `READ_GAMMA`; internal gamma-chunk handling |
| `PNG_GET_PALETTE_MAX_SUPPORTED` | set | `pnglibconf.dfa:981` enables READ_GET_PALETTE_MAX WRITE_GET_PALETTE_MAX | `png_get_palette_max` (only with `CHECK_FOR_INVALID_INDEX`) |
| `PNG_HANDLE_AS_UNKNOWN_SUPPORTED` | set | `pnglibconf.dfa:927` requires SET_UNKNOWN_CHUNKS | `png_set_keep_unknown_chunks` |
| `PNG_hIST_SUPPORTED` | set | `chunk hIST` (`pnglibconf.dfa:855`) | umbrella for `READ_hIST` and `WRITE_hIST`: also `png_get_hIST`, `png_set_hIST` and the `hIST` fields of `png_info` |
| `PNG_iCCP_SUPPORTED` | set | `chunk iCCP` (`pnglibconf.dfa:856`) | umbrella for `READ_iCCP` and `WRITE_iCCP`: also `png_get_iCCP`, `png_set_iCCP` and the `iCCP` fields of `png_info` |
| `PNG_INCH_CONVERSIONS_SUPPORTED` | set | `pnglibconf.dfa:615`  | `png_get_pHYs_dpi`, `png_get_pixels_per_inch`, `png_get_x_pixels_per_inch`, `png_get_y_pixels_per_inch`, `png_get_x_offset_inches[_fixed]`, `png_get_y_offset_inches[_fixed]` |
| `PNG_INFO_IMAGE_SUPPORTED` | set | `pnglibconf.dfa:969`  | `png_get_rows`, `png_set_rows`, `png_read_png`, `png_write_png` and `png_info::row_pointers` (`pnginfo.h:244-248`) |
| `PNG_IO_STATE_SUPPORTED` | set | `pnglibconf.dfa:494`  | `png_get_io_state`, `png_get_io_chunk_type`, `png_struct::io_state`, the `PNG_IO_*` macros |
| `PNG_iTXt_SUPPORTED` | set | `chunk iTXt` (`pnglibconf.dfa:857`) | umbrella for `READ_iTXt` and `WRITE_iTXt` and the `iTXt` fields of `png_info` |
| `PNG_mDCV_SUPPORTED` | set | `chunk mDCV` (`pnglibconf.dfa:858`) | umbrella for `READ_mDCV` and `WRITE_mDCV`: also `png_get_mDCV`, `png_get_mDCV_fixed`, `png_set_mDCV`, `png_set_mDCV_fixed` and the `mDCV` fields of `png_info` |
| `PNG_MIPS_MMI_API_SUPPORTED` | **unset** | `pnglibconf.dfa:330` disabled requires ALIGNED_MEMORY enables SET_OPTION, sets MIPS_MMI_OPT 1 | (not set) |
| `PNG_MIPS_MMI_CHECK_SUPPORTED` | **unset** | `pnglibconf.dfa:332` disabled requires ALIGNED_MEMORY, sets MIPS_MMI_OPT 1 | (not set) |
| `PNG_MIPS_MSA_API_SUPPORTED` | **unset** | `pnglibconf.dfa:298` disabled requires ALIGNED_MEMORY enables SET_OPTION, sets MIPS_MSA_OPT 1 | (not set) |
| `PNG_MIPS_MSA_CHECK_SUPPORTED` | **unset** | `pnglibconf.dfa:300` disabled requires ALIGNED_MEMORY, sets MIPS_MSA_OPT 1 | (not set) |
| `PNG_MNG_FEATURES_SUPPORTED` | set | `pnglibconf.dfa:446`  | `png_permit_mng_features`, `png_struct::mng_features_permitted`, `png_struct::filter_type`, the MNG branch of `png_check_IHDR` |
| `PNG_oFFs_SUPPORTED` | set | `chunk oFFs` (`pnglibconf.dfa:859`) | umbrella for `READ_oFFs` and `WRITE_oFFs`: also `png_get_oFFs`, `png_set_oFFs` and the `oFFs` fields of `png_info` |
| `PNG_pCAL_SUPPORTED` | set | `chunk pCAL` (`pnglibconf.dfa:860`) | umbrella for `READ_pCAL` and `WRITE_pCAL`: also `png_get_pCAL`, `png_set_pCAL` and the `pCAL` fields of `png_info` |
| `PNG_pHYs_SUPPORTED` | set | `chunk pHYs` (`pnglibconf.dfa:861`) | umbrella for `READ_pHYs` and `WRITE_pHYs`: also `png_get_pHYs`, `png_get_pHYs_dpi`, `png_set_pHYs` and the `pHYs` fields of `png_info` |
| `PNG_POINTER_INDEXING_SUPPORTED` | set | `pnglibconf.dfa:771`  | nothing in the C sources: no `.c` or `.h` file under `upstream/` mentions it (grep); no effect in 1.6.59 |
| `PNG_POWERPC_VSX_API_SUPPORTED` | **unset** | `pnglibconf.dfa:266` disabled enables SET_OPTION, sets POWERPC_VSX_OPT 1 | (not set) |
| `PNG_POWERPC_VSX_CHECK_SUPPORTED` | **unset** | `pnglibconf.dfa:268` disabled, sets POWERPC_VSX_OPT 1 | (not set) |
| `PNG_PROGRESSIVE_READ_SUPPORTED` | set | `pnglibconf.dfa:600` requires READ | `png_process_data`, `png_process_data_pause`, `png_process_data_skip`, `png_progressive_combine_row`, `png_get_progressive_ptr`, `png_set_progressive_read_fn`, the three `png_progressive_*_ptr` typedefs and the push-reader fields of `png_struct` |
| `PNG_READ_16BIT_SUPPORTED` | set | `pnglibconf.dfa:556` requires READ enables 16BIT | 16-bit read support (enables `16BIT`) |
| `PNG_READ_ALPHA_MODE_SUPPORTED` | set | `pnglibconf.dfa:580` requires READ_TRANSFORMS, READ_GAMMA | `png_set_alpha_mode`, `png_set_alpha_mode_fixed`, `PNG_ALPHA_*` |
| `PNG_READ_ANCILLARY_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:677` requires READ | umbrella: reading of all ancillary chunks |
| `PNG_READ_BACKGROUND_SUPPORTED` | set | `pnglibconf.dfa:581` requires READ_TRANSFORMS, READ_STRIP_ALPHA, READ_GAMMA | `png_set_background`, `png_set_background_fixed`, `PNG_BACKGROUND_GAMMA_*` |
| `PNG_READ_BGR_SUPPORTED` | set | `pnglibconf.dfa:582` requires READ_TRANSFORMS | `png_set_bgr` (with `WRITE_BGR`) |
| `PNG_READ_bKGD_SUPPORTED` | set | `chunk bKGD` (`pnglibconf.dfa:849`) | the reader's handler `png_handle_bKGD` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_CHECK_FOR_INVALID_INDEX_SUPPORTED` | set | `pnglibconf.dfa:977` requires READ, CHECK_FOR_INVALID_INDEX | the reader's palette-index check (`png_do_check_palette_indexes`) |
| `PNG_READ_cHRM_SUPPORTED` | set | `chunk cHRM` (`pnglibconf.dfa:850`) | the reader's handler `png_handle_cHRM` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_cICP_SUPPORTED` | set | `chunk cICP` (`pnglibconf.dfa:851`) | the reader's handler `png_handle_cICP` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_cLLI_SUPPORTED` | set | `chunk cLLI` (`pnglibconf.dfa:852`) | the reader's handler `png_handle_cLLI` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_COMPOSITE_NODIV_SUPPORTED` | set | `pnglibconf.dfa:610` requires READ | selects the division-free `png_composite`/`png_composite_16` (`png.h:2736-2768`) instead of the division forms (`png.h:2771-2782`) |
| `PNG_READ_COMPRESSED_TEXT_SUPPORTED` | set | `pnglibconf.dfa:952` disabled | (derived) enabled by `READ_iCCP`, `READ_iTXt`, `READ_zTXt`: `png_decompress_chunk` |
| `PNG_READ_eXIf_SUPPORTED` | set | `chunk eXIf` (`pnglibconf.dfa:853`) | the reader's handler `png_handle_eXIf` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_EXPAND_16_SUPPORTED` | set | `pnglibconf.dfa:583` requires READ_TRANSFORMS, READ_16BIT, READ_EXPAND | `png_set_expand_16` |
| `PNG_READ_EXPAND_SUPPORTED` | set | `pnglibconf.dfa:584` requires READ_TRANSFORMS | `png_set_expand`, `png_set_palette_to_rgb`, `png_set_expand_gray_1_2_4_to_8`, `png_set_tRNS_to_alpha` |
| `PNG_READ_FILLER_SUPPORTED` | set | `pnglibconf.dfa:585` requires READ_TRANSFORMS | `png_set_filler`, `png_set_add_alpha` on read |
| `PNG_READ_gAMA_SUPPORTED` | set | `chunk gAMA` (`pnglibconf.dfa:854`) | the reader's handler `png_handle_gAMA` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_GAMMA_SUPPORTED` | set | `pnglibconf.dfa:578` requires READ_TRANSFORMS, READ_gAMA, READ_sRGB | `png_set_gamma`, `png_set_gamma_fixed`, `PNG_GAMMA_THRESHOLD` |
| `PNG_READ_GET_PALETTE_MAX_SUPPORTED` | set | `pnglibconf.dfa:982` requires READ_CHECK_FOR_INVALID_INDEX disabled | reader: `png_get_palette_max` |
| `PNG_READ_GRAY_TO_RGB_SUPPORTED` | set | `pnglibconf.dfa:586` requires READ_TRANSFORMS | `png_set_gray_to_rgb` |
| `PNG_READ_hIST_SUPPORTED` | set | `chunk hIST` (`pnglibconf.dfa:855`) | the reader's handler `png_handle_hIST` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_iCCP_SUPPORTED` | set | `pnglibconf.dfa:953` enables READ_COMPRESSED_TEXT | the reader's handler `png_handle_iCCP` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_INT_FUNCTIONS_SUPPORTED` | set | `pnglibconf.dfa:379` requires READ | `png_get_uint_32`, `png_get_uint_16`, `png_get_int_32` as functions; `PNG_USE_READ_MACROS` is then forced on (`pngconf.h:71-73`) |
| `PNG_READ_INTERLACING_SUPPORTED` | set | enabled by `READ` (`pnglibconf.dfa:547`; its own `option` line at `pnglibconf.dfa:608` is commented out) | `png_set_interlace_handling` on read and the interlace expansion code (`png_do_read_interlace`) |
| `PNG_READ_INVERT_ALPHA_SUPPORTED` | set | `pnglibconf.dfa:587` requires READ_TRANSFORMS | `png_set_invert_alpha` on read |
| `PNG_READ_INVERT_SUPPORTED` | set | `pnglibconf.dfa:588` requires READ_TRANSFORMS | `png_set_invert_mono` on read |
| `PNG_READ_iTXt_SUPPORTED` | set | `pnglibconf.dfa:954` enables READ_COMPRESSED_TEXT | the reader's handler `png_handle_iTXt` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_mDCV_SUPPORTED` | set | `chunk mDCV` (`pnglibconf.dfa:858`) | the reader's handler `png_handle_mDCV` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_oFFs_SUPPORTED` | set | `chunk oFFs` (`pnglibconf.dfa:859`) | the reader's handler `png_handle_oFFs` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_OPT_PLTE_SUPPORTED` | set | `pnglibconf.dfa:875` requires READ_ANCILLARY_CHUNKS | nothing in the C sources: no `.c` or `.h` file under `upstream/` mentions it (grep). `pnglibconf.dfa:870-875` documents it as affecting only the optional PLTE chunk in RGB/RGBA images; treat as a no-op in 1.6.59 |
| `PNG_READ_PACK_SUPPORTED` | set | `pnglibconf.dfa:589` requires READ_TRANSFORMS | `png_set_packing` on read |
| `PNG_READ_PACKSWAP_SUPPORTED` | set | `pnglibconf.dfa:590` requires READ_TRANSFORMS | `png_set_packswap` on read |
| `PNG_READ_pCAL_SUPPORTED` | set | `chunk pCAL` (`pnglibconf.dfa:860`) | the reader's handler `png_handle_pCAL` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_pHYs_SUPPORTED` | set | `chunk pHYs` (`pnglibconf.dfa:861`) | the reader's handler `png_handle_pHYs` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_QUANTIZE_SUPPORTED` | set | `pnglibconf.dfa:558` requires READ | `png_set_quantize` |
| `PNG_READ_RGB_TO_GRAY_SUPPORTED` | set | `pnglibconf.dfa:591` requires READ_TRANSFORMS, READ_GAMMA enables COLORSPACE | `png_set_rgb_to_gray`, `png_set_rgb_to_gray_fixed`, `png_get_rgb_to_gray_status`, `PNG_ERROR_ACTION_*` |
| `PNG_READ_sBIT_SUPPORTED` | set | `chunk sBIT` (`pnglibconf.dfa:862`) | the reader's handler `png_handle_sBIT` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_sCAL_SUPPORTED` | set | `chunk sCAL` (`pnglibconf.dfa:863`) | the reader's handler `png_handle_sCAL` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_SCALE_16_TO_8_SUPPORTED` | set | `pnglibconf.dfa:592` requires READ_TRANSFORMS | `png_set_scale_16` |
| `PNG_READ_SHIFT_SUPPORTED` | set | `pnglibconf.dfa:593` requires READ_TRANSFORMS | `png_set_shift` on read |
| `PNG_READ_sPLT_SUPPORTED` | set | `chunk sPLT` (`pnglibconf.dfa:864`) | the reader's handler `png_handle_sPLT` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_sRGB_SUPPORTED` | set | `chunk sRGB` (`pnglibconf.dfa:865`) | the reader's handler `png_handle_sRGB` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_STRIP_16_TO_8_SUPPORTED` | set | `pnglibconf.dfa:594` requires READ_TRANSFORMS | `png_set_strip_16`; also the name `PNG_READ_16_TO_8_SUPPORTED`, defined from it (`png.h:1372`) |
| `PNG_READ_STRIP_ALPHA_SUPPORTED` | set | `pnglibconf.dfa:595` requires READ_TRANSFORMS | `png_set_strip_alpha` |
| `PNG_READ_SUPPORTED` | set | `pnglibconf.dfa:547` enables READ_INTERLACING SET_OPTION | the entire read side: every `png_read_*`, `png_create_read_struct[_2]`, `png_destroy_read_struct`, `png_get_signature`, `png_reset_zstream`, the reader handlers and `png_struct`'s read fields; enables `READ_INTERLACING` and `SET_OPTION` |
| `PNG_READ_SWAP_ALPHA_SUPPORTED` | set | `pnglibconf.dfa:596` requires READ_TRANSFORMS | `png_set_swap_alpha` on read |
| `PNG_READ_SWAP_SUPPORTED` | set | `pnglibconf.dfa:597` requires READ_TRANSFORMS, READ_16BIT | `png_set_swap` on read |
| `PNG_READ_TEXT_SUPPORTED` | set | `pnglibconf.dfa:688` requires READ_ANCILLARY_CHUNKS enables TEXT | *(uncertain: not described)* |
| `PNG_READ_tEXt_SUPPORTED` | set | `chunk tEXt` (`pnglibconf.dfa:866`) | the reader's handler `png_handle_tEXt` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_tIME_SUPPORTED` | set | `chunk tIME` (`pnglibconf.dfa:867`) | the reader's handler `png_handle_tIME` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_TRANSFORMS_SUPPORTED` | set | `pnglibconf.dfa:560` requires READ | umbrella: all `png_set_*` read transformations and `png_do_read_transformations` |
| `PNG_READ_tRNS_SUPPORTED` | set | `chunk tRNS` (`pnglibconf.dfa:868`) | the reader's handler `png_handle_tRNS` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_READ_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:931` requires UNKNOWN_CHUNKS disabled | reading of unknown chunks in `png_handle_unknown` |
| `PNG_READ_USER_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:910` requires READ, UNKNOWN_CHUNKS | `png_set_read_user_chunk_fn` |
| `PNG_READ_USER_TRANSFORM_SUPPORTED` | set | `pnglibconf.dfa:598` requires READ_TRANSFORMS | `png_set_read_user_transform_fn` |
| `PNG_READ_zTXt_SUPPORTED` | set | `pnglibconf.dfa:955` enables READ_COMPRESSED_TEXT | the reader's handler `png_handle_zTXt` has no table entry, so the chunk is treated as unknown by the dispatcher (`pngrutil.c:3132-3136`) |
| `PNG_SAVE_INT_32_SUPPORTED` | set | `pnglibconf.dfa:943` disabled | `png_save_int_32` |
| `PNG_SAVE_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:894` requires READ requires SET_UNKNOWN_CHUNKS | keeping unknown chunks in the `png_info` on read |
| `PNG_sBIT_SUPPORTED` | set | `chunk sBIT` (`pnglibconf.dfa:862`) | umbrella for `READ_sBIT` and `WRITE_sBIT`: also `png_get_sBIT`, `png_set_sBIT` and the `sBIT` fields of `png_info` |
| `PNG_sCAL_SUPPORTED` | set | `chunk sCAL` (`pnglibconf.dfa:863`) | umbrella for `READ_sCAL` and `WRITE_sCAL`: also `png_get_sCAL`, `png_get_sCAL_fixed`, `png_get_sCAL_s`, `png_set_sCAL`, `png_set_sCAL_fixed`, `png_set_sCAL_s` and the `sCAL` fields of `png_info` |
| `PNG_SEQUENTIAL_READ_SUPPORTED` | set | `pnglibconf.dfa:601` requires READ | `png_read_info`, `png_read_row`, `png_read_rows`, `png_read_image`, `png_read_end` and `png_struct::IDAT_read_size` |
| `PNG_SET_OPTION_SUPPORTED` | set | `pnglibconf.dfa:203` disabled | `png_set_option`, `png_struct::options`, `PNG_OPTION_*` return codes |
| `PNG_SET_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:926` requires UNKNOWN_CHUNKS | `png_set_keep_unknown_chunks`, `png_handle_as_unknown`, `png_struct::unknown_default`/`chunk_list` |
| `PNG_SET_USER_LIMITS_SUPPORTED` | set | `pnglibconf.dfa:524` requires USER_LIMITS | `png_set_user_limits`, `png_set_chunk_cache_max`, `png_set_chunk_malloc_max`, `png_get_user_width_max`, `png_get_user_height_max`, `png_get_chunk_cache_max`, `png_get_chunk_malloc_max`; `png_check_IHDR` then uses the fixed `PNG_USER_WIDTH_MAX`/`PNG_USER_HEIGHT_MAX` (`png.c:2011-2016`) |
| `PNG_SETJMP_SUPPORTED` | set | `pnglibconf.dfa:479`  | `png_set_longjmp_fn`, the `png_longjmp_ptr` type and the `jmp_buf` members of `png_struct`; `png_jmpbuf` becomes the undefined identifier `LIBPNG_WAS_COMPILED_WITH__PNG_NO_SETJMP` (`png.h:975-977`) |
| `PNG_SIMPLIFIED_READ_AFIRST_SUPPORTED` | set | `pnglibconf.dfa:1008` enables FORMAT_AFIRST, requires SIMPLIFIED_READ READ_SWAP_ALPHA | (`SIMPLIFIED_READ_AFIRST enables FORMAT_AFIRST`) reading into alpha-first formats |
| `PNG_SIMPLIFIED_READ_BGR_SUPPORTED` | set | `pnglibconf.dfa:1011` enables FORMAT_BGR, requires SIMPLIFIED_READ READ_BGR | reading into BGR formats |
| `PNG_SIMPLIFIED_READ_SUPPORTED` | set | `pnglibconf.dfa:995` , requires SEQUENTIAL_READ, READ_TRANSFORMS, SETJMP, BENIGN_ERRORS, READ_EXPAND, READ_16BIT, READ_EXPAND_16, READ_SCALE_16_TO_8, READ_RGB_TO_GRAY, READ_ALPHA_MODE, READ_BACKGROUND, READ_STRIP_ALPHA, READ_FILLER, READ_SWAP, READ_PACK, READ_GRAY_TO_RGB, READ_GAMMA, READ_tRNS, READ_bKGD, READ_gAMA, READ_cHRM, READ_sRGB, READ_mDCV, READ_cICP, READ_sBIT | `png_image_begin_read_from_file`, `png_image_begin_read_from_stdio`, `png_image_begin_read_from_memory`, `png_image_finish_read`, `png_image_free`, `png_image`/`png_control` (with `SIMPLIFIED_WRITE`) |
| `PNG_SIMPLIFIED_WRITE_AFIRST_SUPPORTED` | set | `pnglibconf.dfa:1022` enables FORMAT_AFIRST, requires SIMPLIFIED_WRITE WRITE_SWAP_ALPHA | writing from alpha-first formats |
| `PNG_SIMPLIFIED_WRITE_BGR_SUPPORTED` | set | `pnglibconf.dfa:1025` enables FORMAT_BGR, requires SIMPLIFIED_WRITE WRITE_BGR | writing from BGR formats |
| `PNG_SIMPLIFIED_WRITE_STDIO_SUPPORTED` | set | `pnglibconf.dfa:1020` requires SIMPLIFIED_WRITE STDIO | `png_image_write_to_file`, `png_image_write_to_stdio` |
| `PNG_SIMPLIFIED_WRITE_SUPPORTED` | set | `pnglibconf.dfa:1015` , requires WRITE, SETJMP, WRITE_SWAP, WRITE_PACK, WRITE_tRNS, WRITE_gAMA, WRITE_sRGB, WRITE_cHRM | `png_image_write_to_file`, `png_image_write_to_stdio`, `png_image_write_to_memory`, `png_image_write_get_memory_size` |
| `PNG_sPLT_SUPPORTED` | set | `chunk sPLT` (`pnglibconf.dfa:864`) | umbrella for `READ_sPLT` and `WRITE_sPLT`: also `png_get_sPLT`, `png_set_sPLT` and the `sPLT` fields of `png_info` |
| `PNG_sRGB_SUPPORTED` | set | `chunk sRGB` (`pnglibconf.dfa:865`) | umbrella for `READ_sRGB` and `WRITE_sRGB`: also `png_get_sRGB`, `png_set_sRGB`, `png_set_sRGB_gAMA_and_cHRM` and the `sRGB` fields of `png_info` |
| `PNG_STDIO_SUPPORTED` | set | `pnglibconf.dfa:469`  | `png_init_io`, `png_image_begin_read_from_file`/`_stdio`, `png_image_write_to_file`/`_stdio`, `png_FILE_p`, the default `fread`/`fwrite` I/O functions |
| `PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:932` requires UNKNOWN_CHUNKS disabled | `png_get_unknown_chunks`, `png_set_unknown_chunks`, `png_set_unknown_chunk_location`, `PNG_FREE_UNKN`, `png_info::unknown_chunks` |
| `PNG_TEXT_SUPPORTED` | set | `pnglibconf.dfa:687` disabled | `png_get_text`, `png_set_text`, `png_text`, `png_info::text` |
| `PNG_tEXt_SUPPORTED` | set | `chunk tEXt` (`pnglibconf.dfa:866`) | umbrella for `READ_tEXt` and `WRITE_tEXt` and the `tEXt` fields of `png_info` |
| `PNG_TIME_RFC1123_SUPPORTED` | set | `pnglibconf.dfa:475`  | `png_convert_to_rfc1123`, `png_convert_to_rfc1123_buffer` |
| `PNG_tIME_SUPPORTED` | set | `chunk tIME` (`pnglibconf.dfa:867`) | umbrella for `READ_tIME` and `WRITE_tIME`: also `png_get_tIME`, `png_set_tIME` and the `tIME` fields of `png_info` |
| `PNG_tRNS_SUPPORTED` | set | `chunk tRNS` (`pnglibconf.dfa:868`) | umbrella for `READ_tRNS` and `WRITE_tRNS`: also `png_get_tRNS`, `png_set_tRNS` and the `tRNS` fields of `png_info` |
| `PNG_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:881`  | umbrella for the unknown-chunk options (`pnglibconf.dfa:881`) |
| `PNG_USER_CHUNKS_SUPPORTED` | set | enabled by `READ_USER_CHUNKS` (`pnglibconf.dfa:911`) | `png_get_user_chunk_ptr`, `png_user_chunk_ptr` |
| `PNG_USER_LIMITS_SUPPORTED` | set | `pnglibconf.dfa:500` requires READ | `png_struct::user_width_max`, `user_height_max`, `user_chunk_cache_max`, `user_chunk_malloc_max` (`pngstruct.h:417-430`); `pnglibconf.dfa:500` says that without it "all the limit checking code will be disabled" |
| `PNG_USER_MEM_SUPPORTED` | set | `pnglibconf.dfa:490`  | `png_create_read_struct_2`, `png_create_write_struct_2`, `png_set_mem_fn`, `png_get_mem_ptr`, `png_malloc_default`, `png_free_default`, `png_malloc_ptr`, `png_free_ptr`, `png_struct::malloc_fn`/`free_fn`/`mem_ptr` |
| `PNG_USER_TRANSFORM_INFO_SUPPORTED` | set | `pnglibconf.dfa:658` if READ_USER_TRANSFORM, WRITE_USER_TRANSFORM | `png_get_current_row_number`, `png_get_current_pass_number` |
| `PNG_USER_TRANSFORM_PTR_SUPPORTED` | set | `pnglibconf.dfa:657` if READ_USER_TRANSFORM, WRITE_USER_TRANSFORM | `png_set_user_transform_info`, `png_get_user_transform_ptr`, `png_struct::user_transform_ptr` |
| `PNG_WARNINGS_SUPPORTED` | set | `pnglibconf.dfa:407`  | `png_warning`, `png_chunk_warning`, `warning_fn`; `png_safe_warning` becomes `0` |
| `PNG_WRITE_16BIT_SUPPORTED` | set | `pnglibconf.dfa:629` requires WRITE enables 16BIT | 16-bit write support (enables `16BIT`) |
| `PNG_WRITE_ANCILLARY_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:681` requires WRITE | umbrella: writing of all ancillary chunks |
| `PNG_WRITE_BGR_SUPPORTED` | set | `pnglibconf.dfa:636` requires WRITE_TRANSFORMS | `png_set_bgr` (with `READ_BGR`) |
| `PNG_WRITE_bKGD_SUPPORTED` | set | `chunk bKGD` (`pnglibconf.dfa:849`) | the writer's `png_write_bKGD` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_CHECK_FOR_INVALID_INDEX_SUPPORTED` | set | `pnglibconf.dfa:978` requires WRITE, CHECK_FOR_INVALID_INDEX | the writer's palette-index check |
| `PNG_WRITE_cHRM_SUPPORTED` | set | `pnglibconf.dfa:959` enables SAVE_INT_32 | the writer's `png_write_cHRM` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_cICP_SUPPORTED` | set | `chunk cICP` (`pnglibconf.dfa:851`) | the writer's `png_write_cICP` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_cLLI_SUPPORTED` | set | `chunk cLLI` (`pnglibconf.dfa:852`) | the writer's `png_write_cLLI` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_COMPRESSED_TEXT_SUPPORTED` | set | `pnglibconf.dfa:961` disabled | (derived) enabled by `WRITE_iCCP`, `WRITE_iTXt`, `WRITE_zTXt` |
| `PNG_WRITE_CUSTOMIZE_COMPRESSION_SUPPORTED` | set | `pnglibconf.dfa:664` requires WRITE | `png_set_compression_level`/`_mem_level`/`_strategy`/`_window_bits`/`_method` |
| `PNG_WRITE_CUSTOMIZE_ZTXT_COMPRESSION_SUPPORTED` | set | `pnglibconf.dfa:663` requires WRITE | `png_set_text_compression_level`/`_mem_level`/`_strategy`/`_window_bits`/`_method` |
| `PNG_WRITE_eXIf_SUPPORTED` | set | `chunk eXIf` (`pnglibconf.dfa:853`) | the writer's `png_write_eXIf` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_FILLER_SUPPORTED` | set | `pnglibconf.dfa:640` requires WRITE_TRANSFORMS | `png_set_filler` on write |
| `PNG_WRITE_FILTER_SUPPORTED` | set | `pnglibconf.dfa:941` requires WRITE | the writer's adaptive filtering buffers `png_struct::try_row`/`tst_row` (`pngstruct.h:215-218`) |
| `PNG_WRITE_FLUSH_SUPPORTED` | set | `pnglibconf.dfa:653` requires WRITE | `png_set_flush`, `png_write_flush`, `png_struct::output_flush_fn` |
| `PNG_WRITE_gAMA_SUPPORTED` | set | `chunk gAMA` (`pnglibconf.dfa:854`) | the writer's `png_write_gAMA` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_GET_PALETTE_MAX_SUPPORTED` | set | `pnglibconf.dfa:983` requires WRITE_CHECK_FOR_INVALID_INDEX disabled | writer: `png_get_palette_max` |
| `PNG_WRITE_hIST_SUPPORTED` | set | `chunk hIST` (`pnglibconf.dfa:855`) | the writer's `png_write_hIST` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_iCCP_SUPPORTED` | set | `pnglibconf.dfa:962` enables WRITE_COMPRESSED_TEXT | the writer's `png_write_iCCP` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_INT_FUNCTIONS_SUPPORTED` | set | `pnglibconf.dfa:386` disabled | `png_save_uint_16`, `png_save_uint_32` |
| `PNG_WRITE_INTERLACING_SUPPORTED` | set | `pnglibconf.dfa:648` requires WRITE | `png_set_interlace_handling` on write |
| `PNG_WRITE_INVERT_ALPHA_SUPPORTED` | set | `pnglibconf.dfa:642` requires WRITE_TRANSFORMS | `png_set_invert_alpha` on write |
| `PNG_WRITE_INVERT_SUPPORTED` | set | `pnglibconf.dfa:639` requires WRITE_TRANSFORMS | `png_set_invert_mono` on write |
| `PNG_WRITE_iTXt_SUPPORTED` | set | `pnglibconf.dfa:963` enables WRITE_COMPRESSED_TEXT | the writer's `png_write_iTXt` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_mDCV_SUPPORTED` | set | `chunk mDCV` (`pnglibconf.dfa:858`) | the writer's `png_write_mDCV` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_oFFs_SUPPORTED` | set | `pnglibconf.dfa:957` enables SAVE_INT_32 | the writer's `png_write_oFFs` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_OPTIMIZE_CMF_SUPPORTED` | set | `pnglibconf.dfa:950` requires WRITE | writer code that shrinks the zlib window bits in the CMF byte (`pngwutil.c:259`, `pngwutil.c:636`, `pngwutil.c:1000`, `pngwutil.c:1047`) |
| `PNG_WRITE_PACK_SUPPORTED` | set | `pnglibconf.dfa:635` requires WRITE_TRANSFORMS | `png_set_packing` on write |
| `PNG_WRITE_PACKSWAP_SUPPORTED` | set | `pnglibconf.dfa:638` requires WRITE_TRANSFORMS | `png_set_packswap` on write |
| `PNG_WRITE_pCAL_SUPPORTED` | set | `pnglibconf.dfa:958` enables SAVE_INT_32 | the writer's `png_write_pCAL` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_pHYs_SUPPORTED` | set | `chunk pHYs` (`pnglibconf.dfa:861`) | the writer's `png_write_pHYs` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_sBIT_SUPPORTED` | set | `chunk sBIT` (`pnglibconf.dfa:862`) | the writer's `png_write_sBIT` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_sCAL_SUPPORTED` | set | `chunk sCAL` (`pnglibconf.dfa:863`) | the writer's `png_write_sCAL` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_SHIFT_SUPPORTED` | set | `pnglibconf.dfa:634` requires WRITE_TRANSFORMS | `png_set_shift` on write |
| `PNG_WRITE_sPLT_SUPPORTED` | set | `chunk sPLT` (`pnglibconf.dfa:864`) | the writer's `png_write_sPLT` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_sRGB_SUPPORTED` | set | `chunk sRGB` (`pnglibconf.dfa:865`) | the writer's `png_write_sRGB` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_SUPPORTED` | set | `pnglibconf.dfa:625` enables WRITE_INT_FUNCTIONS | the entire write side: every `png_write_*`, `png_create_write_struct[_2]`, `png_destroy_write_struct`, `png_set_filter`, the compression setters, `png_write_png`; enables `WRITE_INT_FUNCTIONS` |
| `PNG_WRITE_SWAP_ALPHA_SUPPORTED` | set | `pnglibconf.dfa:641` requires WRITE_TRANSFORMS | `png_set_swap_alpha` on write |
| `PNG_WRITE_SWAP_SUPPORTED` | set | `pnglibconf.dfa:637` requires WRITE_TRANSFORMS, WRITE_16BIT | `png_set_swap` on write |
| `PNG_WRITE_TEXT_SUPPORTED` | set | `pnglibconf.dfa:689` requires WRITE_ANCILLARY_CHUNKS enables TEXT | *(uncertain: not described)* |
| `PNG_WRITE_tEXt_SUPPORTED` | set | `chunk tEXt` (`pnglibconf.dfa:866`) | the writer's `png_write_tEXt` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_tIME_SUPPORTED` | set | `chunk tIME` (`pnglibconf.dfa:867`) | the writer's `png_write_tIME` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_TRANSFORMS_SUPPORTED` | set | `pnglibconf.dfa:631` requires WRITE | umbrella: all write transformations |
| `PNG_WRITE_tRNS_SUPPORTED` | set | `chunk tRNS` (`pnglibconf.dfa:868`) | the writer's `png_write_tRNS` and its call in `png_write_info`/`png_write_end` |
| `PNG_WRITE_UNKNOWN_CHUNKS_SUPPORTED` | set | `pnglibconf.dfa:888` requires WRITE requires UNKNOWN_CHUNKS | writing of stored unknown chunks |
| `PNG_WRITE_USER_TRANSFORM_SUPPORTED` | set | `pnglibconf.dfa:643` requires WRITE_TRANSFORMS | `png_set_write_user_transform_fn` |
| `PNG_WRITE_WEIGHTED_FILTER_SUPPORTED` | set | `pnglibconf.dfa:651` requires WRITE | `png_set_filter_heuristics`, `png_set_filter_heuristics_fixed` (deprecated) |
| `PNG_WRITE_zTXt_SUPPORTED` | set | `pnglibconf.dfa:964` enables WRITE_COMPRESSED_TEXT | the writer's `png_write_zTXt` and its call in `png_write_info`/`png_write_end` |
| `PNG_zTXt_SUPPORTED` | set | `chunk zTXt` (`pnglibconf.dfa:869`) | umbrella for `READ_zTXt` and `WRITE_zTXt` and the `zTXt` fields of `png_info` |

## 8. The private `png_struct` and `png_info` (`pngstruct.h`, `pnginfo.h`)

Applications see only the opaque `typedef struct png_struct_def png_struct` and
`typedef struct png_info_def png_info` (`png.h:437`, `png.h:451`); the definitions are
`struct png_struct_def` (`pngstruct.h:122`) and `struct png_info_def` (`pnginfo.h:31`). A read `png_struct` is
built on the stack as `create_struct` by `png_create_png_struct`, zeroed, given the compile-time limits
(`png.c:273-291`), the memory and error functions (`png.c:299`, `png.c:311`), and then copied whole into the
allocation with `*png_ptr = create_struct` (`png.c:350`); every field not named in "Set by" below is therefore 0/NULL
until some function sets it. The reader then adds its own defaults in `png_create_read_struct_2`
(`pngread.c:52-69`).

**How the tables were built, and what they do not show.** "Set by" and "Read by" are complete lists of *functions* (and
`#define` macro bodies, written `macro `NAME``) of the reader-side sources (`png.c`, `pngerror.c`, `pngget.c`, `pngmem.c`,
`pngpread.c`, `pngread.c`, `pngrio.c`, `pngrtran.c`, `pngrutil.c`, `pngset.c`, `pngtrans.c`) that mention `png_ptr->field` (for
`png_struct`) or `info_ptr->field` (for `png_info`); nothing is cut off. Each entry is `function` (`file:line of the first
hit in that function`); a function that touches the field several times is listed once, at its first line, so the line is not
the only place. The scan is over whole statements, so an assignment whose `=` is on a later line than the field name (for
example `info_ptr->iccp_proflen =` and its value on the next line, `pngrutil.c:1482`) is still found. Rules:

- **Set** means the field, or something reached through it (`field.member`, `field[i]`), is the target of `=`, `|=`, `&=`,
  `+=`, `-=`, `++` or `--`; so clearing a bit with `&= ~` and storing NULL both count as a set, and a read-modify-write
  (`|=`, `&=`, `+=`, `++`) is listed under "Set by" only, not again under "Read by". A write through a pointer field
  (`png_ptr->row_buf[i] = ...`) counts as a set of the field although the pointer itself does not change.
- **Out-parameters.** `&png_ptr->field` or `&(info_ptr->field...)` handed to another function counts as a set: this is how
  `png_build_gamma_table` fills `gamma_table`, `gamma_16_table`, `gamma_to_1`, `gamma_from_1` and the 16-bit tables
  (`png_build_8bit_table` and `png_build_16bit_table`, `png.c:3665-3757`), how zlib is handed `&png_ptr->zstream`
  (`inflateInit2`, `inflateReset2`, `inflateEnd`, `inflate`: section 8.1.1), and how `png_read_data` fills
  `info_ptr->signature` (`pngrutil.c:132`). A scan for `field =` alone misses all of these. The callee may also read what
  it is given; that is not recorded. The array `png_ptr->time_buffer` is passed without `&` to
  `png_convert_to_rfc1123_buffer` (`png.c:801`), which writes it; this one was entered by hand.
- **Macros** that hide the access were resolved by hand: `png_file_has_chunk` and `png_file_add_chunk` (`chunks`,
  `pngstruct.h:113-119`), `png_chunk_max` (reads `user_chunk_malloc_max`, `pngpriv.h:1126`) and `PNG_INFLATE` (works on
  `&(pp)->zstream`, `pngpriv.h:1731`); the entries name the function that uses the macro.
- **Not seen:** whole-struct writes (`memset`, `*png_ptr = create_struct`, `png_info_init_3`'s clearing), accesses through
  differently named pointers, a helper that is handed `png_ptr` and changes a field itself (such a helper is listed in its
  own row), and the write-side files. "Writer" says whether any of `pngwio.c`, `pngwrite.c`, `pngwtran.c`, `pngwutil.c`
  mentions the field at all; it is not analysed further. A field that shows "-" for both set and read is not referenced by
  the reader-side code in this build.
- `png_info::iccp_proflen` is never read by the reader-side code: `png_get_iCCP` derives the length from the first four bytes
  of the stored profile (`pngget.c:730`).

Every field is conditional on the build options shown in the "Comment" of the header, which this table does not repeat;
for the default build (section 0) all the fields shown exist unless noted.

### 8.1 `png_struct` fields (`pngstruct.h:122-460`)

| Field | Type | Comment in `pngstruct.h` | Set by | Read by | Writer |
|---|---|---|---|---|---|
| `jmp_buf_local` | `jmp_buf` (`pngstruct.h:125`) | New name in 1.6.0 for jmp_buf in png_struct | `png_set_longjmp_fn` (`pngerror.c:565`), `png_free_jmpbuf` (`pngerror.c:629`) | `png_set_longjmp_fn` (`pngerror.c:564`) | no |
| `longjmp_fn` | `png_longjmp_ptr` (`pngstruct.h:126`) | setjmp non-local goto function. | `png_set_longjmp_fn` (`pngerror.c:608`), `png_free_jmpbuf` (`pngerror.c:638`) | `png_longjmp` (`pngerror.c:676`) | no |
| `jmp_buf_ptr` | `jmp_buf *` (`pngstruct.h:127`) | passed to longjmp_fn | `png_set_longjmp_fn` (`pngerror.c:565`), `png_free_jmpbuf` (`pngerror.c:636`) | `png_set_longjmp_fn` (`pngerror.c:560`), `png_free_jmpbuf` (`pngerror.c:617`), `png_longjmp` (`pngerror.c:677`) | no |
| `jmp_buf_size` | `size_t` (`pngstruct.h:128`) | size of the above, if allocated | `png_set_longjmp_fn` (`pngerror.c:562`), `png_free_jmpbuf` (`pngerror.c:637`) | `png_set_longjmp_fn` (`pngerror.c:581`), `png_free_jmpbuf` (`pngerror.c:622`) | no |
| `error_fn` | `png_error_ptr` (`pngstruct.h:130`) | function for printing errors and aborting | `png_set_error_fn` (`pngerror.c:725`) | `png_error` (`pngerror.c:42`), `png_err` (`pngerror.c:60`) | no |
| `warning_fn` | `png_error_ptr` (`pngstruct.h:132`) | function for printing warnings | `png_set_error_fn` (`pngerror.c:727`) | `png_warning` (`pngerror.c:180`) | no |
| `error_ptr` | `png_voidp` (`pngstruct.h:134`) | user supplied struct for error functions | `png_set_error_fn` (`pngerror.c:724`) | `png_get_error_ptr` (`pngerror.c:744`), `png_safe_error` (`pngerror.c:768`), `png_safe_warning` (`pngerror.c:803`) | no |
| `write_data_fn` | `png_rw_ptr` (`pngstruct.h:135`) | function for writing output data | `png_set_read_fn` (`pngrio.c:108`) | `png_set_read_fn` (`pngrio.c:106`) | yes |
| `read_data_fn` | `png_rw_ptr` (`pngstruct.h:136`) | function for reading input data | `png_image_memory_read` (`pngread.c:1453`), `png_set_read_fn` (`pngrio.c:96`) | `png_read_data` (`pngrio.c:35`) | yes |
| `io_ptr` | `png_voidp` (`pngstruct.h:137`) | ptr to application struct for I/O functions | `png_init_io` (`png.c:715`), `png_image_free_function` (`png.c:3981`), `png_image_begin_read_from_stdio` (`pngread.c:1351`), `png_image_begin_read_from_file` (`pngread.c:1381`), `png_image_memory_read` (`pngread.c:1452`), `png_set_read_fn` (`pngrio.c:92`) | `png_get_io_ptr` (`png.c:696`), `png_image_free_function` (`png.c:3975`), `png_get_progressive_ptr` (`pngpread.c:943`), `png_image_memory_read` (`pngread.c:1412`), `png_default_read_data` (`pngrio.c:59`) | yes |
| `read_user_transform_fn` | `png_user_transform_ptr` (`pngstruct.h:140`) | user read transform | `png_set_read_user_transform_fn` (`pngrtran.c:1140`) | `png_do_read_transformations` (`pngrtran.c:5153`) | no |
| `write_user_transform_fn` | `png_user_transform_ptr` (`pngstruct.h:144`) | user write transform | - | - | yes |
| `user_transform_ptr` | `png_voidp` (`pngstruct.h:151`) | user supplied struct for user transform | `png_set_user_transform_info` (`pngtrans.c:851`) | `png_get_user_transform_ptr` (`pngtrans.c:869`) | no |
| `user_transform_depth` | `png_byte` (`pngstruct.h:152`) | bit depth of user transformed pixels | `png_set_user_transform_info` (`pngtrans.c:852`) | `png_read_transform_info` (`pngrtran.c:2258`), `png_do_read_transformations` (`pngrtran.c:5165`), `png_read_start_row` (`pngrutil.c:4579`) | no |
| `user_transform_channels` | `png_byte` (`pngstruct.h:153`) | channels in user transformed pixels | `png_set_user_transform_info` (`pngtrans.c:853`) | `png_read_transform_info` (`pngrtran.c:2261`), `png_do_read_transformations` (`pngrtran.c:5168`), `png_read_start_row` (`pngrutil.c:4580`) | no |
| `mode` | `png_uint_32` (`pngstruct.h:157`) | tells us where we are in the PNG file | `png_push_read_chunk` (`pngpread.c:198`), `png_push_read_IDAT` (`pngpread.c:418`), `png_create_read_struct_2` (`pngread.c:52`), `png_read_info` (`pngread.c:127`), `png_read_end` (`pngread.c:712`), `png_init_read_transformations` (`pngrtran.c:1556`), `png_read_sig` (`pngrutil.c:144`), `png_handle_IHDR` (`pngrutil.c:919`), `png_handle_PLTE` (`pngrutil.c:1061`), `png_handle_IEND` (`pngrutil.c:1096`), `png_handle_tIME` (`pngrutil.c:2359`), `png_read_IDAT_data` (`pngrutil.c:4281`), `png_read_finish_IDAT` (`pngrutil.c:4339`) | `png_check_IHDR` (`png.c:2089`), `png_benign_error` (`pngerror.c:313`), `png_chunk_report` (`pngerror.c:487`), `png_get_compression_buffer_size` (`pngget.c:1295`), `png_push_read_chunk` (`pngpread.c:194`), `png_push_read_IDAT` (`pngpread.c:406`), `png_read_info` (`pngread.c:117`), `png_read_row` (`pngread.c:443`), `png_read_end` (`pngread.c:730`), `png_rtran_ok` (`pngrtran.c:123`), `png_do_read_transformations` (`pngrtran.c:5010`), `png_handle_PLTE` (`pngrutil.c:999`), `png_handle_tRNS` (`pngrutil.c:1738`), `png_handle_bKGD` (`pngrutil.c:1791`), `png_handle_tIME` (`pngrutil.c:2358`), `png_cache_unknown_chunk` (`pngrutil.c:2737`), `png_handle_chunk` (`pngrutil.c:3143`), `png_set_eXIf_1` (`pngset.c:336`), `png_set_tIME` (`pngset.c:1162`), `check_location` (`pngset.c:1393`), `png_set_unknown_chunks` (`pngset.c:1440`), `png_set_compression_buffer_size` (`pngset.c:1808`), `png_set_filler` (`pngtrans.c:158`), `png_set_user_transform_info` (`pngtrans.c:842`) | yes |
| `flags` | `png_uint_32` (`pngstruct.h:158`) | flags indicating various things to libpng | `png_user_version_check` (`png.c:222`), `png_process_IDAT_data` (`pngpread.c:547`), `png_create_read_struct_2` (`pngread.c:62`), `png_set_crc_action` (`pngrtran.c:55`), `png_rtran_ok` (`pngrtran.c:129`), `png_set_background_fixed` (`pngrtran.c:159`), `png_set_alpha_mode_fixed` (`pngrtran.c:409`), `png_init_palette_transformations` (`pngrtran.c:1218`), `png_init_rgb_transformations` (`pngrtran.c:1284`), `png_init_read_transformations` (`pngrtran.c:1501`), `png_inflate_claim` (`pngrutil.c:500`), `png_read_IDAT_data` (`pngrutil.c:4282`), `png_read_finish_IDAT` (`pngrutil.c:4340`), `png_read_start_row` (`pngrutil.c:4687`), `png_set_benign_errors` (`pngset.c:1937`), `png_set_filler` (`pngtrans.c:225`) | `png_calculate_crc` (`png.c:158`), `png_user_version_check` (`png.c:232`), `png_benign_error` (`pngerror.c:310`), `png_app_warning` (`pngerror.c:340`), `png_app_error` (`pngerror.c:353`), `png_chunk_benign_error` (`pngerror.c:463`), `png_push_read_IDAT` (`pngpread.c:424`), `png_process_IDAT_data` (`pngpread.c:516`), `png_read_update_info` (`pngread.c:178`), `png_start_read_image` (`pngread.c:209`), `png_read_row` (`pngread.c:301`), `png_read_image` (`pngread.c:620`), `png_read_end` (`pngread.c:729`), `png_image_read_composite` (`pngread.c:3219`), `png_image_read_direct` (`pngread.c:3985`), `png_rtran_ok` (`pngrtran.c:119`), `png_init_read_transformations` (`pngrtran.c:1794`), `png_do_compose` (`pngrtran.c:3351`), `png_do_read_transformations` (`pngrtran.c:4900`), `png_crc_error` (`pngrutil.c:273`), `png_crc_finish_critical` (`pngrutil.c:337`), `png_inflate_claim` (`pngrutil.c:482`), `png_handle_iCCP` (`pngrutil.c:1450`), `png_read_finish_IDAT` (`pngrutil.c:4325`), `png_set_user_transform_info` (`pngtrans.c:843`) | yes |
| `transformations` | `png_uint_32` (`pngstruct.h:159`) | which transformations to perform | `png_set_background_fixed` (`pngrtran.c:157`), `png_set_scale_16` (`pngrtran.c:195`), `png_set_strip_16` (`pngrtran.c:209`), `png_set_strip_alpha` (`pngrtran.c:222`), `png_set_alpha_mode_fixed` (`pngrtran.c:408`), `png_set_quantize` (`pngrtran.c:501`), `png_set_expand` (`pngrtran.c:956`), `png_set_palette_to_rgb` (`pngrtran.c:986`), `png_set_expand_gray_1_2_4_to_8` (`pngrtran.c:998`), `png_set_tRNS_to_alpha` (`pngrtran.c:1010`), `png_set_expand_16` (`pngrtran.c:1026`), `png_set_gray_to_rgb` (`pngrtran.c:1041`), `png_set_rgb_to_gray_fixed` (`pngrtran.c:1060`), `png_set_read_user_transform_fn` (`pngrtran.c:1139`), `png_init_palette_transformations` (`pngrtran.c:1217`), `png_init_rgb_transformations` (`pngrtran.c:1283`), `png_init_read_transformations` (`pngrtran.c:1455`), `png_read_transform_info` (`pngrtran.c:2166`), `png_read_start_row` (`pngrutil.c:4507`), `png_set_bgr` (`pngtrans.c:27`), `png_set_swap` (`pngtrans.c:42`), `png_set_packing` (`pngtrans.c:58`), `png_set_packswap` (`pngtrans.c:77`), `png_set_shift` (`pngtrans.c:119`), `png_set_interlace_handling` (`pngtrans.c:133`), `png_set_filler` (`pngtrans.c:222`), `png_set_add_alpha` (`pngtrans.c:243`), `png_set_swap_alpha` (`pngtrans.c:258`), `png_set_invert_alpha` (`pngtrans.c:272`), `png_set_invert_mono` (`pngtrans.c:285`) | `png_build_gamma_table` (`png.c:3668`), `png_push_process_row` (`pngpread.c:638`), `png_read_push_finish_row` (`pngpread.c:870`), `png_read_row` (`pngread.c:317`), `png_read_image` (`pngread.c:629`), `png_image_read_background` (`pngread.c:3359`), `png_image_read_direct` (`pngread.c:3972`), `png_set_alpha_mode_fixed` (`pngrtran.c:451`), `png_init_palette_transformations` (`pngrtran.c:1233`), `png_init_rgb_transformations` (`pngrtran.c:1300`), `png_init_read_transformations` (`pngrtran.c:1491`), `png_read_transform_info` (`pngrtran.c:2086`), `png_do_read_transformations` (`pngrtran.c:4911`), `png_combine_row` (`pngrutil.c:3277`), `png_read_finish_row` (`pngrutil.c:4390`), `png_read_start_row` (`pngrutil.c:4425`), `png_set_add_alpha` (`pngtrans.c:242`) | yes |
| `zowner` | `png_uint_32` (`pngstruct.h:161`) | ID (chunk type) of zstream owner, 0 if none | `png_push_read_IDAT` (`pngpread.c:492`), `png_process_IDAT_data` (`pngpread.c:548`), `png_inflate_claim` (`pngrutil.c:440`), `png_decompress_chunk` (`pngrutil.c:819`), `png_handle_iCCP` (`pngrutil.c:1502`), `png_read_finish_IDAT` (`pngrutil.c:4350`) | `png_inflate_claim` (`pngrutil.c:428`), `png_inflate` (`pngrutil.c:566`), `png_inflate_read` (`pngrutil.c:847`), `png_read_finish_IDAT` (`pngrutil.c:4347`), `png_set_compression_buffer_size` (`pngset.c:1818`) | yes |
| `zstream` | `z_stream` (`pngstruct.h:162`) | decompression structure | `png_reset_zstream` (`png.c:985`), `png_zstream_error` (`png.c:1013`), `png_push_read_chunk` (`pngpread.c:274`), `png_process_IDAT_data` (`pngpread.c:508`), `png_read_destroy` (`pngread.c:799`), `png_inflate_detach_buffers` (`pngrutil.c:414`), `png_inflate_claim` (`pngrutil.c:485`), `png_zlib_inflate` (`pngrutil.c:537`), `png_inflate` (`pngrutil.c:581`), `png_decompress_chunk` (`pngrutil.c:730`), `png_inflate_read` (`pngrutil.c:852`), `png_handle_iCCP` (`pngrutil.c:1389`), `png_read_IDAT_data` (`pngrutil.c:4185`), `png_read_finish_IDAT` (`pngrutil.c:4332`) | `png_zstream_error` (`png.c:1009`), `png_process_IDAT_data` (`pngpread.c:515`), `png_zlib_inflate` (`pngrutil.c:533`), `png_inflate` (`pngrutil.c:605`), `png_inflate_read` (`pngrutil.c:857`), `png_handle_iCCP` (`pngrutil.c:1507`), `png_handle_zTXt` (`pngrutil.c:2559`), `png_handle_iTXt` (`pngrutil.c:2675`), `png_read_IDAT_data` (`pngrutil.c:4196`), `png_read_start_row` (`pngrutil.c:4685`) | yes |
| `zbuffer_list` | `png_compression_bufferp` (`pngstruct.h:165`) | Created on demand during write | `png_set_compression_buffer_size` (`pngset.c:1851`) | - | yes |
| `zbuffer_size` | `uInt` (`pngstruct.h:166`) | size of the actual buffer | `png_set_compression_buffer_size` (`pngset.c:1852`) | `png_get_compression_buffer_size` (`pngget.c:1307`), `png_set_compression_buffer_size` (`pngset.c:1849`) | yes |
| `zlib_level` | `int` (`pngstruct.h:168`) | holds zlib compression level | - | - | yes |
| `zlib_method` | `int` (`pngstruct.h:169`) | holds zlib compression method | - | - | yes |
| `zlib_window_bits` | `int` (`pngstruct.h:170`) | holds zlib compression window bits | - | - | yes |
| `zlib_mem_level` | `int` (`pngstruct.h:171`) | holds zlib compression memory level | - | - | yes |
| `zlib_strategy` | `int` (`pngstruct.h:172`) | holds zlib compression strategy | - | - | yes |
| `zlib_text_level` | `int` (`pngstruct.h:176`) | holds zlib compression level | - | - | yes |
| `zlib_text_method` | `int` (`pngstruct.h:177`) | holds zlib compression method | - | - | yes |
| `zlib_text_window_bits` | `int` (`pngstruct.h:178`) | holds zlib compression window bits | - | - | yes |
| `zlib_text_mem_level` | `int` (`pngstruct.h:179`) | holds zlib compression memory level | - | - | yes |
| `zlib_text_strategy` | `int` (`pngstruct.h:180`) | holds zlib compression strategy | - | - | yes |
| `zlib_set_level` | `int` (`pngstruct.h:185`) | Actual values set into the zstream on write | - | - | yes |
| `zlib_set_method` | `int` (`pngstruct.h:186`) | - | - | - | yes |
| `zlib_set_window_bits` | `int` (`pngstruct.h:187`) | - | - | - | yes |
| `zlib_set_mem_level` | `int` (`pngstruct.h:188`) | - | - | - | yes |
| `zlib_set_strategy` | `int` (`pngstruct.h:189`) | - | - | - | yes |
| `chunks` | `png_uint_32` (`pngstruct.h:192`) | one bit per known chunk seen (`PNG_CF_`; the write side is "NYI") | `png_handle_chunk` (`pngrutil.c:3222`) | `png_handle_chunk` (`pngrutil.c:3158`) | no |
| `width` | `png_uint_32` (`pngstruct.h:197`) | width of image in pixels | `png_handle_IHDR` (`pngrutil.c:933`) | `png_read_push_finish_row` (`pngpread.c:854`), `png_read_row` (`pngread.c:377`), `png_image_read_header` (`pngread.c:1290`), `png_handle_IHDR` (`pngrutil.c:967`), `png_combine_row` (`pngrutil.c:3240`), `png_read_finish_row` (`pngrutil.c:4385`), `png_read_start_row` (`pngrutil.c:4432`) | yes |
| `height` | `png_uint_32` (`pngstruct.h:198`) | height of image in pixels | `png_handle_IHDR` (`pngrutil.c:934`) | `png_push_process_row` (`pngpread.c:683`), `png_read_push_finish_row` (`pngpread.c:873`), `png_read_image` (`pngread.c:638`), `png_image_read_header` (`pngread.c:1291`), `png_read_finish_row` (`pngrutil.c:4392`), `png_read_start_row` (`pngrutil.c:4426`) | yes |
| `num_rows` | `png_uint_32` (`pngstruct.h:199`) | number of rows in current pass | `png_read_push_finish_row` (`pngpread.c:873`), `png_read_image` (`pngread.c:638`), `png_read_finish_row` (`pngrutil.c:4392`), `png_read_start_row` (`pngrutil.c:4426`) | `png_process_IDAT_data` (`pngpread.c:553`), `png_read_push_finish_row` (`pngpread.c:842`), `png_read_finish_row` (`pngrutil.c:4366`), `png_read_start_row` (`pngrutil.c:4661`) | yes |
| `usr_width` | `png_uint_32` (`pngstruct.h:200`) | width of row at start of write | - | - | yes |
| `rowbytes` | `size_t` (`pngstruct.h:201`) | size of row in bytes | `png_handle_IHDR` (`pngrutil.c:967`) | `png_read_push_finish_row` (`pngpread.c:849`), `png_handle_IHDR` (`pngrutil.c:970`), `png_read_finish_row` (`pngrutil.c:4376`), `png_read_start_row` (`pngrutil.c:4649`) | yes |
| `iwidth` | `png_uint_32` (`pngstruct.h:202`) | width of current interlaced row in pixels | `png_read_push_finish_row` (`pngpread.c:865`), `png_read_finish_row` (`pngrutil.c:4385`), `png_read_start_row` (`pngrutil.c:4432`) | `png_push_read_chunk` (`pngpread.c:276`), `png_process_IDAT_data` (`pngpread.c:529`), `png_push_process_row` (`pngpread.c:614`), `png_read_push_finish_row` (`pngpread.c:878`), `png_read_row` (`pngread.c:305`), `png_read_finish_row` (`pngrutil.c:4401`), `png_read_start_row` (`pngrutil.c:4660`) | no |
| `row_number` | `png_uint_32` (`pngstruct.h:203`) | current row in interlace pass | `png_read_push_finish_row` (`pngpread.c:841`), `png_read_finish_row` (`pngrutil.c:4365`) | `png_process_IDAT_data` (`pngpread.c:553`), `png_read_push_finish_row` (`pngpread.c:842`), `png_push_have_row` (`pngpread.c:901`), `png_read_row` (`pngread.c:296`), `png_read_finish_row` (`pngrutil.c:4366`), `png_get_current_row_number` (`pngtrans.c:881`) | yes |
| `chunk_name` | `png_uint_32` (`pngstruct.h:204`) | PNG_CHUNK() id of current chunk | `png_push_read_IDAT` (`pngpread.c:417`), `png_read_chunk_header` (`pngrutil.c:198`) | `png_calculate_crc` (`png.c:156`), `png_benign_error` (`pngerror.c:314`), `png_format_buffer` (`pngerror.c:383`), `png_get_text` (`pngget.c:1174`), `png_get_io_chunk_type` (`pngget.c:1352`), `png_push_read_chunk` (`pngpread.c:201`), `png_push_read_IDAT` (`pngpread.c:420`), `png_read_info` (`pngread.c:110`), `png_read_end` (`pngread.c:705`), `png_read_chunk_header` (`pngrutil.c:205`), `png_crc_error` (`pngrutil.c:271`), `png_crc_finish_critical` (`pngrutil.c:345`), `png_decompress_chunk` (`pngrutil.c:711`), `png_inflate_read` (`pngrutil.c:847`), `png_cache_unknown_chunk` (`pngrutil.c:2733`), `png_handle_unknown` (`pngrutil.c:2791`), `png_handle_chunk` (`pngrutil.c:3121`), `png_read_IDAT_data` (`pngrutil.c:4209`), `png_set_text_2` (`pngset.c:961`) | yes |
| `prev_row` | `png_bytep` (`pngstruct.h:205`) | buffer to save previous (unfiltered) row. | `png_push_process_row` (`pngpread.c:635`), `png_read_push_finish_row` (`pngpread.c:849`), `png_read_row` (`pngread.c:464`), `png_read_finish_row` (`pngrutil.c:4376`), `png_read_start_row` (`pngrutil.c:4638`) | `png_push_process_row` (`pngpread.c:625`), `png_read_row` (`pngread.c:454`) | yes |
| `row_buf` | `png_bytep` (`pngstruct.h:210`) | buffer to save current (unfiltered) row. | `png_read_row` (`pngread.c:447`), `png_read_start_row` (`pngrutil.c:4634`) | `png_push_read_chunk` (`pngpread.c:277`), `png_process_IDAT_data` (`pngpread.c:531`), `png_push_process_row` (`pngpread.c:621`), `png_read_row` (`pngread.c:448`), `png_do_read_transformations` (`pngrtran.c:4885`), `png_combine_row` (`pngrutil.c:3239`), `png_do_check_palette_indexes` (`pngtrans.c:742`) | yes |
| `try_row` | `png_bytep` (`pngstruct.h:216`) | buffer to save trial row when filtering | - | - | yes |
| `tst_row` | `png_bytep` (`pngstruct.h:217`) | buffer to save best trial row when filtering | - | - | yes |
| `info_rowbytes` | `size_t` (`pngstruct.h:219`) | Added in 1.5.4: cache of updated row bytes | `png_read_transform_info` (`pngrtran.c:2277`) | `png_combine_row` (`pngrutil.c:3258`) | no |
| `idat_size` | `png_uint_32` (`pngstruct.h:221`) | current IDAT size for read | `png_push_read_chunk` (`pngpread.c:271`), `png_push_read_IDAT` (`pngpread.c:430`), `png_read_info` (`pngread.c:152`), `png_read_IDAT_data` (`pngrutil.c:4205`) | `png_push_read_IDAT` (`pngpread.c:433`), `png_read_IDAT_data` (`pngrutil.c:4201`), `png_read_finish_IDAT` (`pngrutil.c:4357`) | no |
| `crc` | `png_uint_32` (`pngstruct.h:222`) | current chunk CRC value | `png_reset_crc` (`png.c:143`), `png_calculate_crc` (`png.c:198`) | `png_calculate_crc` (`png.c:176`), `png_crc_error` (`pngrutil.c:294`) | yes |
| `palette` | `png_colorp` (`pngstruct.h:223`) | palette from the input file | `png_read_destroy` (`pngread.c:788`), `png_set_quantize` (`pngrtran.c:821`), `png_init_read_transformations` (`pngrtran.c:2039`), `png_set_PLTE` (`pngset.c:814`) | `png_read_destroy` (`pngread.c:787`), `png_image_read_colormap` (`pngread.c:2681`), `png_set_quantize` (`pngrtran.c:816`), `png_init_palette_transformations` (`pngrtran.c:1238`), `png_init_read_transformations` (`pngrtran.c:1706`), `png_read_transform_info` (`pngrtran.c:2075`), `png_do_read_transformations` (`pngrtran.c:4928`), `png_handle_bKGD` (`pngrutil.c:1836`), `png_set_PLTE` (`pngset.c:813`) | yes |
| `num_palette` | `png_uint_16` (`pngstruct.h:224`) | number of color entries in palette | `png_set_quantize` (`pngrtran.c:826`), `png_set_PLTE` (`pngset.c:819`) | `png_read_end` (`pngread.c:698`), `png_image_read_header` (`pngread.c:1320`), `png_image_read_colormap` (`pngread.c:2692`), `png_init_read_transformations` (`pngrtran.c:1707`), `png_handle_tRNS` (`pngrutil.c:1745`), `png_handle_hIST` (`pngrutil.c:2068`), `png_do_check_palette_indexes` (`pngtrans.c:732`) | yes |
| `num_palette_max` | `int` (`pngstruct.h:228`) | maximum palette index found in IDAT | `png_set_check_for_invalid_index` (`pngset.c:1961`), `png_do_check_palette_indexes` (`pngtrans.c:754`) | `png_get_palette_max` (`pngget.c:1362`), `png_read_row` (`pngread.c:478`), `png_read_end` (`pngread.c:698`), `png_do_read_transformations` (`pngrtran.c:5118`), `png_do_check_palette_indexes` (`pngtrans.c:767`) | yes |
| `num_trans` | `png_uint_16` (`pngstruct.h:231`) | number of transparency values | `png_init_read_transformations` (`pngrtran.c:1510`), `png_handle_tRNS` (`pngrutil.c:1714`) | `png_get_valid` (`pngget.c:29`), `png_image_format` (`pngread.c:1194`), `png_image_read_colormap` (`pngread.c:1992`), `png_init_palette_transformations` (`pngrtran.c:1190`), `png_init_rgb_transformations` (`pngrtran.c:1273`), `png_init_read_transformations` (`pngrtran.c:1785`), `png_read_transform_info` (`pngrtran.c:2094`), `png_do_read_transformations` (`pngrtran.c:4916`), `png_handle_tRNS` (`pngrutil.c:1771`), `png_read_start_row` (`pngrutil.c:4466`) | yes |
| `compression` | `png_byte` (`pngstruct.h:232`) | file compression type (always 0) | - | - | no |
| `filter` | `png_byte` (`pngstruct.h:233`) | file filter type (always 0) | - | - | no |
| `interlaced` | `png_byte` (`pngstruct.h:234`) | PNG_INTERLACE_NONE, PNG_INTERLACE_ADAM7 | `png_handle_IHDR` (`pngrutil.c:936`) | `png_push_process_row` (`pngpread.c:656`), `png_read_push_finish_row` (`pngpread.c:846`), `png_read_row` (`pngread.c:361`), `png_read_image` (`pngread.c:628`), `png_image_read_and_map` (`pngread.c:2827`), `png_image_read_direct_scaled` (`pngread.c:3150`), `png_image_read_composite` (`pngread.c:3199`), `png_image_read_background` (`pngread.c:3373`), `png_image_read_direct` (`pngread.c:3772`), `png_combine_row` (`pngrutil.c:3294`), `png_read_finish_row` (`pngrutil.c:4369`), `png_read_start_row` (`pngrutil.c:4423`), `png_set_interlace_handling` (`pngtrans.c:131`) | yes |
| `pass` | `png_byte` (`pngstruct.h:235`) | current interlace pass (0 - 6) | `png_read_push_finish_row` (`pngpread.c:853`), `png_read_finish_row` (`pngrutil.c:4380`) | `png_process_IDAT_data` (`pngpread.c:554`), `png_push_process_row` (`pngpread.c:659`), `png_read_push_finish_row` (`pngpread.c:854`), `png_push_have_row` (`pngpread.c:902`), `png_read_row` (`pngread.c:296`), `png_combine_row` (`pngrutil.c:3241`), `png_read_finish_row` (`pngrutil.c:4382`), `png_read_start_row` (`pngrutil.c:4433`), `png_get_current_pass_number` (`pngtrans.c:890`) | yes |
| `do_filter` | `png_byte` (`pngstruct.h:236`) | row filter flags (see PNG_FILTER_ in png.h ) | - | - | yes |
| `color_type` | `png_byte` (`pngstruct.h:237`) | color type of file | `png_handle_IHDR` (`pngrutil.c:937`) | `png_build_gamma_table` (`png.c:3682`), `png_push_read_chunk` (`pngpread.c:215`), `png_push_process_row` (`pngpread.c:615`), `png_read_info` (`pngread.c:120`), `png_read_row` (`pngread.c:306`), `png_read_end` (`pngread.c:697`), `png_image_format` (`pngread.c:1183`), `png_image_read_header` (`pngread.c:1313`), `png_image_read_colormap` (`pngread.c:1991`), `png_set_rgb_to_gray_fixed` (`pngrtran.c:1075`), `png_init_rgb_transformations` (`pngrtran.c:1272`), `png_init_read_transformations` (`pngrtran.c:1555`), `png_do_read_transformations` (`pngrtran.c:5033`), `png_handle_IHDR` (`pngrutil.c:944`), `png_handle_PLTE` (`pngrutil.c:1005`), `png_handle_sBIT` (`pngrutil.c:1156`), `png_handle_iCCP` (`pngrutil.c:1408`), `png_handle_tRNS` (`pngrutil.c:1702`), `png_handle_bKGD` (`pngrutil.c:1789`), `png_read_start_row` (`pngrutil.c:4464`), `png_set_shift` (`pngtrans.c:95`), `png_set_filler` (`pngtrans.c:183`) | yes |
| `bit_depth` | `png_byte` (`pngstruct.h:238`) | bit depth of file | `png_handle_IHDR` (`pngrutil.c:935`) | `png_gamma_correct` (`png.c:3359`), `png_push_process_row` (`pngpread.c:616`), `png_read_row` (`pngread.c:307`), `png_image_format` (`pngread.c:1197`), `png_image_read_header` (`pngread.c:1316`), `png_image_read_colormap` (`pngread.c:2034`), `png_init_rgb_transformations` (`pngrtran.c:1310`), `png_init_read_transformations` (`pngrtran.c:1601`), `png_do_read_transformations` (`pngrtran.c:4916`), `png_handle_IHDR` (`pngrutil.c:966`), `png_handle_PLTE` (`pngrutil.c:1035`), `png_handle_sBIT` (`pngrutil.c:1165`), `png_handle_bKGD` (`pngrutil.c:1849`), `png_read_start_row` (`pngrutil.c:4457`), `png_set_swap` (`pngtrans.c:41`), `png_set_packing` (`pngtrans.c:56`), `png_set_packswap` (`pngtrans.c:76`), `png_set_shift` (`pngtrans.c:92`), `png_set_filler` (`pngtrans.c:190`) | yes |
| `usr_bit_depth` | `png_byte` (`pngstruct.h:239`) | bit depth of users row: write only | `png_set_packing` (`pngtrans.c:60`) | - | yes |
| `pixel_depth` | `png_byte` (`pngstruct.h:240`) | number of bits per pixel | `png_handle_IHDR` (`pngrutil.c:966`) | `png_push_read_chunk` (`pngpread.c:275`), `png_process_IDAT_data` (`pngpread.c:528`), `png_push_process_row` (`pngpread.c:618`), `png_read_row` (`pngread.c:309`), `png_handle_IHDR` (`pngrutil.c:967`), `png_read_start_row` (`pngrutil.c:4444`) | yes |
| `channels` | `png_byte` (`pngstruct.h:241`) | number of channels in file | `png_handle_IHDR` (`pngrutil.c:949`) | `png_push_process_row` (`pngpread.c:617`), `png_read_row` (`pngread.c:308`), `png_handle_IHDR` (`pngrutil.c:966`), `png_handle_sBIT` (`pngrutil.c:1164`) | yes |
| `usr_channels` | `png_byte` (`pngstruct.h:243`) | channels at start of write: write only | `png_set_filler` (`pngtrans.c:186`) | - | yes |
| `sig_bytes` | `png_byte` (`pngstruct.h:245`) | magic bytes read/written from start of file | `png_set_sig_bytes` (`png.c:68`), `png_push_read_sig` (`pngpread.c:160`), `png_read_sig` (`pngrutil.c:133`) | `png_push_read_sig` (`pngpread.c:150`), `png_read_sig` (`pngrutil.c:121`) | yes |
| `maximum_pixel_depth` | `png_byte` (`pngstruct.h:246`) | - | `png_read_start_row` (`pngrutil.c:4590`) | `png_push_process_row` (`pngpread.c:646`), `png_read_row` (`pngread.c:488`) | yes |
| `transformed_pixel_depth` | `png_byte` (`pngstruct.h:248`) | - | `png_push_process_row` (`pngpread.c:645`), `png_read_row` (`pngread.c:487`), `png_read_start_row` (`pngrutil.c:4591`) | `png_push_process_row` (`pngpread.c:643`), `png_read_row` (`pngread.c:485`), `png_combine_row` (`pngrutil.c:3238`) | yes |
| `zstream_start` | `png_byte` (`pngstruct.h:251`) | at start of an input zlib stream | `png_inflate_claim` (`pngrutil.c:469`), `png_zlib_inflate` (`pngrutil.c:541`) | `png_zlib_inflate` (`pngrutil.c:533`) | no |
| `filler` | `png_uint_16` (`pngstruct.h:254`) | filler bytes for pixel expansion | `png_set_filler` (`pngtrans.c:169`) | `png_do_read_transformations` (`pngrtran.c:5135`) | no |
| `background_gamma_type` | `png_byte` (`pngstruct.h:259`) | - | `png_set_background_fixed` (`pngrtran.c:163`), `png_set_alpha_mode_fixed` (`pngrtran.c:448`), `png_init_read_transformations` (`pngrtran.c:1941`) | `png_init_read_transformations` (`pngrtran.c:1679`) | no |
| `background_gamma` | `png_fixed_point` (`pngstruct.h:260`) | - | `png_set_background_fixed` (`pngrtran.c:162`), `png_set_alpha_mode_fixed` (`pngrtran.c:447`) | `png_init_read_transformations` (`pngrtran.c:1680`) | no |
| `background` | `png_color_16` (`pngstruct.h:261`) | background color in screen gamma space | `png_set_background_fixed` (`pngrtran.c:161`), `png_set_alpha_mode_fixed` (`pngrtran.c:446`), `png_init_palette_transformations` (`pngrtran.c:1237`), `png_init_rgb_transformations` (`pngrtran.c:1337`), `png_init_read_transformations` (`pngrtran.c:1572`) | `png_set_alpha_mode_fixed` (`pngrtran.c:446`), `png_init_palette_transformations` (`pngrtran.c:1238`), `png_init_rgb_transformations` (`pngrtran.c:1307`), `png_init_read_transformations` (`pngrtran.c:1568`), `png_read_transform_info` (`pngrtran.c:2127`), `png_do_compose` (`pngrtran.c:3378`) | yes |
| `background_1` | `png_color_16` (`pngstruct.h:263`) | background normalized to gamma 1.0 | `png_init_read_transformations` (`pngrtran.c:1655`) | `png_init_read_transformations` (`pngrtran.c:1934`), `png_do_compose` (`pngrtran.c:3769`) | no |
| `output_flush_fn` | `png_flush_ptr` (`pngstruct.h:268`) | Function for flushing output | `png_set_read_fn` (`pngrio.c:116`) | - | yes |
| `flush_dist` | `png_uint_32` (`pngstruct.h:269`) | how many rows apart to flush, 0 - no flush | - | - | yes |
| `flush_rows` | `png_uint_32` (`pngstruct.h:270`) | number of rows written since last flush | - | - | yes |
| `chromaticities` | `png_xy` (`pngstruct.h:274`) | From mDVC, cICP, [iCCP], sRGB or cHRM | `png_set_rgb_coefficients` (`png.c:1898`), `png_image_is_not_sRGB` (`pngread.c:1263`), `png_handle_cHRM` (`pngrutil.c:1276`), `png_handle_mDCV` (`pngrutil.c:1996`) | - | no |
| `gamma_shift` | `int` (`pngstruct.h:278`) | number of "insignificant" bits in 16-bit gamma | `png_build_gamma_table` (`png.c:3733`) | `png_destroy_gamma_table` (`png.c:3554`), `png_do_rgb_to_gray` (`pngrtran.c:3254`), `png_do_compose` (`pngrtran.c:3350`), `png_do_gamma` (`pngrtran.c:4089`), `png_do_encode_alpha` (`pngrtran.c:4315`) | no |
| `screen_gamma` | `png_fixed_point` (`pngstruct.h:279`) | screen gamma value (display exponent) | `png_set_alpha_mode_fixed` (`pngrtran.c:438`), `png_set_gamma_fixed` (`pngrtran.c:930`), `png_init_gamma_values` (`pngrtran.c:1418`) | `png_build_gamma_table` (`png.c:3643`), `png_image_read_colormapped` (`pngread.c:3048`), `png_resolve_file_gamma` (`pngrtran.c:1381`), `png_init_gamma_values` (`pngrtran.c:1400`), `png_init_read_transformations` (`pngrtran.c:1518`) | no |
| `file_gamma` | `png_fixed_point` (`pngstruct.h:280`) | file gamma value (encoding exponent) | `png_set_gamma_fixed` (`pngrtran.c:929`), `png_init_gamma_values` (`pngrtran.c:1417`) | `png_build_gamma_table` (`png.c:3642`), `png_resolve_file_gamma` (`pngrtran.c:1365`), `png_init_read_transformations` (`pngrtran.c:1673`), `png_read_transform_info` (`pngrtran.c:2140`) | no |
| `chunk_gamma` | `png_fixed_point` (`pngstruct.h:281`) | from cICP, iCCP, sRGB or gAMA | `png_handle_gAMA` (`pngrutil.c:1136`), `png_handle_sRGB` (`pngrutil.c:1322`) | `png_resolve_file_gamma` (`pngrtran.c:1369`), `png_handle_gAMA` (`pngrutil.c:1135`), `png_handle_sRGB` (`pngrutil.c:1321`) | no |
| `default_gamma` | `png_fixed_point` (`pngstruct.h:282`) | from png_set_alpha_mode | `png_image_read_colormap` (`pngread.c:2036`), `png_set_alpha_mode_fixed` (`pngrtran.c:385`) | `png_set_alpha_mode_fixed` (`pngrtran.c:381`), `png_resolve_file_gamma` (`pngrtran.c:1373`) | no |
| `gamma_table` | `png_bytep` (`pngstruct.h:284`) | gamma table for 8-bit depth files | `png_destroy_gamma_table` (`png.c:3548`), `png_build_gamma_table` (`png.c:3665`) | `png_destroy_gamma_table` (`png.c:3547`), `png_build_gamma_table` (`png.c:3632`), `png_init_read_transformations` (`pngrtran.c:1712`), `png_do_rgb_to_gray` (`pngrtran.c:3191`), `png_do_compose` (`pngrtran.c:3344`), `png_do_gamma` (`pngrtran.c:4087`) | no |
| `gamma_16_table` | `png_uint_16pp` (`pngstruct.h:285`) | gamma table for 16-bit depth files | `png_destroy_gamma_table` (`png.c:3560`), `png_build_gamma_table` (`png.c:3741`) | `png_destroy_gamma_table` (`png.c:3551`), `png_build_gamma_table` (`png.c:3632`), `png_do_rgb_to_gray` (`pngrtran.c:3252`), `png_do_compose` (`pngrtran.c:3347`), `png_do_gamma` (`pngrtran.c:4088`) | no |
| `gamma_from_1` | `png_bytep` (`pngstruct.h:289`) | converts from 1.0 to screen | `png_destroy_gamma_table` (`png.c:3568`), `png_build_gamma_table` (`png.c:3672`) | `png_destroy_gamma_table` (`png.c:3567`), `png_init_read_transformations` (`pngrtran.c:1804`), `png_do_rgb_to_gray` (`pngrtran.c:3163`), `png_do_compose` (`pngrtran.c:3345`), `png_do_encode_alpha` (`pngrtran.c:4296`) | no |
| `gamma_to_1` | `png_bytep` (`pngstruct.h:290`) | converts from file to 1.0 | `png_destroy_gamma_table` (`png.c:3570`), `png_build_gamma_table` (`png.c:3670`) | `png_destroy_gamma_table` (`png.c:3569`), `png_init_read_transformations` (`pngrtran.c:1716`), `png_do_rgb_to_gray` (`pngrtran.c:3163`), `png_do_compose` (`pngrtran.c:3346`) | no |
| `gamma_16_from_1` | `png_uint_16pp` (`pngstruct.h:291`) | converts from 1.0 to screen | `png_destroy_gamma_table` (`png.c:3582`), `png_build_gamma_table` (`png.c:3757`) | `png_destroy_gamma_table` (`png.c:3573`), `png_do_rgb_to_gray` (`pngrtran.c:3235`), `png_do_compose` (`pngrtran.c:3348`), `png_do_encode_alpha` (`pngrtran.c:4314`) | no |
| `gamma_16_to_1` | `png_uint_16pp` (`pngstruct.h:292`) | converts from file to 1.0 | `png_destroy_gamma_table` (`png.c:3593`), `png_build_gamma_table` (`png.c:3750`) | `png_destroy_gamma_table` (`png.c:3584`), `png_do_rgb_to_gray` (`pngrtran.c:3235`), `png_do_compose` (`pngrtran.c:3349`) | no |
| `sig_bit` | `png_color_8` (`pngstruct.h:297`) | significant bits in each available channel | `png_handle_sBIT` (`pngrutil.c:1192`) | `png_build_gamma_table` (`png.c:3684`), `png_init_read_transformations` (`pngrtran.c:2025`) | yes |
| `shift` | `png_color_8` (`pngstruct.h:301`) | shift for significant bit transformation | `png_do_read_transformations` (`pngrtran.c:5107`), `png_set_shift` (`pngtrans.c:120`) | - | yes |
| `trans_alpha` | `png_bytep` (`pngstruct.h:306`) | alpha values for paletted files | `png_read_destroy` (`pngread.c:796`), `png_init_palette_transformations` (`pngrtran.c:1255`), `png_set_tRNS` (`pngset.c:1227`) | `png_read_destroy` (`pngread.c:795`), `png_image_read_colormap` (`pngread.c:2680`), `png_init_palette_transformations` (`pngrtran.c:1197`), `png_init_read_transformations` (`pngrtran.c:1786`), `png_do_read_transformations` (`pngrtran.c:4928`), `png_set_tRNS` (`pngset.c:1226`) | yes |
| `trans_color` | `png_color_16` (`pngstruct.h:307`) | transparent color for non-paletted files | `png_init_rgb_transformations` (`pngrtran.c:1342`), `png_do_read_transformations` (`pngrtran.c:4936`), `png_handle_tRNS` (`pngrutil.c:1715`) | `png_image_read_colormap` (`pngread.c:2068`), `png_init_rgb_transformations` (`pngrtran.c:1308`), `png_do_compose` (`pngrtran.c:3374`) | yes |
| `read_row_fn` | `png_read_status_ptr` (`pngstruct.h:310`) | called after each row is decoded | `png_set_read_status_fn` (`pngread.c:863`) | `png_read_row` (`pngread.c:522`) | no |
| `write_row_fn` | `png_write_status_ptr` (`pngstruct.h:311`) | called after each row is encoded | - | - | yes |
| `info_fn` | `png_progressive_info_ptr` (`pngstruct.h:313`) | called after header data fully read | `png_set_progressive_read_fn` (`pngpread.c:930`) | `png_push_have_info` (`pngpread.c:886`) | no |
| `row_fn` | `png_progressive_row_ptr` (`pngstruct.h:314`) | called after a prog. row is decoded | `png_set_progressive_read_fn` (`pngpread.c:931`) | `png_push_have_row` (`pngpread.c:900`) | no |
| `end_fn` | `png_progressive_end_ptr` (`pngstruct.h:315`) | called after image is complete | `png_set_progressive_read_fn` (`pngpread.c:932`) | `png_push_have_end` (`pngpread.c:893`) | no |
| `save_buffer_ptr` | `png_bytep` (`pngstruct.h:316`) | current location in save_buffer | `png_push_fill_buffer` (`pngpread.c:314`), `png_push_save_buffer` (`pngpread.c:389`), `png_push_read_IDAT` (`pngpread.c:457`) | `png_push_fill_buffer` (`pngpread.c:309`), `png_push_save_buffer` (`pngpread.c:338`), `png_push_read_IDAT` (`pngpread.c:450`) | no |
| `save_buffer` | `png_bytep` (`pngstruct.h:317`) | buffer for previously read data | `png_push_save_buffer` (`pngpread.c:366`), `png_read_destroy` (`pngread.c:803`) | `png_push_save_buffer` (`pngpread.c:338`), `png_read_destroy` (`pngread.c:802`) | no |
| `current_buffer_ptr` | `png_bytep` (`pngstruct.h:318`) | current location in current_buffer | `png_push_fill_buffer` (`pngpread.c:329`), `png_push_restore_buffer` (`pngpread.c:400`), `png_push_read_IDAT` (`pngpread.c:483`) | `png_push_fill_buffer` (`pngpread.c:326`), `png_push_save_buffer` (`pngpread.c:385`), `png_push_read_IDAT` (`pngpread.c:476`) | no |
| `current_buffer` | `png_bytep` (`pngstruct.h:319`) | buffer for recently used data | `png_push_restore_buffer` (`pngpread.c:397`) | `png_push_restore_buffer` (`pngpread.c:400`) | no |
| `push_length` | `png_uint_32` (`pngstruct.h:320`) | size of current input chunk | `png_push_read_chunk` (`pngpread.c:197`), `png_push_read_IDAT` (`pngpread.c:414`) | macro `PNG_PUSH_SAVE_BUFFER_IF_FULL` (`pngpread.c:28`), `png_push_read_chunk` (`pngpread.c:223`), `png_push_read_IDAT` (`pngpread.c:430`) | no |
| `skip_length` | `png_uint_32` (`pngstruct.h:321`) | bytes to skip in input data | - | - | no |
| `save_buffer_size` | `size_t` (`pngstruct.h:322`) | amount of data now in save_buffer | `png_push_fill_buffer` (`pngpread.c:313`), `png_push_save_buffer` (`pngpread.c:386`), `png_push_read_IDAT` (`pngpread.c:456`) | `png_process_data_pause` (`pngpread.c:83`), `png_push_fill_buffer` (`pngpread.c:299`), `png_push_save_buffer` (`pngpread.c:336`), `png_push_restore_buffer` (`pngpread.c:399`), `png_push_read_IDAT` (`pngpread.c:433`) | no |
| `save_buffer_max` | `size_t` (`pngstruct.h:323`) | total size of save_buffer | `png_push_save_buffer` (`pngpread.c:380`) | `png_push_save_buffer` (`pngpread.c:353`) | no |
| `buffer_size` | `size_t` (`pngstruct.h:324`) | total amount of available input data | `png_process_data_pause` (`pngpread.c:78`), `png_process_some_data` (`pngpread.c:135`), `png_push_fill_buffer` (`pngpread.c:312`), `png_push_save_buffer` (`pngpread.c:390`), `png_push_restore_buffer` (`pngpread.c:399`), `png_push_read_IDAT` (`pngpread.c:455`) | macro `PNG_PUSH_SAVE_BUFFER_IF_FULL` (`pngpread.c:28`), macro `PNG_PUSH_SAVE_BUFFER_IF_LT` (`pngpread.c:31`), `png_process_data` (`pngpread.c:58`), `png_process_data_pause` (`pngpread.c:77`), `png_push_read_sig` (`pngpread.c:153`) | no |
| `current_buffer_size` | `size_t` (`pngstruct.h:325`) | amount of data now in current_buffer | `png_push_fill_buffer` (`pngpread.c:328`), `png_push_save_buffer` (`pngpread.c:387`), `png_push_restore_buffer` (`pngpread.c:398`), `png_push_read_IDAT` (`pngpread.c:482`) | `png_push_fill_buffer` (`pngpread.c:316`), `png_push_save_buffer` (`pngpread.c:352`), `png_push_read_IDAT` (`pngpread.c:460`) | no |
| `process_mode` | `int` (`pngstruct.h:326`) | what push library is currently doing | `png_push_read_sig` (`pngpread.c:175`), `png_push_read_chunk` (`pngpread.c:219`), `png_push_read_IDAT` (`pngpread.c:422`) | `png_process_some_data` (`pngpread.c:113`) | no |
| `cur_palette` | `int` (`pngstruct.h:327`) | current push library palette index | - | - | no |
| `palette_lookup` | `png_bytep` (`pngstruct.h:331`) | lookup table for quantizing | `png_read_destroy` (`pngread.c:779`), `png_set_quantize` (`pngrtran.c:839`) | `png_read_destroy` (`pngread.c:778`), `png_read_transform_info` (`pngrtran.c:2198`), `png_do_read_transformations` (`pngrtran.c:5074`) | no |
| `quantize_index` | `png_bytep` (`pngstruct.h:332`) | index translation for palette files | `png_read_destroy` (`pngread.c:781`), `png_set_quantize` (`pngrtran.c:517`) | `png_read_destroy` (`pngread.c:780`), `png_set_quantize` (`pngrtran.c:516`), `png_do_read_transformations` (`pngrtran.c:5074`) | no |
| `options` | `png_uint_32` (`pngstruct.h:337`) | On/off state (up to 16 options) | `png_set_option` (`png.c:3778`) | `png_set_option` (`png.c:3776`), `png_inflate_claim` (`pngrutil.c:465`) | no |
| `time_buffer` | `char[29]` (`pngstruct.h:343`) | String to hold RFC 1123 time text | `png_convert_to_rfc1123` (`png.c:801`) | `png_convert_to_rfc1123` (`png.c:805`) | no |
| `free_me` | `png_uint_32` (`pngstruct.h:349`) | flags items libpng is responsible for freeing | - | - | no |
| `user_chunk_ptr` | `png_voidp` (`pngstruct.h:352`) | - | `png_set_read_user_chunk_fn` (`pngset.c:1771`) | `png_get_user_chunk_ptr` (`pngget.c:1284`) | no |
| `read_user_chunk_fn` | `png_user_chunk_ptr` (`pngstruct.h:354`) | user read chunk handler | `png_set_read_user_chunk_fn` (`pngset.c:1770`) | `png_handle_unknown` (`pngrutil.c:2803`) | no |
| `unknown_default` | `int` (`pngstruct.h:359`) | As PNG_HANDLE_* | `png_set_keep_unknown_chunks` (`pngset.c:1618`) | `png_handle_unknown` (`pngrutil.c:2839`) | yes |
| `num_chunk_list` | `unsigned int` (`pngstruct.h:360`) | Number of entries in the list | `png_set_keep_unknown_chunks` (`pngset.c:1748`) | `png_handle_as_unknown` (`png.c:936`), `png_set_keep_unknown_chunks` (`pngset.c:1673`) | no |
| `chunk_list` | `png_bytep` (`pngstruct.h:361`) | List of png_byte[5]; the textual chunk name | `png_read_destroy` (`pngread.c:814`), `png_set_keep_unknown_chunks` (`pngset.c:1755`) | `png_handle_as_unknown` (`png.c:939`), `png_read_destroy` (`pngread.c:813`), `png_set_keep_unknown_chunks` (`pngset.c:1674`) | yes |
| `rgb_to_gray_status` | `png_byte` (`pngstruct.h:367`) | - | `png_do_read_transformations` (`pngrtran.c:4962`) | `png_get_rgb_to_gray_status` (`pngget.c:1276`) | no |
| `rgb_to_gray_coefficients_set` | `png_byte` (`pngstruct.h:369`) | - | `png_set_rgb_to_gray_fixed` (`pngrtran.c:1104`) | `png_set_rgb_coefficients` (`png.c:1892`) | no |
| `rgb_to_gray_red_coeff` | `png_uint_16` (`pngstruct.h:371`) | - | `png_set_rgb_coefficients` (`png.c:1943`), `png_set_rgb_to_gray_fixed` (`pngrtran.c:1102`) | `png_do_rgb_to_gray` (`pngrtran.c:3149`) | no |
| `rgb_to_gray_green_coeff` | `png_uint_16` (`pngstruct.h:372`) | - | `png_set_rgb_coefficients` (`png.c:1944`), `png_set_rgb_to_gray_fixed` (`pngrtran.c:1103`) | `png_do_rgb_to_gray` (`pngrtran.c:3150`) | no |
| `riffled_palette` | `png_bytep` (`pngstruct.h:380`) | buffer for accelerated palette expansion | `png_read_destroy` (`pngread.c:821`), `png_do_read_transformations` (`pngrtran.c:4921`) | `png_read_destroy` (`pngread.c:820`), `png_do_expand_palette` (`pngrtran.c:4458`), `png_do_read_transformations` (`pngrtran.c:4918`) | no |
| `mng_features_permitted` | `png_uint_32` (`pngstruct.h:386`) | - | `png_permit_mng_features` (`pngset.c:1564`) | `png_check_IHDR` (`png.c:2090`), `png_read_row` (`pngread.c:467`), `png_set_PLTE` (`pngset.c:780`), `png_permit_mng_features` (`pngset.c:1566`) | yes |
| `filter_type` | `png_byte` (`pngstruct.h:391`) | - | `png_handle_IHDR` (`pngrutil.c:939`) | `png_read_row` (`pngread.c:468`) | yes |
| `mem_ptr` | `png_voidp` (`pngstruct.h:398`) | user supplied struct for mem functions | `png_set_mem_fn` (`pngmem.c:268`) | `png_get_mem_ptr` (`pngmem.c:284`) | no |
| `malloc_fn` | `png_malloc_ptr` (`pngstruct.h:399`) | function for allocating memory | `png_set_mem_fn` (`pngmem.c:269`) | `png_malloc_base` (`pngmem.c:91`) | no |
| `free_fn` | `png_free_ptr` (`pngstruct.h:400`) | function for freeing memory | `png_set_mem_fn` (`pngmem.c:270`) | `png_free` (`pngmem.c:240`) | no |
| `big_row_buf` | `png_bytep` (`pngstruct.h:404`) | buffer to save current (unfiltered) row | `png_read_destroy` (`pngread.c:771`), `png_read_start_row` (`pngrutil.c:4612`) | `png_read_destroy` (`pngread.c:770`), `png_read_start_row` (`pngrutil.c:4610`) | no |
| `index_to_palette` | `png_bytep` (`pngstruct.h:408`) | where the original index currently is | `png_set_quantize` (`pngrtran.c:666`) | `png_set_quantize` (`pngrtran.c:733`) | no |
| `palette_to_index` | `png_bytep` (`pngstruct.h:410`) | which original index points to this | `png_set_quantize` (`pngrtran.c:668`) | `png_set_quantize` (`pngrtran.c:715`) | no |
| `compression_type` | `png_byte` (`pngstruct.h:415`) | - | `png_handle_IHDR` (`pngrutil.c:941`) | - | yes |
| `user_width_max` | `png_uint_32` (`pngstruct.h:418`) | - | `png_set_user_limits` (`pngset.c:1881`) | `png_check_IHDR` (`png.c:2012`), `png_get_user_width_max` (`pngget.c:1317`) | no |
| `user_height_max` | `png_uint_32` (`pngstruct.h:419`) | - | `png_set_user_limits` (`pngset.c:1882`) | `png_check_IHDR` (`png.c:2034`), `png_get_user_height_max` (`pngget.c:1323`) | no |
| `user_chunk_cache_max` | `png_uint_32` (`pngstruct.h:424`) | - | `png_handle_sPLT` (`pngrutil.c:1584`), `png_handle_tEXt` (`pngrutil.c:2403`), `png_handle_zTXt` (`pngrutil.c:2473`), `png_handle_iTXt` (`pngrutil.c:2589`), `png_handle_unknown` (`pngrutil.c:2920`), `png_set_chunk_cache_max` (`pngset.c:1892`) | `png_get_chunk_cache_max` (`pngget.c:1330`), `png_handle_sPLT` (`pngrutil.c:1576`), `png_handle_tEXt` (`pngrutil.c:2395`), `png_handle_zTXt` (`pngrutil.c:2465`), `png_handle_iTXt` (`pngrutil.c:2581`), `png_handle_unknown` (`pngrutil.c:2917`) | no |
| `user_chunk_malloc_max` | `png_alloc_size_t` (`pngstruct.h:429`) | - | `png_set_chunk_malloc_max` (`pngset.c:1912`) | `png_icc_check_length` (`png.c:1606`), `png_get_chunk_malloc_max` (`pngget.c:1337`), `png_read_buffer` (`pngrutil.c:380`), `png_decompress_chunk` (`pngrutil.c:699`), `png_cache_unknown_chunk` (`pngrutil.c:2723`), `png_handle_chunk` (`pngrutil.c:3183`), `png_read_IDAT_data` (`pngrutil.c:4215`) | no |
| `unknown_chunk` | `png_unknown_chunk` (`pngstruct.h:437`) | - | `png_read_destroy` (`pngread.c:809`), `png_cache_unknown_chunk` (`pngrutil.c:2728`), `png_handle_unknown` (`pngrutil.c:2809`) | `png_read_destroy` (`pngread.c:808`), `png_cache_unknown_chunk` (`pngrutil.c:2725`), `png_handle_unknown` (`pngrutil.c:2953`) | no |
| `old_big_row_buf_size` | `size_t` (`pngstruct.h:441`) | - | `png_read_start_row` (`pngrutil.c:4645`) | `png_read_start_row` (`pngrutil.c:4608`) | no |
| `read_buffer` | `png_bytep` (`pngstruct.h:445`) | buffer for reading chunk data | `png_read_destroy` (`pngread.c:775`), `png_read_buffer` (`pngrutil.c:384`), `png_decompress_chunk` (`pngrutil.c:764`), `png_handle_iCCP` (`pngrutil.c:1485`), `png_read_start_row` (`pngrutil.c:4675`) | `png_read_destroy` (`pngread.c:774`), `png_read_buffer` (`pngrutil.c:378`), `png_decompress_chunk` (`pngrutil.c:718`), `png_handle_zTXt` (`pngrutil.c:2532`), `png_handle_iTXt` (`pngrutil.c:2672`), `png_read_start_row` (`pngrutil.c:4670`) | no |
| `read_buffer_size` | `png_alloc_size_t` (`pngstruct.h:446`) | current size of the buffer | `png_read_buffer` (`pngrutil.c:385`), `png_decompress_chunk` (`pngrutil.c:765`), `png_read_start_row` (`pngrutil.c:4674`) | `png_read_buffer` (`pngrutil.c:382`) | no |
| `IDAT_read_size` | `uInt` (`pngstruct.h:449`) | limit on read buffer size for IDAT | `png_create_read_struct_2` (`pngread.c:58`), `png_set_compression_buffer_size` (`pngset.c:1810`) | `png_get_compression_buffer_size` (`pngget.c:1299`), `png_read_IDAT_data` (`pngrutil.c:4213`) | no |
| `io_state` | `png_uint_32` (`pngstruct.h:454`) | - | `png_read_sig` (`pngrutil.c:128`), `png_read_chunk_header` (`pngrutil.c:189`), `png_crc_error` (`pngrutil.c:285`) | `png_get_io_state` (`pngget.c:1346`) | yes |
| `big_prev_row` | `png_bytep` (`pngstruct.h:458`) | - | `png_read_destroy` (`pngread.c:773`), `png_read_start_row` (`pngrutil.c:4612`) | `png_read_destroy` (`pngread.c:772`), `png_read_start_row` (`pngrutil.c:4611`) | no |

### 8.1.1 The zlib state: `zstream`, `zstream_start`, `zowner`, `PNG_FLAG_ZSTREAM_*`

All reader decompression (IDAT, `iCCP`, `zTXt`, `iTXt`) goes through the one `z_stream` that is embedded by value as the field at
`pngstruct.h:162` of the struct. Four fields keep it consistent; the "Set by"/"Read by" columns of 8.1 give every function,
this section says what the fields mean together.

| Field | Meaning | Set (value) | Read |
|---|---|---|---|
| `zstream` | the zlib inflate state; also the four buffer members `next_in`, `avail_in`, `next_out`, `avail_out`, and `msg` | see below | see below |
| `zowner` (`png_uint_32`, `pngstruct.h:161`) | chunk name (`png_IDAT`, `png_iCCP`, or the current `chunk_name`) of the function that has claimed the stream, 0 if none | `png_inflate_claim` sets it to `owner` only when zlib init/reset returned `Z_OK` (`pngrutil.c:509-510`); reset to 0 on release: `png_decompress_chunk` (`pngrutil.c:819`), `png_handle_iCCP` (`pngrutil.c:1502`, `pngrutil.c:1530`), `png_read_finish_IDAT` (`pngrutil.c:4350`), `png_process_IDAT_data` (`pngpread.c:548`, `pngpread.c:582`), `png_push_read_IDAT` (`pngpread.c:492`); also zeroed by `png_inflate_claim` itself after the warning described below (`pngrutil.c:440`) | `png_inflate_claim` (`pngrutil.c:428`), `png_inflate` (`pngrutil.c:566`) and `png_inflate_read` (`pngrutil.c:847`), which, unless it equals the caller's `owner`/`chunk_name`, do nothing but set `msg` to `"zstream unclaimed"` and return `Z_STREAM_ERROR` (`pngrutil.c:674-675`, `pngrutil.c:899-900`); `png_read_finish_IDAT` (`pngrutil.c:4347`) |
| `zstream_start` (`png_byte`, `pngstruct.h:251`) | the next `inflate` call is the first of a zlib stream, so the 2-byte zlib header's window-size nibble is to be validated by libpng | `png_inflate_claim`: 0 when `PNG_OPTION_ON` for `PNG_MAXIMUM_INFLATE_WINDOW` (window fixed at 15 bits), otherwise 1 (`pngrutil.c:464-476`; only compiled with `ZLIB_VERNUM >= 0x1240` and `PNG_SET_OPTION_SUPPORTED`, otherwise it stays 0); `png_zlib_inflate` clears it after the check (`pngrutil.c:541`) | `png_zlib_inflate` (`pngrutil.c:533`): if set and `avail_in > 0` and `*next_in >> 4 > 7`, it stores `"invalid window size (libpng)"` in `zstream.msg` and returns `Z_DATA_ERROR` without calling `inflate` (`pngrutil.c:535-538`) |
| `flags & PNG_FLAG_ZSTREAM_INITIALIZED` | `inflateInit`/`inflateInit2` has succeeded once, so later claims use `inflateReset`/`inflateReset2` | `png_inflate_claim`, only on `Z_OK` from the init call (`pngrutil.c:494-500`); never cleared | `png_inflate_claim` (`pngrutil.c:482`) |
| `flags & PNG_FLAG_ZSTREAM_ENDED` | the zlib stream of the IDAT data has reached `Z_STREAM_END` (or has been abandoned as an error) | `png_read_IDAT_data` (`pngrutil.c:4282`), `png_read_finish_IDAT` (`pngrutil.c:4340`), `png_process_IDAT_data` (`pngpread.c:547`, `pngpread.c:581`, `pngpread.c:597`); never cleared | `png_read_finish_IDAT` (`pngrutil.c:4325`, `pngrutil.c:4337`), `png_push_read_IDAT` (`pngpread.c:424`), `png_process_IDAT_data` (`pngpread.c:516`), `png_read_end` (`pngread.c:729`, `pngread.c:747`) |

How `zstream` itself is set (all in the reader; `png_struct` is zeroed first, so `zstream` starts all-zero except for the three
members below):

- `png_create_png_struct` sets `zalloc = png_zalloc`, `zfree = png_zfree`, `opaque = png_ptr` (`png.c:339-341`) before the
  whole-struct copy (`png.c:350`).
- `png_inflate_claim` (`pngrutil.c:426-515`): warns `"<chunk> using zstream"` and zeroes `zowner` in a release build
  (`PNG_RELEASE_BUILD`), or calls `png_chunk_error` otherwise, when `zowner != 0` (`pngrutil.c:428-441`); then
  detaches the buffers, and calls `inflateInit2` (first time) or `inflateReset2` (later), or the `inflateInit`/`inflateReset`
  pair when `ZLIB_VERNUM < 0x1240` (`pngrutil.c:482-497`); with `PNG_DISABLE_ADLER32_CHECK_SUPPORTED` (unset in the default
  build) it may then call `inflateValidate` (`pngrutil.c:503-507`). Callers: `png_decompress_chunk` (`pngrutil.c:711`),
  `png_handle_iCCP` (`pngrutil.c:1383`), and `png_read_start_row` for IDAT (`pngrutil.c:4684`; a failure there is
  `png_error(png_ptr, zstream.msg)`).
- `png_inflate_detach_buffers` zeroes `next_in`, `avail_in`, `next_out`, `avail_out` (`pngrutil.c:412-417`); it is called by the
  claim, and on release by `png_decompress_chunk` (`pngrutil.c:818`), `png_handle_iCCP` (`pngrutil.c:1501`, `pngrutil.c:1529`) and
  `png_read_finish_IDAT` (`pngrutil.c:4349`).
- Buffer members assigned directly: `png_inflate` (`pngrutil.c:581-648`), `png_inflate_read` (`pngrutil.c:852-890`),
  `png_handle_iCCP` (`pngrutil.c:1389-1390`), `png_read_IDAT_data` (`pngrutil.c:4185-4279`), `png_read_finish_IDAT`
  (`pngrutil.c:4332`), and in the progressive reader `png_push_read_chunk` at the start of IDAT (`pngpread.c:274-277`) and
  `png_process_IDAT_data` (`pngpread.c:508-531`).
- `inflate` runs through `png_zlib_inflate` (`pngrutil.c:544`) or the `PNG_INFLATE` macro (`pngpread.c:541`, `pngrutil.c:642`,
  `pngrutil.c:884`, `pngrutil.c:4265`) and updates all the members it is given. `png_zstream_error` stores a fixed
  message into `msg` for a zlib return code, only when `msg` is still NULL (`png.c:1009-1063`).
- Public `png_reset_zstream` calls `inflateReset` (`png.c:985`) and does not look at `zowner`.
- `png_read_destroy` ends the stream with `inflateEnd(&png_ptr->zstream)` unconditionally (`pngread.c:799`).

The lifecycle of an IDAT stream is: `png_read_start_row` claims it for `png_IDAT` (`pngrutil.c:4684`) at the first
`png_read_update_info` / `png_start_read_image` / `png_read_row`; `png_read_IDAT_data` feeds it IDAT bytes row by row and sets
`PNG_FLAG_ZSTREAM_ENDED` and `PNG_AFTER_IDAT` at `Z_STREAM_END` (`pngrutil.c:4276-4282`); `png_read_finish_IDAT` drains
what is left, and releases the stream if it is still owned (`pngrutil.c:4347-4350`). Ancillary text/profile chunks claim the
stream under their own chunk name for the duration of the chunk and release it afterwards (see the table); a claim
made while some other owner is recorded raises the warning or error described above.

### 8.2 `png_struct::mode`: where the reader is in the file

`mode` is a `png_uint_32` (`pngstruct.h:157`); a read struct starts with `mode = PNG_IS_READ_STRUCT`
(assignment, `pngread.c:52`). Bits `0x01`, `0x02`, `0x08` are defined in `png.h:642-644` because applications need them for the
`location` of unknown chunks (section 4.5); the rest in `pngpriv.h:640-655`. Values 0x20, 0x40, 0x80 are unused, as are
bits above 0x8000.

| Bit | Value | Set by (reader) | Tested by (reader) | Meaning |
|---|---|---|---|---|
| `PNG_HAVE_IHDR` | 0x01 | `png_handle_IHDR` (`pngrutil.c:919`) | `png_read_info` (`pngread.c:117`), `png_push_read_chunk` (`pngpread.c:212`), `png_handle_chunk` (`pngrutil.c:3143`), `png_rtran_ok` (`pngrtran.c:123`) | IHDR has been read and accepted |
| `PNG_HAVE_PLTE` | 0x02 | `png_handle_PLTE` (`pngrutil.c:1061`); also set after PLTE was passed to `png_handle_unknown` instead (`pngread.c:148`, `pngread.c:735`, `pngpread.c:265`) | `png_handle_PLTE` (`pngrutil.c:999`), `png_handle_tRNS` (`pngrutil.c:1738`), `png_handle_bKGD` (`pngrutil.c:1791`), `png_read_info` (`pngread.c:121`), `png_push_read_chunk` (`pngpread.c:216`) | a valid PLTE has been read (so a second PLTE is "duplicate", `pngrutil.c:999-1000`) |
| `PNG_HAVE_IDAT` | 0x04 | `png_read_info` (`pngread.c:127`), `png_push_read_chunk` (`pngpread.c:226`) | `png_handle_PLTE` (`pngrutil.c:1002`, "out of place"), `png_handle_tIME` (`pngrutil.c:2358`), `png_read_row` (`pngread.c:443`), `png_push_read_chunk` (`pngpread.c:221`) | the first IDAT chunk header has been seen (not that its data has been read) |
| `PNG_AFTER_IDAT` | 0x08 | in `png_read_info`, when a non-IDAT chunk follows IDAT (`pngread.c:133`) and in `png_push_read_chunk` (`pngpread.c:237`); `png_read_IDAT_data` and `png_read_finish_IDAT` when the zlib stream ends (`pngrutil.c:4281`, `pngrutil.c:4339`); `png_push_read_IDAT` (`pngpread.c:491`); `png_handle_IEND` (`pngrutil.c:1096`); `png_handle_tIME` (`pngrutil.c:2359`, only after IDAT); `png_read_end` (`pngread.c:712`) | `png_read_info` (`pngread.c:124`), `png_push_read_chunk` (`pngpread.c:205`), `png_set_unknown_chunk_location` (`pngset.c:1538`) | the image data is complete; used as the `pos_after` bit `aIDAT` in the chunk table |
| `PNG_HAVE_IEND` | 0x10 | `png_handle_IEND` (`pngrutil.c:1096`) | `png_read_end` loop condition (`pngread.c:756`) | IEND reached, so `png_read_end` stops |
| `PNG_HAVE_CHUNK_HEADER` | 0x100 | `png_push_read_chunk` (`pngpread.c:198`), `png_push_read_IDAT` (`pngpread.c:418`); cleared at `pngpread.c:287` and `pngpread.c:490` | `png_push_read_chunk` (`pngpread.c:194`), `png_push_read_IDAT` (`pngpread.c:406`) | progressive reader only: a chunk header has been consumed and its data is awaited |
| `PNG_WROTE_tIME` | 0x200 | writer (`pngwrite.c:313`) | writer and `png_set_tIME` (`pngset.c:1162`) | tIME has been written; a later `png_set_tIME` is ignored |
| `PNG_WROTE_INFO_BEFORE_PLTE` | 0x400 | writer (`pngwrite.c:218`) | writer (`pngwrite.c:90`, `pngwrite.c:761`) | write side only |
| `PNG_BACKGROUND_IS_GRAY` | 0x800 | `png_init_read_transformations` (`pngrtran.c:1556`, `pngrtran.c:1571`) | `png_do_read_transformations` (`pngrtran.c:5010`, `pngrtran.c:5090`) | the background colour has equal R, G, B so the cheaper gray compose paths can be taken |
| `PNG_HAVE_PNG_SIGNATURE` | 0x1000 | `png_read_sig` (`pngrutil.c:144`) | `png_check_IHDR` (`png.c:2089`, `png.c:2097`, `png.c:2105`) | the 8-byte signature was verified; gates the MNG filter-method check in `png_check_IHDR` (section 6.3) |
| `PNG_HAVE_CHUNK_AFTER_IDAT` | 0x2000 | `png_read_info` (`pngread.c:132`), `png_push_read_chunk` (`pngpread.c:206`, `pngpread.c:237`), `png_read_end` (`pngread.c:712`) | `png_read_end` (`pngread.c:730`, `pngread.c:748`), `png_push_read_chunk` (`pngpread.c:222`) | a non-IDAT chunk was seen after IDAT; another IDAT then is a "Too many IDATs" benign error |
| `PNG_WROTE_eXIf` | 0x4000 | writer (`pngwrite.c:275`) | writer and `png_set_eXIf_1` (`pngset.c:336`) | eXIf has been written |
| `PNG_IS_READ_STRUCT` | 0x8000 | `png_create_read_struct_2` (`pngread.c:52`) | `png_benign_error` (`pngerror.c:313`), `png_chunk_report` (`pngerror.c:487`), `png_get_compression_buffer_size` (`pngget.c:1295`), `png_set_unknown_chunks` (`pngset.c:1440`), `png_set_compression_buffer_size` (`pngset.c:1808`), `png_set_filler` (`pngtrans.c:158`), `check_location` (`pngset.c:1393`) | else it is a write struct |

Notes.
- On the write side `png_write_IHDR` *assigns* `mode = PNG_HAVE_IHDR` (`pngwutil.c:851`), discarding any earlier bits
  including `PNG_HAVE_PNG_SIGNATURE` (`pngwutil.c:82`) and `PNG_IS_READ_STRUCT` (which is clear on a write struct anyway).
- **The chunk table.** `read_chunks[]` (`pngrutil.c:3022`; declared as a struct at `pngrutil.c:2995`) gives every known chunk
  a `pos_before` and a `pos_after` mask of `mode` bits. `png_handle_chunk` (`pngrutil.c:3116`) treats a chunk as "out of place" if
  `(mode & pos_before) != 0` or `(mode & pos_after) != pos_after` (`pngrutil.c:3147-3151`). The values used are
  `hIHDR` = `PNG_HAVE_IHDR`, `hPLTE`, `hIDAT`, `hCOL` = `PNG_HAVE_PLTE|PNG_HAVE_IDAT` ("must precede" PLTE or IDAT), and `aIDAT` =
  `PNG_AFTER_IDAT` (`pngrutil.c:3035-3046`). Examples: `CDIHDR` is `before = hIHDR, after = 0` so a second IHDR is out of place;
  `CDIDAT` is `before = aIDAT, after = hIHDR` (`pngrutil.c:3050-3055`); gAMA, cHRM, sRGB and similar are `before = hCOL`, so they must come
  before both PLTE and IDAT (the comment at `pngrutil.c:3038-3043` says that `tRNS` and `bKGD`, which may occur without a PLTE but must follow it
  when there is one, are to use "this" with the check in their handlers; it sits above the `hCOL` define, but the table
  gives both `hIDAT` (`CDtRNS` `pngrutil.c:3058`, `CDbKGD` `pngrutil.c:3073`), i.e. only "before IDAT" is enforced by the
  table and the after-PLTE rule is in `png_handle_tRNS` and `png_handle_bKGD` (`pngrutil.c:1738`, `pngrutil.c:1791`)). A violated position is a *benign error* (a warning on read) for an ancillary
  chunk and a full `png_chunk_error` for a critical one (`pngrutil.c:3204-3216`).
- **Duplicates** use a different field: `png_struct::chunks` (one bit per known chunk, set after a chunk is handled,
  `pngrutil.c:3219-3222`; consulted at `pngrutil.c:3158`), not `mode`.
- **Unknown chunk `location`.** `png_handle_unknown`/`png_cache_unknown_chunk` store the low byte of `mode` as the location
  (`pngrutil.c:2737`); a value like `PNG_HAVE_IHDR|PNG_HAVE_PLTE` can therefore appear before `check_location` (`pngset.c:1385`)
  reduces it to the top-most of IHDR, PLTE, AFTER_IDAT (section 4.5).

### 8.3 `png_struct::flags` (`pngpriv.h:694-725`)

`flags` is a `png_uint_32` (`pngstruct.h:158`), zeroed at creation. Bits not listed are unused: 0x0004, 0x0010, 0x0020, 0x1000
(`PNG_FLAG_ASSUME_sRGB`, commented out), 0x8000 and 0x10000 (the commented-out `PNG_FLAG_KEEP_*_CHUNKS`), 0x40000, and everything from
0x800000 up. Masks: `PNG_FLAG_CRC_ANCILLARY_MASK` (0x0300), `PNG_FLAG_CRC_CRITICAL_MASK` (0x0c00), `PNG_FLAG_CRC_MASK` (0x0f00)
(`pngpriv.h:727-735`). "Set by" includes clears.

| Flag | Value | Set by (reader) | Read by (reader) |
|---|---|---|---|
| `PNG_FLAG_ZLIB_CUSTOM_STRATEGY` | 0x0001 | writer only: `png_set_compression_strategy` (`pngwrite.c:1247`) | writer only (`pngwutil.c:353`) |
| `PNG_FLAG_ZSTREAM_INITIALIZED` | 0x0002 | `png_inflate_claim` (`pngrutil.c:500`) | `png_inflate_claim` (`pngrutil.c:482`) |
| `PNG_FLAG_ZSTREAM_ENDED` | 0x0008 | `png_process_IDAT_data` (`pngpread.c:547`), `png_read_IDAT_data` (`pngrutil.c:4282`), `png_read_finish_IDAT` (`pngrutil.c:4340`) | `png_push_read_IDAT` (`pngpread.c:424`), `png_process_IDAT_data` (`pngpread.c:516`), `png_read_end` (`pngread.c:729`), `png_read_finish_IDAT` (`pngrutil.c:4325`) |
| `PNG_FLAG_ROW_INIT` | 0x0040 | `png_read_start_row` (`pngrutil.c:4687`) | `png_read_update_info` (`pngread.c:178`), `png_start_read_image` (`pngread.c:209`), `png_read_row` (`pngread.c:301`), `png_read_image` (`pngread.c:620`), `png_rtran_ok` (`pngrtran.c:119`), `png_do_read_transformations` (`pngrtran.c:4901`), `png_set_user_transform_info` (`pngtrans.c:843`) |
| `PNG_FLAG_FILLER_AFTER` | 0x0080 | `png_set_filler` (`pngtrans.c:225`) | `png_image_read_direct` (`pngread.c:3985`), `png_do_read_filler` (`pngrtran.c:2832`) |
| `PNG_FLAG_CRC_ANCILLARY_USE` | 0x0100 | `png_set_crc_action` (`pngrtran.c:85`, `pngrtran.c:90`; cleared with the mask at `pngrtran.c:84`, `pngrtran.c:89`, `pngrtran.c:95`, `pngrtran.c:103`) | `png_calculate_crc` (`png.c:159`), `png_crc_error` (`pngrutil.c:274`) |
| `PNG_FLAG_CRC_ANCILLARY_NOWARN` | 0x0200 | `png_set_crc_action` (`pngrtran.c:90-91`, `pngrtran.c:96`) | `png_calculate_crc` (`png.c:159`), `png_crc_error` (`pngrutil.c:274`), `png_crc_finish_critical` (`pngrutil.c:346`) |
| `PNG_FLAG_CRC_CRITICAL_USE` | 0x0400 | `png_set_crc_action` (`pngrtran.c:56`, `pngrtran.c:61`; cleared with the mask at `pngrtran.c:55`, `pngrtran.c:60`, `pngrtran.c:73`) | `png_crc_finish_critical` (`pngrutil.c:347`) |
| `PNG_FLAG_CRC_CRITICAL_IGNORE` | 0x0800 | `png_set_crc_action` (`pngrtran.c:61-62`) | `png_calculate_crc` (`png.c:165`), `png_crc_error` (`pngrutil.c:280`), `png_crc_finish_critical` (`pngrutil.c:337`) |
| `PNG_FLAG_OPTIMIZE_ALPHA` | 0x2000 | `png_set_background_fixed` (`pngrtran.c:159`), `png_set_alpha_mode_fixed` (`pngrtran.c:409`), `png_init_palette_transformations` (`pngrtran.c:1218`), `png_init_rgb_transformations` (`pngrtran.c:1284`), `png_init_read_transformations` (`pngrtran.c:1501`) | `png_image_read_composite` (`pngread.c:3219`), `png_init_read_transformations` (`pngrtran.c:1794`), `png_do_compose` (`pngrtran.c:3351`) |
| `PNG_FLAG_DETECT_UNINITIALIZED` | 0x4000 | `png_rtran_ok` (`pngrtran.c:129`) | `png_do_read_transformations` (`pngrtran.c:4900`) |
| `PNG_FLAG_LIBRARY_MISMATCH` | 0x20000 | `png_user_version_check` (`png.c:222`) | `png_user_version_check` (`png.c:232`) |
| `PNG_FLAG_STRIP_ERROR_TEXT` | 0x80000 | nothing in the C sources | nothing in the C sources (`png_set_strip_error_numbers` is a no-op, `pngerror.c:748-753`, and compiled only with `PNG_ERROR_NUMBERS_SUPPORTED`, unset) |
| `PNG_FLAG_BENIGN_ERRORS_WARN` | 0x100000 | `png_create_read_struct_2` (`pngread.c:62`), `png_set_benign_errors` (`pngset.c:1937`) | `png_benign_error` (`pngerror.c:310`), `png_chunk_benign_error` (`pngerror.c:463`), `png_handle_iCCP` (`pngrutil.c:1451`) |
| `PNG_FLAG_APP_WARNINGS_WARN` | 0x200000 | `png_create_read_struct_2` (`pngread.c:68`, only when `PNG_RELEASE_BUILD`), `png_set_benign_errors` (`pngset.c:1937-1938`) | `png_app_warning` (`pngerror.c:340`) |
| `PNG_FLAG_APP_ERRORS_WARN` | 0x400000 | `png_set_benign_errors` (`pngset.c:1937-1938`) | `png_app_error` (`pngerror.c:353`) |

### 8.4 `png_struct::transformations` (`pngpriv.h:657-685`)

`transformations` is a `png_uint_32` (`pngstruct.h:159`), zero at creation. Each bit is a pending read transformation
requested by a `png_set_*` call (the "Set by" column shows which) and consumed by `png_init_read_transformations`,
`png_read_transform_info` and `png_do_read_transformations`. "Set by" includes clears (`&= ~`); for example
`png_set_background_fixed` clears `PNG_ENCODE_ALPHA` and the init code clears `PNG_SHIFT` (`pngrtran.c:158`, `pngrtran.c:2027`) and
`png_read_start_row` clears `PNG_EXPAND_16` (`pngrutil.c:4507`), and `png_init_read_transformations` clears
`PNG_BACKGROUND_EXPAND`, `PNG_ENCODE_ALPHA` and `PNG_EXPAND_tRNS` (`pngrtran.c:1499`). Bits 0x8000000 to 0x40000000
are unused. `PNG_RGB_TO_GRAY` (0x600000) is the two bits `PNG_RGB_TO_GRAY_ERR | PNG_RGB_TO_GRAY_WARN` together. The
bits are only meaningful with `PNG_READ_TRANSFORMS_SUPPORTED` (default: set), and each is further tied to the option of the same
name (section 7).

| Bit | Value | Set by | Read by |
|---|---|---|---|
| `PNG_BGR` | 0x0001 | `png_set_bgr` (`pngtrans.c:27`) | `png_read_row` (`pngread.c:343`), `png_image_read_direct` (`pngread.c:3972`), `png_do_read_transformations` (`pngrtran.c:5123`) |
| `PNG_INTERLACE` | 0x0002 | `png_set_interlace_handling` (`pngtrans.c:133`) | `png_push_process_row` (`pngpread.c:657`), `png_read_push_finish_row` (`pngpread.c:870`), `png_read_row` (`pngread.c:362`), `png_read_image` (`pngread.c:629`), `png_combine_row` (`pngrutil.c:3295`), `png_read_finish_row` (`pngrutil.c:4390`), `png_read_start_row` (`pngrutil.c:4425`) |
| `PNG_PACK` | 0x0004 | `png_set_packing` (`pngtrans.c:58`) | `png_read_row` (`pngread.c:333`), `png_read_transform_info` (`pngrtran.c:2215`), `png_do_read_transformations` (`pngrtran.c:5111`), `png_read_start_row` (`pngrutil.c:4457`) |
| `PNG_SHIFT` | 0x0008 | `png_init_read_transformations` (`pngrtran.c:2027`), `png_set_shift` (`pngtrans.c:119`) | `png_read_row` (`pngread.c:338`), `png_init_read_transformations` (`pngrtran.c:2019`), `png_do_read_transformations` (`pngrtran.c:5105`) |
| `PNG_SWAP_BYTES` | 0x0010 | `png_set_swap` (`pngtrans.c:42`) | `png_read_row` (`pngread.c:348`), `png_do_read_transformations` (`pngrtran.c:5145`) |
| `PNG_INVERT_MONO` | 0x0020 | `png_set_invert_mono` (`pngtrans.c:285`) | `png_read_row` (`pngread.c:317`), `png_do_read_transformations` (`pngrtran.c:5095`) |
| `PNG_QUANTIZE` | 0x0040 | `png_set_quantize` (`pngrtran.c:501`) | `png_read_transform_info` (`pngrtran.c:2194`), `png_do_read_transformations` (`pngrtran.c:5072`) |
| `PNG_COMPOSE` | 0x0080 | `png_set_background_fixed` (`pngrtran.c:157`), `png_set_alpha_mode_fixed` (`pngrtran.c:455`), `png_init_palette_transformations` (`pngrtran.c:1221`), `png_init_rgb_transformations` (`pngrtran.c:1288`), `png_init_read_transformations` (`pngrtran.c:1855`) | `png_build_gamma_table` (`png.c:3668`), `png_image_read_background` (`pngread.c:3362`), `png_set_alpha_mode_fixed` (`pngrtran.c:451`), `png_init_read_transformations` (`pngrtran.c:1492`), `png_read_transform_info` (`pngrtran.c:2126`), `png_do_read_transformations` (`pngrtran.c:4946`) |
| `PNG_BACKGROUND_EXPAND` | 0x0100 | `png_set_background_fixed` (`pngrtran.c:165`), `png_set_alpha_mode_fixed` (`pngrtran.c:449`), `png_init_palette_transformations` (`pngrtran.c:1221`), `png_init_rgb_transformations` (`pngrtran.c:1288`), `png_init_read_transformations` (`pngrtran.c:1499`) | `png_init_palette_transformations` (`pngrtran.c:1233`), `png_init_rgb_transformations` (`pngrtran.c:1300`), `png_init_read_transformations` (`pngrtran.c:1550`) |
| `PNG_EXPAND_16` | 0x0200 | `png_set_expand_16` (`pngrtran.c:1026`), `png_read_start_row` (`pngrutil.c:4507`) | `png_init_read_transformations` (`pngrtran.c:1598`), `png_read_transform_info` (`pngrtran.c:2206`), `png_do_read_transformations` (`pngrtran.c:5083`), `png_read_start_row` (`pngrutil.c:4494`) |
| `PNG_16_TO_8` | 0x0400 | `png_set_strip_16` (`pngrtran.c:209`), `png_read_transform_info` (`pngrtran.c:2166`) | `png_build_gamma_table` (`png.c:3720`), `png_init_read_transformations` (`pngrtran.c:1625`), `png_read_transform_info` (`pngrtran.c:2152`), `png_do_read_transformations` (`pngrtran.c:5067`) |
| `PNG_RGBA` | 0x0800 | - | - |
| `PNG_EXPAND` | 0x1000 | `png_set_expand` (`pngrtran.c:956`), `png_set_palette_to_rgb` (`pngrtran.c:986`), `png_set_expand_gray_1_2_4_to_8` (`pngrtran.c:998`), `png_set_tRNS_to_alpha` (`pngrtran.c:1010`), `png_set_expand_16` (`pngrtran.c:1026`), `png_set_rgb_to_gray_fixed` (`pngrtran.c:1077`) | `png_init_palette_transformations` (`pngrtran.c:1234`), `png_init_rgb_transformations` (`pngrtran.c:1301`), `png_init_read_transformations` (`pngrtran.c:1951`), `png_read_transform_info` (`pngrtran.c:2086`), `png_do_read_transformations` (`pngrtran.c:4911`), `png_read_start_row` (`pngrutil.c:4462`) |
| `PNG_GAMMA` | 0x2000 | `png_init_read_transformations` (`pngrtran.c:1455`) | `png_init_read_transformations` (`pngrtran.c:1671`), `png_do_read_transformations` (`pngrtran.c:5021`) |
| `PNG_GRAY_TO_RGB` | 0x4000 | `png_set_gray_to_rgb` (`pngrtran.c:1041`) | `png_init_read_transformations` (`pngrtran.c:1566`), `png_read_transform_info` (`pngrtran.c:2182`), `png_do_read_transformations` (`pngrtran.c:5009`), `png_read_start_row` (`pngrutil.c:4536`) |
| `PNG_FILLER` | 0x8000 | `png_set_filler` (`pngtrans.c:222`) | `png_read_row` (`pngread.c:322`), `png_read_transform_info` (`pngrtran.c:2243`), `png_do_read_transformations` (`pngrtran.c:5133`), `png_read_start_row` (`pngrutil.c:4512`), `png_set_add_alpha` (`pngtrans.c:242`) |
| `PNG_PACKSWAP` | 0x10000 | `png_set_packswap` (`pngtrans.c:77`) | `png_read_row` (`pngread.c:328`), `png_do_read_transformations` (`pngrtran.c:5128`), `png_combine_row` (`pngrutil.c:3277`), `png_do_read_interlace` (`pngrutil.c:3745`) |
| `PNG_SWAP_ALPHA` | 0x20000 | `png_set_swap_alpha` (`pngtrans.c:258`) | `png_image_read_direct` (`pngread.c:3983`), `png_do_read_transformations` (`pngrtran.c:5139`) |
| `PNG_STRIP_ALPHA` | 0x40000 | `png_set_background_fixed` (`pngrtran.c:157`), `png_set_strip_alpha` (`pngrtran.c:222`) | `png_init_read_transformations` (`pngrtran.c:1491`), `png_read_transform_info` (`pngrtran.c:2230`), `png_do_read_transformations` (`pngrtran.c:4945`) |
| `PNG_INVERT_ALPHA` | 0x80000 | `png_set_invert_alpha` (`pngtrans.c:272`) | `png_init_palette_transformations` (`pngrtran.c:1245`), `png_do_read_transformations` (`pngrtran.c:5100`) |
| `PNG_USER_TRANSFORM` | 0x100000 | `png_set_read_user_transform_fn` (`pngrtran.c:1139`) | `png_read_transform_info` (`pngrtran.c:2256`), `png_do_read_transformations` (`pngrtran.c:5151`), `png_read_start_row` (`pngrutil.c:4577`) |
| `PNG_RGB_TO_GRAY_ERR` | 0x200000 | `png_set_rgb_to_gray_fixed` (`pngrtran.c:1068`) | `png_do_read_transformations` (`pngrtran.c:4968`) |
| `PNG_RGB_TO_GRAY_WARN` | 0x400000 | `png_set_rgb_to_gray_fixed` (`pngrtran.c:1064`) | `png_do_read_transformations` (`pngrtran.c:4964`) |
| `PNG_RGB_TO_GRAY` | 0x600000 | `png_set_rgb_to_gray_fixed` (`pngrtran.c:1060`) | `png_build_gamma_table` (`png.c:3668`), `png_image_read_background` (`pngread.c:3359`), `png_init_read_transformations` (`pngrtran.c:1529`), `png_read_transform_info` (`pngrtran.c:2188`), `png_do_read_transformations` (`pngrtran.c:4954`) |
| `PNG_ENCODE_ALPHA` | 0x800000 | `png_set_background_fixed` (`pngrtran.c:158`), `png_set_alpha_mode_fixed` (`pngrtran.c:408`), `png_init_palette_transformations` (`pngrtran.c:1217`), `png_init_rgb_transformations` (`pngrtran.c:1283`), `png_init_read_transformations` (`pngrtran.c:1499`) | `png_init_read_transformations` (`pngrtran.c:1682`), `png_do_read_transformations` (`pngrtran.c:5052`) |
| `PNG_ADD_ALPHA` | 0x1000000 | `png_set_add_alpha` (`pngtrans.c:243`) | `png_image_read_direct` (`pngread.c:3984`), `png_read_transform_info` (`pngrtran.c:2249`) |
| `PNG_EXPAND_tRNS` | 0x2000000 | `png_set_expand` (`pngrtran.c:956`), `png_set_palette_to_rgb` (`pngrtran.c:986`), `png_set_tRNS_to_alpha` (`pngrtran.c:1010`), `png_set_expand_16` (`pngrtran.c:1026`), `png_init_read_transformations` (clear, `pngrtran.c:1499`) | `png_init_palette_transformations` (`pngrtran.c:1247`), `png_init_rgb_transformations` (`pngrtran.c:1340`), `png_read_transform_info` (`pngrtran.c:2110`), `png_do_read_transformations` (`pngrtran.c:4934`) |
| `PNG_SCALE_16_TO_8` | 0x4000000 | `png_set_scale_16` (`pngrtran.c:195`), `png_read_transform_info` (`pngrtran.c:2171`) | `png_build_gamma_table` (`png.c:3720`), `png_init_read_transformations` (`pngrtran.c:1625`), `png_read_transform_info` (`pngrtran.c:2147`), `png_do_read_transformations` (`pngrtran.c:5058`) |

`PNG_RGBA` (0x0800) is defined but no C source references it. `png_read_transform_info` sets `PNG_16_TO_8` or `PNG_SCALE_16_TO_8` itself
(`pngrtran.c:2166`, `pngrtran.c:2171`) only in a build **without** `PNG_READ_16BIT_SUPPORTED` (not the default build), forcing 16-bit
input down to 8 bits (strip by default). The `PNG_TRANSFORM_*` macros of
section 6.6 are *not* these bits: `png_read_png` translates them into `png_set_*` calls.

### 8.5 `png_info` fields (`pnginfo.h:31-247`)

`png_info` holds the decoded ancillary data. The same scan as 8.1 was used, over `info_ptr->field`; "Set by" for most
chunk fields is `png_set_<chunk>` (`pngset.c`), called both by the reader's chunk handlers and by applications, and "Read by"
is `png_get_<chunk>` (`pngget.c`). "Guard" is the build option under which the field exists (section 7). The "Writer" column says whether
the write side mentions the field. The `valid` bits are section 6.4; the allocation bits of `free_me` are section 6.10.

| Field | Type | Comment in `pnginfo.h` | Guard | Set by | Read by | Writer |
|---|---|---|---|---|---|---|
| `width` | `png_uint_32` (`pnginfo.h:34`) | width of image in pixels (from IHDR) | - | `png_set_IHDR` (`pngset.c:445`) | `png_get_image_width` (`pngget.c:65`), `png_get_IHDR` (`pngget.c:949`), `png_read_transform_info` (`pngrtran.c:2269`), `png_set_IHDR` (`pngset.c:453`) | yes |
| `height` | `png_uint_32` (`pnginfo.h:35`) | height of image in pixels (from IHDR) | - | `png_set_IHDR` (`pngset.c:446`) | `png_free_data` (`png.c:669`), `png_get_image_height` (`pngget.c:74`), `png_get_IHDR` (`pngget.c:952`), `png_read_png` (`pngread.c:882`), `png_set_IHDR` (`pngset.c:453`) | yes |
| `valid` | `png_uint_32` (`pnginfo.h:36`) | valid chunk data (see PNG_INFO_ below) | - | `png_free_data` (`png.c:521`), `png_read_png` (`pngread.c:1065`), `png_handle_iCCP` (`pngrutil.c:1487`), `png_set_bKGD` (`pngset.c:33`), `png_set_cHRM_fixed` (`pngset.c:58`), `png_set_cHRM_XYZ_fixed` (`pngset.c:90`), `png_set_cICP` (`pngset.c:156`), `png_set_cLLI_fixed` (`pngset.c:189`), `png_set_mDCV_fixed` (`pngset.c:292`), `png_set_eXIf_1` (`pngset.c:355`), `png_set_gAMA_fixed` (`pngset.c:370`), `png_set_hIST` (`pngset.c:430`), `png_set_oFFs` (`pngset.c:487`), `png_set_pCAL` (`pngset.c:603`), `png_set_sCAL_s` (`pngset.c:670`), `png_set_pHYs` (`pngset.c:745`), `png_set_PLTE` (`pngset.c:830`), `png_set_sBIT` (`pngset.c:844`), `png_set_sRGB` (`pngset.c:858`), `png_set_iCCP` (`pngset.c:937`), `png_set_tIME` (`pngset.c:1176`), `png_set_tRNS` (`pngset.c:1216`), `png_set_sPLT` (`pngset.c:1369`), `png_set_rows` (`pngset.c:1792`), `png_set_invalid` (`pngset.c:1862`) | `png_get_valid` (`pngget.c:33`), `png_get_x_pixels_per_meter` (`pngget.c:132`), `png_get_y_pixels_per_meter` (`pngget.c:153`), `png_get_pixels_per_meter` (`pngget.c:173`), `png_get_pixel_aspect_ratio` (`pngget.c:196`), `png_get_pixel_aspect_ratio_fixed` (`pngget.c:220`), `png_get_x_offset_microns` (`pngget.c:250`), `png_get_y_offset_microns` (`pngget.c:270`), `png_get_x_offset_pixels` (`pngget.c:290`), `png_get_y_offset_pixels` (`pngget.c:310`), `png_get_pHYs_dpi` (`pngget.c:443`), `png_get_bKGD` (`pngget.c:508`), `png_get_cHRM` (`pngget.c:534`), `png_get_cHRM_XYZ` (`pngget.c:568`), `png_get_cHRM_XYZ_fixed` (`pngget.c:609`), `png_get_cHRM_fixed` (`pngget.c:637`), `png_get_gAMA_fixed` (`pngget.c:665`), `png_get_gAMA` (`pngget.c:684`), `png_get_sRGB` (`pngget.c:705`), `png_get_iCCP` (`pngget.c:725`), `png_get_cICP` (`pngget.c:770`), `png_get_cLLI_fixed` (`pngget.c:795`), `png_get_cLLI` (`pngget.c:814`), `png_get_mDCV_fixed` (`pngget.c:839`), `png_get_mDCV` (`pngget.c:868`), `png_get_eXIf_1` (`pngget.c:908`), `png_get_hIST` (`pngget.c:927`), `png_get_oFFs` (`pngget.c:989`), `png_get_pCAL` (`pngget.c:1011`), `png_get_sCAL_fixed` (`pngget.c:1040`), `png_get_sCAL` (`pngget.c:1065`), `png_get_sCAL_s` (`pngget.c:1083`), `png_get_pHYs` (`pngget.c:1105`), `png_get_PLTE` (`pngget.c:1137`), `png_get_sBIT` (`pngget.c:1156`), `png_get_tIME` (`pngget.c:1200`), `png_get_tRNS` (`pngget.c:1220`), `png_read_png` (`pngread.c:975`) | yes |
| `rowbytes` | `size_t` (`pnginfo.h:37`) | bytes needed to hold an untransformed row | - | `png_read_transform_info` (`pngrtran.c:2269`), `png_set_IHDR` (`pngset.c:471`) | `png_get_rowbytes` (`pngget.c:43`), `png_read_png` (`pngread.c:1061`), `png_read_transform_info` (`pngrtran.c:2277`) | no |
| `palette` | `png_colorp` (`pnginfo.h:38`) | array of color values (valid & PNG_INFO_PLTE) | - | `png_free_data` (`png.c:657`), `png_read_transform_info` (`pngrtran.c:2081`), `png_set_PLTE` (`pngset.c:817`) | `png_free_data` (`png.c:656`), `png_get_PLTE` (`pngget.c:1139`), `png_read_transform_info` (`pngrtran.c:2075`) | yes |
| `num_palette` | `png_uint_16` (`pnginfo.h:39`) | number of color entries in "palette" (PLTE) | - | `png_free_data` (`png.c:659`), `png_set_PLTE` (`pngset.c:819`) | `png_get_PLTE` (`pngget.c:1140`), `png_handle_bKGD` (`pngrutil.c:1828`), `png_set_hIST` (`pngset.c:396`) | yes |
| `num_trans` | `png_uint_16` (`pnginfo.h:40`) | number of transparent palette color (tRNS) | - | `png_free_data` (`png.c:524`), `png_read_transform_info` (`pngrtran.c:2101`), `png_set_tRNS` (`pngset.c:1264`) | `png_get_tRNS` (`pngget.c:1248`) | yes |
| `bit_depth` | `png_byte` (`pnginfo.h:41`) | 1, 2, 4, 8, or 16 bits/channel (from IHDR) | - | `png_read_transform_info` (`pngrtran.c:2100`), `png_set_IHDR` (`pngset.c:447`) | `png_get_bit_depth` (`pngget.c:83`), `png_get_IHDR` (`pngget.c:955`), `png_image_read_colormapped` (`pngread.c:3035`), `png_image_read_background` (`pngread.c:3392`), `png_image_read_direct` (`pngread.c:3968`), `png_read_transform_info` (`pngrtran.c:2113`), `png_set_IHDR` (`pngset.c:454`), `png_set_PLTE` (`pngset.c:762`), `png_set_tRNS` (`pngset.c:1243`) | yes |
| `color_type` | `png_byte` (`pnginfo.h:42`) | see PNG_COLOR_TYPE_ below (from IHDR) | - | `png_read_transform_info` (`pngrtran.c:2095`), `png_set_IHDR` (`pngset.c:448`) | `png_get_color_type` (`pngget.c:92`), `png_get_IHDR` (`pngget.c:958`), `png_get_tRNS` (`pngget.c:1222`), `png_image_read_colormapped` (`pngread.c:3033`), `png_image_read_direct` (`pngread.c:3946`), `png_read_transform_info` (`pngrtran.c:2074`), `png_set_IHDR` (`pngset.c:454`), `png_set_PLTE` (`pngset.c:761`), `png_set_tRNS` (`pngset.c:1247`) | yes |
| `compression_type` | `png_byte` (`pnginfo.h:44`) | must be PNG_COMPRESSION_TYPE_BASE (IHDR) | - | `png_set_IHDR` (`pngset.c:449`) | `png_get_compression_type` (`pngget.c:119`), `png_get_IHDR` (`pngget.c:961`), `png_set_IHDR` (`pngset.c:455`) | yes |
| `filter_type` | `png_byte` (`pnginfo.h:45`) | must be PNG_FILTER_TYPE_BASE (from IHDR) | - | `png_set_IHDR` (`pngset.c:450`) | `png_get_filter_type` (`pngget.c:101`), `png_get_IHDR` (`pngget.c:964`), `png_set_IHDR` (`pngset.c:455`) | yes |
| `interlace_type` | `png_byte` (`pnginfo.h:46`) | One of PNG_INTERLACE_NONE, PNG_INTERLACE_ADAM7 | - | `png_set_IHDR` (`pngset.c:451`) | `png_get_interlace_type` (`pngget.c:110`), `png_get_IHDR` (`pngget.c:967`), `png_set_IHDR` (`pngset.c:454`) | yes |
| `channels` | `png_byte` (`pnginfo.h:51`) | number of data channels per pixel (1, 2, 3, 4) | - | `png_read_transform_info` (`pngrtran.c:2221`), `png_set_IHDR` (`pngset.c:458`) | `png_get_channels` (`pngget.c:484`), `png_read_transform_info` (`pngrtran.c:2266`), `png_set_IHDR` (`pngset.c:469`) | no |
| `pixel_depth` | `png_byte` (`pnginfo.h:52`) | number of bits per pixel | - | `png_read_transform_info` (`pngrtran.c:2266`), `png_set_IHDR` (`pngset.c:469`) | `png_read_transform_info` (`pngrtran.c:2269`), `png_set_IHDR` (`pngset.c:471`) | no |
| `spare_byte` | `png_byte` (`pnginfo.h:53`) | to align the data, and for future use | - | - | - | no |
| `signature` | `png_byte[8]` (`pnginfo.h:57`) | magic bytes read by libpng from start of file | PNG_READ_SUPPORTED | `png_push_read_sig` (`pngpread.c:158`), `png_read_sig` (`pngrutil.c:132`) | `png_get_signature` (`pngget.c:494`), `png_push_read_sig` (`pngpread.c:162`), `png_read_sig` (`pngrutil.c:135`) | no |
| `cicp_colour_primaries` | `png_byte` (`pnginfo.h:68`) | - | PNG_cICP_SUPPORTED | `png_set_cICP` (`pngset.c:145`) | `png_get_cICP` (`pngget.c:774`) | yes |
| `cicp_transfer_function` | `png_byte` (`pnginfo.h:69`) | - | PNG_cICP_SUPPORTED | `png_set_cICP` (`pngset.c:146`) | `png_get_cICP` (`pngget.c:775`) | yes |
| `cicp_matrix_coefficients` | `png_byte` (`pnginfo.h:70`) | - | PNG_cICP_SUPPORTED | `png_set_cICP` (`pngset.c:147`) | `png_get_cICP` (`pngget.c:776`), `png_set_cICP` (`pngset.c:150`) | yes |
| `cicp_video_full_range_flag` | `png_byte` (`pnginfo.h:71`) | - | PNG_cICP_SUPPORTED | `png_set_cICP` (`pngset.c:148`) | `png_get_cICP` (`pngget.c:777`) | yes |
| `iccp_name` | `png_charp` (`pnginfo.h:76`) | profile name | PNG_iCCP_SUPPORTED | `png_free_data` (`png.c:569`), `png_handle_iCCP` (`pngrutil.c:1475`), `png_set_iCCP` (`pngset.c:934`) | `png_free_data` (`png.c:567`), `png_get_iCCP` (`pngget.c:728`), `png_handle_iCCP` (`pngrutil.c:1478`) | yes |
| `iccp_profile` | `png_bytep` (`pnginfo.h:77`) | International Color Consortium profile data | PNG_iCCP_SUPPORTED | `png_free_data` (`png.c:570`), `png_handle_iCCP` (`pngrutil.c:1484`), `png_set_iCCP` (`pngset.c:935`) | `png_free_data` (`png.c:568`), `png_get_iCCP` (`pngget.c:729`) | yes |
| `iccp_proflen` | `png_uint_32` (`pnginfo.h:78`) | ICC profile data length | PNG_iCCP_SUPPORTED | `png_handle_iCCP` (`pngrutil.c:1482`), `png_set_iCCP` (`pngset.c:933`) | - | yes |
| `maxCLL` | `png_uint_32` (`pnginfo.h:82`) | cd/m2 (nits) * 10,000 | PNG_cLLI_SUPPORTED | `png_set_cLLI_fixed` (`pngset.c:187`) | `png_get_cLLI_fixed` (`pngget.c:797`), `png_get_cLLI` (`pngget.c:816`) | yes |
| `maxFALL` | `png_uint_32` (`pnginfo.h:83`) | - | PNG_cLLI_SUPPORTED | `png_set_cLLI_fixed` (`pngset.c:188`) | `png_get_cLLI_fixed` (`pngget.c:798`), `png_get_cLLI` (`pngget.c:817`) | yes |
| `mastering_red_x` | `png_uint_16` (`pnginfo.h:87`) | CIE (xy) x * 50,000 | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:282`) | `png_get_mDCV_fixed` (`pngget.c:843`), `png_get_mDCV` (`pngget.c:872`) | yes |
| `mastering_red_y` | `png_uint_16` (`pnginfo.h:88`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:283`) | `png_get_mDCV_fixed` (`pngget.c:844`), `png_get_mDCV` (`pngget.c:873`) | yes |
| `mastering_green_x` | `png_uint_16` (`pnginfo.h:89`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:284`) | `png_get_mDCV_fixed` (`pngget.c:845`), `png_get_mDCV` (`pngget.c:874`) | yes |
| `mastering_green_y` | `png_uint_16` (`pnginfo.h:90`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:285`) | `png_get_mDCV_fixed` (`pngget.c:846`), `png_get_mDCV` (`pngget.c:875`) | yes |
| `mastering_blue_x` | `png_uint_16` (`pnginfo.h:91`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:286`) | `png_get_mDCV_fixed` (`pngget.c:847`), `png_get_mDCV` (`pngget.c:876`) | yes |
| `mastering_blue_y` | `png_uint_16` (`pnginfo.h:92`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:287`) | `png_get_mDCV_fixed` (`pngget.c:848`), `png_get_mDCV` (`pngget.c:877`) | yes |
| `mastering_white_x` | `png_uint_16` (`pnginfo.h:93`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:288`) | `png_get_mDCV_fixed` (`pngget.c:841`), `png_get_mDCV` (`pngget.c:870`) | yes |
| `mastering_white_y` | `png_uint_16` (`pnginfo.h:94`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:289`) | `png_get_mDCV_fixed` (`pngget.c:842`), `png_get_mDCV` (`pngget.c:871`) | yes |
| `mastering_maxDL` | `png_uint_32` (`pnginfo.h:95`) | cd/m2 (nits) * 10,000 | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:290`) | `png_get_mDCV_fixed` (`pngget.c:849`), `png_get_mDCV` (`pngget.c:879`) | yes |
| `mastering_minDL` | `png_uint_32` (`pnginfo.h:96`) | - | PNG_mDCV_SUPPORTED | `png_set_mDCV_fixed` (`pngset.c:291`) | `png_get_mDCV_fixed` (`pngget.c:850`), `png_get_mDCV` (`pngget.c:881`) | yes |
| `num_text` | `int` (`pnginfo.h:108`) | number of comments read or comments to write | PNG_TEXT_SUPPORTED | `png_free_data` (`png.c:511`), `png_set_text_2` (`pngset.c:1144`) | `png_free_data` (`png.c:506`), `png_get_text` (`pngget.c:1171`), `png_set_text_2` (`pngset.c:971`) | yes |
| `max_text` | `int` (`pnginfo.h:109`) | current size of text array | PNG_TEXT_SUPPORTED | `png_free_data` (`png.c:512`), `png_set_text_2` (`pngset.c:1013`) | `png_set_text_2` (`pngset.c:971`) | no |
| `text` | `png_textp` (`pnginfo.h:110`) | array of comments read or comments to write | PNG_TEXT_SUPPORTED | `png_free_data` (`png.c:499`), `png_set_text_2` (`pngset.c:1011`) | `png_free_data` (`png.c:493`), `png_get_text` (`pngget.c:1177`), `png_set_text_2` (`pngset.c:994`) | yes |
| `mod_time` | `png_time` (`pnginfo.h:117`) | - | PNG_tIME_SUPPORTED | `png_get_tIME` (`pngget.c:1202`), `png_set_tIME` (`pngset.c:1175`) | - | yes |
| `sig_bit` | `png_color_8` (`pnginfo.h:127`) | significant bits in color channels | PNG_sBIT_SUPPORTED | `png_get_sBIT` (`pngget.c:1158`), `png_read_png` (`pngread.c:976`), `png_set_sBIT` (`pngset.c:843`) | - | yes |
| `trans_alpha` | `png_bytep` (`pnginfo.h:141`) | alpha values for paletted image | defined(PNG_tRNS_SUPPORTED) // defined(PNG_READ_EXPAND_SUPPORTED) // \ | `png_free_data` (`png.c:523`), `png_set_tRNS` (`pngset.c:1211`) | `png_free_data` (`png.c:522`), `png_get_tRNS` (`pngget.c:1226`) | yes |
| `trans_color` | `png_color_16` (`pnginfo.h:142`) | transparent color for non-palette image | defined(PNG_tRNS_SUPPORTED) // defined(PNG_READ_EXPAND_SUPPORTED) // \ | `png_get_tRNS` (`pngget.c:1231`), `png_set_tRNS` (`pngset.c:1258`) | - | yes |
| `background` | `png_color_16` (`pnginfo.h:152`) | - | defined(PNG_bKGD_SUPPORTED) // defined(PNG_READ_BACKGROUND_SUPPORTED) | `png_get_bKGD` (`pngget.c:511`), `png_read_transform_info` (`pngrtran.c:2127`), `png_set_bKGD` (`pngset.c:32`) | - | yes |
| `x_offset` | `png_int_32` (`pnginfo.h:161`) | x offset on page | PNG_oFFs_SUPPORTED | `png_set_oFFs` (`pngset.c:484`) | `png_get_x_offset_microns` (`pngget.c:253`), `png_get_x_offset_pixels` (`pngget.c:293`), `png_get_oFFs` (`pngget.c:992`) | yes |
| `y_offset` | `png_int_32` (`pnginfo.h:162`) | y offset on page | PNG_oFFs_SUPPORTED | `png_set_oFFs` (`pngset.c:485`) | `png_get_y_offset_microns` (`pngget.c:273`), `png_get_y_offset_pixels` (`pngget.c:313`), `png_get_oFFs` (`pngget.c:993`) | yes |
| `offset_unit_type` | `png_byte` (`pnginfo.h:163`) | offset units type | PNG_oFFs_SUPPORTED | `png_set_oFFs` (`pngset.c:486`) | `png_get_x_offset_microns` (`pngget.c:252`), `png_get_y_offset_microns` (`pngget.c:272`), `png_get_x_offset_pixels` (`pngget.c:292`), `png_get_y_offset_pixels` (`pngget.c:312`), `png_get_oFFs` (`pngget.c:994`) | yes |
| `x_pixels_per_unit` | `png_uint_32` (`pnginfo.h:171`) | horizontal pixel density | PNG_pHYs_SUPPORTED | `png_set_pHYs` (`pngset.c:742`) | `png_get_x_pixels_per_meter` (`pngget.c:135`), `png_get_pixels_per_meter` (`pngget.c:176`), `png_get_pixel_aspect_ratio` (`pngget.c:198`), `png_get_pixel_aspect_ratio_fixed` (`pngget.c:221`), `png_get_pHYs_dpi` (`pngget.c:447`), `png_get_pHYs` (`pngget.c:1109`) | yes |
| `y_pixels_per_unit` | `png_uint_32` (`pnginfo.h:172`) | vertical pixel density | PNG_pHYs_SUPPORTED | `png_set_pHYs` (`pngset.c:743`) | `png_get_y_pixels_per_meter` (`pngget.c:156`), `png_get_pixels_per_meter` (`pngget.c:176`), `png_get_pixel_aspect_ratio` (`pngget.c:199`), `png_get_pixel_aspect_ratio_fixed` (`pngget.c:221`), `png_get_pHYs_dpi` (`pngget.c:453`), `png_get_pHYs` (`pngget.c:1115`) | yes |
| `phys_unit_type` | `png_byte` (`pnginfo.h:173`) | resolution type (see PNG_RESOLUTION_ below) | PNG_pHYs_SUPPORTED | `png_set_pHYs` (`pngset.c:744`) | `png_get_x_pixels_per_meter` (`pngget.c:134`), `png_get_y_pixels_per_meter` (`pngget.c:155`), `png_get_pixels_per_meter` (`pngget.c:175`), `png_get_pHYs_dpi` (`pngget.c:459`), `png_get_pHYs` (`pngget.c:1121`) | yes |
| `num_exif` | `png_uint_32` (`pnginfo.h:177`) | Added at libpng-1.6.31 | PNG_eXIf_SUPPORTED | `png_set_eXIf_1` (`pngset.c:352`) | `png_get_eXIf_1` (`pngget.c:910`) | yes |
| `exif` | `png_bytep` (`pnginfo.h:178`) | - | PNG_eXIf_SUPPORTED | `png_free_data` (`png.c:637`), `png_set_eXIf_1` (`pngset.c:353`) | `png_free_data` (`png.c:634`), `png_get_eXIf_1` (`pngget.c:911`) | yes |
| `hist` | `png_uint_16p` (`pnginfo.h:188`) | - | PNG_hIST_SUPPORTED | `png_free_data` (`png.c:648`), `png_set_hIST` (`pngset.c:417`) | `png_free_data` (`png.c:647`), `png_get_hIST` (`pngget.c:929`), `png_set_hIST` (`pngset.c:420`) | yes |
| `pcal_purpose` | `png_charp` (`pnginfo.h:203`) | pCAL chunk description string | PNG_pCAL_SUPPORTED | `png_free_data` (`png.c:546`), `png_set_pCAL` (`pngset.c:539`) | `png_free_data` (`png.c:544`), `png_get_pCAL` (`pngget.c:1015`), `png_set_pCAL` (`pngset.c:542`) | yes |
| `pcal_X0` | `png_int_32` (`pnginfo.h:204`) | minimum value | PNG_pCAL_SUPPORTED | `png_set_pCAL` (`pngset.c:554`) | `png_get_pCAL` (`pngget.c:1016`) | yes |
| `pcal_X1` | `png_int_32` (`pnginfo.h:205`) | maximum value | PNG_pCAL_SUPPORTED | `png_set_pCAL` (`pngset.c:555`) | `png_get_pCAL` (`pngget.c:1017`) | yes |
| `pcal_units` | `png_charp` (`pnginfo.h:206`) | Latin-1 string giving physical units | PNG_pCAL_SUPPORTED | `png_free_data` (`png.c:547`), `png_set_pCAL` (`pngset.c:563`) | `png_free_data` (`png.c:545`), `png_get_pCAL` (`pngget.c:1020`), `png_set_pCAL` (`pngset.c:566`) | yes |
| `pcal_params` | `png_charpp` (`pnginfo.h:207`) | ASCII strings containing parameter values | PNG_pCAL_SUPPORTED | `png_free_data` (`png.c:557`), `png_set_pCAL` (`pngset.c:574`) | `png_free_data` (`png.c:549`), `png_get_pCAL` (`pngget.c:1021`), `png_set_pCAL` (`pngset.c:577`) | yes |
| `pcal_type` | `png_byte` (`pnginfo.h:208`) | equation type (see PNG_EQUATION_ below) | PNG_pCAL_SUPPORTED | `png_set_pCAL` (`pngset.c:556`) | `png_get_pCAL` (`pngget.c:1018`) | yes |
| `pcal_nparams` | `png_byte` (`pnginfo.h:209`) | number of parameters given in pcal_params | PNG_pCAL_SUPPORTED | `png_set_pCAL` (`pngset.c:557`) | `png_free_data` (`png.c:553`), `png_get_pCAL` (`pngget.c:1019`) | yes |
| `free_me` | `png_uint_32` (`pnginfo.h:213`) | flags items libpng is responsible for freeing | - | `png_data_freer` (`png.c:473`), `png_free_data` (`png.c:682`), `png_read_png` (`pngread.c:1057`), `png_handle_iCCP` (`pngrutil.c:1486`), `png_set_eXIf_1` (`pngset.c:354`), `png_set_hIST` (`pngset.c:429`), `png_set_pCAL` (`pngset.c:551`), `png_set_sCAL_s` (`pngset.c:669`), `png_set_PLTE` (`pngset.c:829`), `png_set_iCCP` (`pngset.c:936`), `png_set_text_2` (`pngset.c:1012`), `png_set_tRNS` (`pngset.c:1215`), `png_set_sPLT` (`pngset.c:1315`), `png_set_unknown_chunks` (`pngset.c:1479`) | `png_free_data` (`png.c:494`) | no |
| `unknown_chunks` | `png_unknown_chunkp` (`pnginfo.h:217`) | - | PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED | `png_free_data` (`png.c:613`), `png_set_unknown_chunks` (`pngset.c:1478`), `png_set_unknown_chunk_location` (`pngset.c:1549`) | `png_free_data` (`png.c:607`), `png_get_unknown_chunks` (`pngget.c:1264`), `png_set_unknown_chunks` (`pngset.c:1463`) | yes |
| `unknown_chunks_num` | `int` (`pnginfo.h:222`) | - | PNG_STORE_UNKNOWN_CHUNKS_SUPPORTED | `png_free_data` (`png.c:625`) | `png_free_data` (`png.c:620`), `png_get_unknown_chunks` (`pngget.c:1265`), `png_set_unknown_chunks` (`pngset.c:1463`), `png_set_unknown_chunk_location` (`pngset.c:1536`) | yes |
| `splt_palettes` | `png_sPLT_tp` (`pnginfo.h:227`) | - | PNG_sPLT_SUPPORTED | `png_free_data` (`png.c:584`), `png_set_sPLT` (`pngset.c:1314`) | `png_free_data` (`png.c:577`), `png_get_sPLT` (`pngget.c:752`), `png_set_sPLT` (`pngset.c:1299`) | yes |
| `splt_palettes_num` | `int` (`pnginfo.h:228`) | Match type returned by png_get API | PNG_sPLT_SUPPORTED | `png_free_data` (`png.c:600`) | `png_free_data` (`png.c:592`), `png_get_sPLT` (`pngget.c:753`), `png_set_sPLT` (`pngset.c:1299`) | yes |
| `scal_unit` | `png_byte` (`pnginfo.h:239`) | unit of physical scale | PNG_sCAL_SUPPORTED | `png_set_sCAL_s` (`pngset.c:633`) | `png_get_sCAL_fixed` (`pngget.c:1042`), `png_get_sCAL` (`pngget.c:1067`), `png_get_sCAL_s` (`pngget.c:1085`) | yes |
| `scal_s_width` | `png_charp` (`pnginfo.h:240`) | string containing height | PNG_sCAL_SUPPORTED | `png_free_data` (`png.c:534`), `png_set_sCAL_s` (`pngset.c:639`) | `png_free_data` (`png.c:532`), `png_get_sCAL_fixed` (`pngget.c:1047`), `png_get_sCAL` (`pngget.c:1068`), `png_get_sCAL_s` (`pngget.c:1086`), `png_set_sCAL_s` (`pngset.c:642`) | yes |
| `scal_s_height` | `png_charp` (`pnginfo.h:241`) | string containing width | PNG_sCAL_SUPPORTED | `png_free_data` (`png.c:535`), `png_set_sCAL_s` (`pngset.c:655`) | `png_free_data` (`png.c:533`), `png_get_sCAL_fixed` (`pngget.c:1048`), `png_get_sCAL` (`pngget.c:1069`), `png_get_sCAL_s` (`pngget.c:1087`), `png_set_sCAL_s` (`pngset.c:658`) | yes |
| `row_pointers` | `png_bytepp` (`pnginfo.h:248`) | the image bits | PNG_INFO_IMAGE_SUPPORTED | `png_free_data` (`png.c:673`), `png_read_png` (`pngread.c:1051`), `png_set_rows` (`pngset.c:1789`) | `png_free_data` (`png.c:666`), `png_get_rows` (`pngget.c:53`), `png_read_png` (`pngread.c:1047`), `png_set_rows` (`pngset.c:1785`) | yes |
| `cHRM` | `png_xy` (`pnginfo.h:252`) | - | PNG_cHRM_SUPPORTED | `png_get_cHRM_XYZ` (`pngget.c:569`), `png_get_cHRM_XYZ_fixed` (`pngget.c:610`), `png_set_cHRM_fixed` (`pngset.c:49`), `png_set_cHRM_XYZ_fixed` (`pngset.c:89`) | `png_get_cHRM` (`pngget.c:537`), `png_get_cHRM_fixed` (`pngget.c:639`) | yes |
| `gamma` | `png_fixed_point` (`pnginfo.h:256`) | - | PNG_gAMA_SUPPORTED | `png_read_transform_info` (`pngrtran.c:2140`), `png_set_gAMA_fixed` (`pngset.c:369`) | `png_get_gAMA_fixed` (`pngget.c:667`), `png_get_gAMA` (`pngget.c:687`) | yes |
| `rendering_intent` | `int` (`pnginfo.h:260`) | - | PNG_sRGB_SUPPORTED | `png_set_sRGB` (`pngset.c:857`) | `png_get_sRGB` (`pngget.c:708`) | yes |

### 8.6 Other private definitions

- **`PNG_STRUCT_PNG` (0x0001) and `PNG_STRUCT_INFO` (0x0002)** (`pngpriv.h:691-692`): documented as "flags for
  `png_create_struct`"; no C source or header references either name, so they are dead definitions in 1.6.59.
- **`png_xy` and `png_XYZ`** (`pngstruct.h:74-90`): `png_xy` holds red, green, blue and white x/y chromaticities, `png_XYZ` the nine
  CIE XYZ values of the three primaries, all `png_fixed_point` (scaled by 100000). `png_struct::chromaticities` is a `png_xy`
  (`pngstruct.h:274`); `png_XYZ_from_xy` converts (`pngpriv.h:2268-2269`).
- **`png_index` and `PNG_KNOWN_CHUNKS`** (`pngpriv.h:967`, `pngstruct.h:95-100`): the enum of known-chunk indices
  `PNG_INDEX_<name>`, with `PNG_INDEX_unknown` last (it is also the count). `png_chunk_flag_from_index` turns an index into
  a single bit of `png_struct::chunks` (`pngstruct.h:108`); `png_file_has_chunk`/`png_file_add_chunk` test and set it
  (`pngstruct.h:113-119`).
- **`png_compression_buffer`** (`pngstruct.h:58`; write side only): linked list of zlib output buffers, with
  `PNG_COMPRESSION_BUFFER_SIZE` (`pngstruct.h:64`) giving its size.
- **`PNG_ROWBYTES`** (`pngpriv.h:754-757`): see section 6.11.
- **`PNG_COLOR_DIST`** (`pngpriv.h:738-741`): sum of absolute differences of the R, G and B of two `png_color` values, used by
  `png_set_quantize` (`pngrtran.c:627`, `pngrtran.c:632`, `pngrtran.c:703`).

## 9. Discrepancies between the code and `png.h` or the manual

Where they differ, this document follows the code.

1. **`free_me` on `png_struct`.** `png.h:1837` says the `PNG_FREE_*` flags are for "`png_ptr->free_me` and
   `info_ptr->free_me`". `png_struct::free_me` (`pngstruct.h:349`) is never read or written by the reader or writer
   sources; `png_data_freer` changes only `info_ptr->free_me` (`png.c:463-478`). Section 6.10.
2. **`PNG_FP_MIN`.** `PNG_FP_MIN` is `-PNG_FP_MAX`, that is -0x7fffffff, not the most negative `png_fixed_point`
   (`png.h:656-657`).
3. **`png_get_int_32` of 0x80000000.** The most negative 32-bit value, big-endian bytes `80 00 00 00`, yields **0**, both from the
   function (`pngrutil.c:80-94`, the "no overflow" test at `pngrutil.c:87` fails and `return 0` follows) and from the
   `PNG_get_int_32` macro (it masks the magnitude with `0x7fffffff`, `png.h:2836-2839`). Verified by compiling and running both
   in this session. The code comment (`pngrutil.c:89-92`) says 0 is a deliberate "safe" value for invalid data.
4. **`png_image` write init and `opaque`.** `png.h:3293` says `opaque` "must be initialized to NULL" before a write. The code never
   reads the old value: `png_image_write_init` allocates a `png_control` and overwrites `image->opaque`
   (`pngwrite.c:1541-1556`), so a stale non-NULL pointer is leaked, not rejected. The read side is stricter in effect:
   `png_image_read_init` zeroes the whole `png_image` and then restores only `version` (`pngread.c:1140-1141`), so any field the
   application set before the call (including `flags`) is lost.
5. **Alpha in the simplified read API.** `png.h:2987-2989` says that when an alpha channel is present it is "returned as an
   associated alpha channel: the color/gray channels are scaled (pre-multiplied)". The code premultiplies only for **linear** (16-bit)
   formats, where it selects `PNG_ALPHA_STANDARD` (`pngread.c:3704-3710`); for 8-bit sRGB formats it uses `PNG_ALPHA_PNG`,
   leaving the colour channels unassociated (`pngread.c:3713`, `pngread.c:3720`), unless the application added
   `PNG_FORMAT_FLAG_ASSOCIATED_ALPHA` to the requested format, which switches to `PNG_ALPHA_OPTIMIZED` (`pngread.c:3724-3727`).
   The `png_set_alpha_mode` discussion at `png.h:1143-1157` describes the modes themselves; the format comment above is the one
   that is too general.
6. **`PNG_IMAGE_COLORMAP_SIZE`.** The comment (`png.h:3174-3177`) says that for a non-color-map format it returns "a size sufficient for 256
   entries". The macro is `PNG_IMAGE_SAMPLE_SIZE(format) * (image).colormap_entries` (`png.h:3172-3173`): it returns that only
   if `colormap_entries` is 256. After `png_image_begin_read_from_*` it is the file's palette size capped at 256 (`pngread.c:1327-1331`), so
   it can be smaller.
7. **`PNG_SKIP_sRGB_CHECK_PROFILE` and `PNG_sRGB_PROFILE_CHECKS`.** `PNG_SKIP_sRGB_CHECK_PROFILE` is defined at `png.h:3465` (value 4, under the
   comment "SOFTWARE: Check ICC profile for sRGB", next to the `png_set_option` option numbers) but no `.c` file tests it, and `PNG_sRGB_PROFILE_CHECKS` is referenced by no source (section 7.1); only the
   dfa comment (`pnglibconf.dfa:716-752`) describes the levels.
8. **`png_struct` members that the reader never uses**: `compression` (`pngstruct.h:232`), `filter` (`pngstruct.h:233`),
   `free_me` (`pngstruct.h:349`), `skip_length` (`pngstruct.h:321`) and `cur_palette` (`pngstruct.h:327`); all of these show "-" in
   both columns of section 8.1. (`time_buffer`, `pngstruct.h:343`, is read only by `png_convert_to_rfc1123`, `png.c:801`.)
9. **`PNG_STRUCT_*`, `PNG_RGBA`, `PNG_FLAG_STRIP_ERROR_TEXT` and `png_set_strip_error_numbers`** exist in the headers but nothing uses them
   (sections 8.3, 8.4, 8.6). `png_set_strip_error_numbers` is an empty function (`pngerror.c:748-753`) and needs the unset
   `PNG_ERROR_NUMBERS_SUPPORTED`.
10. **A comment that names a field that does not exist.** `png_handle_chunk` mentions "the chunks_seen fields in png_struct"
    (`pngrutil.c:3130`); the field is `chunks` (`pngstruct.h:192`).
11. **`PNG_TRANSFORM_STRIP_FILLER*`** are documented "write only" (`png.h:862-865`) and indeed nothing in `png_read_png` handles them
    (`png_read_png` is in `pngread.c`; no occurrence of the macro there); this is consistent, not a discrepancy, but it means a
    read-side `png_read_png(..., PNG_TRANSFORM_STRIP_FILLER, ...)` silently does nothing.

## 10. Open or uncertain items

- **Hardware options.** Only the default CMake configuration with `PNG_HARDWARE_OPTIMIZATIONS=OFF` was considered. What a
  configure on x86, ARM or other targets adds to `pnglibconf.h` (the `*_OPT` settings, `PNG_INTEL_SSE_*`) was not generated here.
- **`PNG_READ_OPT_PLTE_SUPPORTED` and `PNG_POINTER_INDEXING_SUPPORTED`** are defined in the default build but referenced by no C
  source; the dfa says only that the first concerns an optional PLTE in RGB(A) images (`pnglibconf.dfa:870-875`). Treated as no-ops.
- **`PNG_FORMAT_FLAG_ASSOCIATED_ALPHA`.** Where it is honoured in the simplified API is only partly traced: on read at
  `pngread.c:3724-3727` (choosing `PNG_ALPHA_OPTIMIZED`) and `pngread.c:3964-3965`; its effect on the write path (`pngwrite.c`) was not
  traced. *(uncertain)*
- **`png_image_format` and the colormap flag.** For palette input `png_image_format` sets `PNG_FORMAT_FLAG_COLORMAP`
  itself (`pngread.c:1200-1201`), so `image->format` after `png_image_begin_read_*` already says "color-mapped"; whether the
  manual promises this was not checked. *(uncertain)*
- **`png_composite` rounding.** The no-division and division forms are not exhaustively compared (section 6.11).
- **`PNG_ROWBYTES` overflow** on a 32-bit `size_t` depends on caller-side bounds that were not traced (section 6.11).
- **Scan limits.** The "Set by"/"Read by" tables (sections 8.1, 8.4, 8.5) are text scans, not data-flow analysis; see the caveat at the
  start of section 8. A function listed as the setter may only set it conditionally.
- **`PNG_*_SUPPORTED` "removes" column.** Derived by reading `#ifdef` guards in `png.h`/`pngpriv.h` and `pnglibconf.dfa`; rows marked
  *(uncertain)* were not traced, and cascades (an option that another `requires`) are not expanded (section 7.2).
