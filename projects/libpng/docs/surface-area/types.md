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
- if the array is full, `max_text` grows to `num_text + incoming` rounded up to a multiple of 8
  (`pngset.c:966-993`); allocation failure reports `too many text chunks` and returns 1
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
