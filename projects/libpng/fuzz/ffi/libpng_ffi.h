/* Starting the Lean side of a program. Every program of fuzz/ links the Lean libraries (the
   oracle, the decoder and the PngFfi modules); this is how one starts. */
#ifndef LIBPNG_FFI_H
#define LIBPNG_FFI_H

#include <lean/lean.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status of png_ffi_init. */
#define PNG_FFI_OK 0
#define PNG_FFI_ERROR (-1)

/* Starts the Lean runtime and one module of the PngFfi library (fuzz/ffi/Png/Ffi/), given its
   generated initializer `initialize_libpng_Png_Ffi_<Module>` (for Png.Ffi.Unit.Read:
   `initialize_libpng_Png_Ffi_Unit_Read`; the modules it imports come with it). A process starts
   one such module: the first call initializes it, later calls with the same initializer return
   the same status without initializing again, and a call with another one returns
   PNG_FFI_ERROR. Returns PNG_FFI_OK or PNG_FFI_ERROR (the initializer failed, or it is NULL).
   Thread-safe. The module's `@[export]` functions may be called once it has returned
   PNG_FFI_OK. Defined in zlib_shim.c. */
int png_ffi_init(lean_object *(*initialize_module)(uint8_t builtin));

#ifdef __cplusplus
}
#endif

#endif
