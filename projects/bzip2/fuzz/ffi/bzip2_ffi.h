#ifndef BZIP2_FFI_H
#define BZIP2_FFI_H

#include <lean/lean.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Starts the Lean runtime and one module of the Bzip2Ffi library, given its generated
   initializer `initialize_bzip2_Bzip2_Ffi_<Module>` (the module's dependencies come with it).
   A process runs one such module: the first call initializes it, later calls with the same
   initializer return the same status, and a call with another one returns BZ_CONFIG_ERROR.
   Returns BZ_OK or BZ_CONFIG_ERROR. Thread-safe. bzip2_oracle_init is this call for
   Bzip2.Ffi.Oracle. */
int bzip2_ffi_init(lean_object *(*initialize_module)(uint8_t builtin));

#ifdef __cplusplus
}
#endif

#endif
