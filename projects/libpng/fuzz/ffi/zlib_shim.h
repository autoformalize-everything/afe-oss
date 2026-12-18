/* zlib behind the oracle's and the decoder's abstract inflate: the C half of Png.Ffi.Zlib
   (fuzz/ffi/Png/Ffi/Zlib.lean), which declares these six functions with `@[extern]` and says
   what each one means. They are called by the Lean code Lake generates, which declares them
   itself; this header gives the definitions in zlib_shim.c a prototype to be checked against.

   A stream is a Lean external object holding a zlib `z_stream`, with the return code and the
   input used of the last `inflate` call. Lean's calling convention: an argument is owned (the
   call consumes it) unless it is marked borrowed, and a result is owned. */
#ifndef LIBPNG_ZLIB_SHIM_H
#define LIBPNG_ZLIB_SHIM_H

#include <lean/lean.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* A new stream uses `inflateInit2(strm, 0)`, as in the default progressive reader with the
   system zlib (pngrutil.c:462-476, pngrutil.c:491-501).
   `unit` is the boxed `Unit` argument, which stands for no argument. */
lean_object *png_zlib_init(lean_object *unit);

/* `inflateReset2(strm, 0)` on the stream (pngrutil.c:482-489): in place when `stream` is not
   shared (`lean_is_exclusive`), on an `inflateCopy` of it otherwise. */
lean_object *png_zlib_reset(lean_object *stream);

/* One direct `inflate(strm, Z_SYNC_FLUSH)` call with the borrowed ByteArray `input` as
   the input window and room for the borrowed Nat `room` bytes of output (each cut to what an
   `unsigned int` holds, as `avail_in` and `avail_out`): in place when `stream` is not shared,
   on an `inflateCopy` of it otherwise. Returns the pair of the stream after the call and the
   ByteArray of the bytes the call wrote. */
lean_object *png_zlib_call(lean_object *stream, b_lean_obj_arg input, b_lean_obj_arg room);

/* The return code of the stream's last `inflate` call, as an `Int32`'s 32 bits (`Z_OK`, 0,
   before the first call). */
uint32_t png_zlib_ret(b_lean_obj_arg stream);

/* The bytes of input the last call consumed: the window it was given less `avail_in` after it. */
uint32_t png_zlib_used(b_lean_obj_arg stream);

/* `z_stream.msg`: an `Option String`, `none` for NULL. */
lean_object *png_zlib_msg(b_lean_obj_arg stream);

#ifdef __cplusplus
}
#endif

#endif
