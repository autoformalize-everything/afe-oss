/* The C half of Png.Ffi.Zlib (fuzz/ffi/Png/Ffi/Zlib.lean): the system zlib behind the abstract
   inflate of the oracle and the decoder, and the start of the Lean runtime (png_ffi_init).

   A stream is an external object holding a z_stream. libpng drives zlib's inflate with an input
   window, an output window and the return code (png_process_IDAT_data, pngpread.c:515-598), so
   the shim makes the same call and keeps what libpng reads after it: the return code, the input
   consumed (`avail_in`, from which `used` follows) and the bytes written (`avail_out`, from
   which the output follows), and `msg`, which the handlers of the iCCP, zTXt and iTXt chunks
   report (pngrutil.c:1507-1534, pngrutil.c:2559, pngrutil.c:2675).

   The Lean interfaces are pure: a state may be used again after a call made from it, and then
   gives the same results. The call is made in place on the z_stream when the object is not
   shared (lean_is_exclusive: a run that uses each state once copies nothing) and on an
   inflateCopy of it when it is. `init` is one object shared by every user (a constant of
   Png.Ffi.Zlib, marked persistent), so the first call from it copies a stream that has read
   nothing. */

#include "zlib_shim.h"

#include <lean/lean.h>
#include <limits.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

#include "libpng_ffi.h"

typedef struct {
    z_stream strm;
    int ret;   /* the return code of the last inflate call: Z_OK before the first */
    uInt used; /* the input that call consumed */
} stream_t;

static void stream_finalize(void *data)
{
    stream_t *z = data;
    inflateEnd(&z->strm);
    free(z);
}

static void stream_foreach(void *data, b_lean_obj_arg f)
{
    (void)data;
    (void)f;
}

static lean_external_class *stream_class;
static pthread_once_t stream_class_once = PTHREAD_ONCE_INIT;

static void register_stream_class(void)
{
    stream_class = lean_register_external_class(stream_finalize, stream_foreach);
}

static lean_object *wrap(stream_t *z)
{
    pthread_once(&stream_class_once, register_stream_class);
    return lean_alloc_external(stream_class, z);
}

static stream_t *stream_of(b_lean_obj_arg o)
{
    return lean_get_external_data(o);
}

static stream_t *stream_alloc(void)
{
    stream_t *z = calloc(1, sizeof *z);
    if (z == NULL)
        lean_internal_panic_out_of_memory();
    return z;
}

/* The stream of `*o` for the caller to change: that of `*o` itself when nothing else refers to
   it, else that of an inflateCopy of it, which replaces `*o` (the reference to the shared object
   is released). An allocation failure ends the process: the interfaces cannot report one. */
static stream_t *own(lean_object **o)
{
    stream_t *src = stream_of(*o), *z;

    if (lean_is_exclusive(*o))
        return src;
    z = stream_alloc();
    if (inflateCopy(&z->strm, &src->strm) != Z_OK) {
        free(z);
        lean_internal_panic_out_of_memory();
    }
    z->ret = src->ret;
    z->used = src->used;
    lean_dec(*o);
    *o = wrap(z);
    return z;
}

lean_object *png_zlib_init(lean_object *unit)
{
    stream_t *z = stream_alloc();

    (void)unit;
    if (inflateInit2(&z->strm, 0) != Z_OK) {
        free(z);
        lean_internal_panic("png_zlib_init: inflateInit2 failed");
    }
    z->ret = Z_OK;
    return wrap(z);
}

lean_object *png_zlib_reset(lean_object *stream)
{
    stream_t *z = own(&stream);

    if (inflateReset2(&z->strm, 0) != Z_OK)
        lean_internal_panic("png_zlib_reset: inflateReset2 failed");
    z->ret = Z_OK;
    z->used = 0;
    return stream;
}

lean_object *png_zlib_call(lean_object *stream, b_lean_obj_arg input, b_lean_obj_arg room)
{
    stream_t *z = own(&stream);
    size_t input_size = lean_sarray_size(input);
    uInt avail_in = input_size > UINT_MAX ? UINT_MAX : (uInt)input_size;
    uInt avail_out = lean_is_scalar(room) && lean_unbox(room) <= UINT_MAX
                         ? (uInt)lean_unbox(room) : UINT_MAX;
    lean_object *out = lean_alloc_sarray(1, 0, avail_out);
    lean_object *pair;

    /* The windows are Lean's memory, lent for the call: `next_in` is not `const` in zlib.h
       unless ZLIB_CONST, and zlib does not write to it. `next_out` is never NULL, whatever the
       room (inflate answers Z_STREAM_ERROR to a NULL one). */
    z->strm.next_in = (Bytef *)lean_sarray_cptr(input);
    z->strm.avail_in = avail_in;
    z->strm.next_out = lean_sarray_cptr(out);
    z->strm.avail_out = avail_out;
    z->ret = inflate(&z->strm, Z_SYNC_FLUSH);
    z->used = avail_in - z->strm.avail_in;
    lean_sarray_set_size(out, avail_out - z->strm.avail_out);
    z->strm.next_in = Z_NULL;
    z->strm.avail_in = 0;
    z->strm.next_out = Z_NULL;
    z->strm.avail_out = 0;

    pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, stream);
    lean_ctor_set(pair, 1, out);
    return pair;
}

uint32_t png_zlib_ret(b_lean_obj_arg stream)
{
    return (uint32_t)(int32_t)stream_of(stream)->ret;
}

uint32_t png_zlib_used(b_lean_obj_arg stream)
{
    return (uint32_t)stream_of(stream)->used;
}

lean_object *png_zlib_msg(b_lean_obj_arg stream)
{
    const char *msg = stream_of(stream)->strm.msg;
    lean_object *some;

    if (msg == NULL)
        return lean_box(0);
    some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, lean_mk_string(msg));
    return some;
}

/* Lean's module initialization retains global GMP constants for the process lifetime, which the
   leak checker would report. */
extern void __lsan_disable(void) __attribute__((weak));
extern void __lsan_enable(void) __attribute__((weak));

static pthread_mutex_t init_lock = PTHREAD_MUTEX_INITIALIZER;
static lean_object *(*init_module)(uint8_t) = NULL;
static int init_status = PNG_FFI_ERROR;

static int initialize(lean_object *(*initialize_module)(uint8_t))
{
    lean_object *res;

    if (__lsan_disable != NULL)
        __lsan_disable();
    res = initialize_module(1);
    if (__lsan_enable != NULL)
        __lsan_enable();
    if (lean_io_result_is_error(res)) {
        lean_dec(res);
        return PNG_FFI_ERROR;
    }
    lean_dec(res);
    lean_io_mark_end_initialization();
    lean_init_task_manager();
    return PNG_FFI_OK;
}

int png_ffi_init(lean_object *(*initialize_module)(uint8_t builtin))
{
    int status;

    if (initialize_module == NULL || pthread_mutex_lock(&init_lock) != 0)
        return PNG_FFI_ERROR;
    if (init_module == NULL) {
        init_module = initialize_module;
        init_status = initialize(initialize_module);
    }
    status = init_module == initialize_module ? init_status : PNG_FFI_ERROR;
    pthread_mutex_unlock(&init_lock);
    return status;
}
