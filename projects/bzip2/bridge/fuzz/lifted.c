#include "lifted.h"

#include <lean/lean.h>
#include <stdio.h>

/*
 * The most basic blocks one call of one lifted function may run (`Step.run` spends one unit per
 * block, and `Library.link` gives a callee its caller's fuel less one). README.md, "Fuzzing the
 * lifted code", says how it was chosen.
 */
#ifndef LIFTED_FUEL
#define LIFTED_FUEL 20000000
#endif

/* ffi/Bzip2/BridgeFfi.lean's @[export] declarations, as Lean compiles them. */
extern lean_object *initialize_bzip2_Bzip2_BridgeFfi(uint8_t builtin);
extern lean_object *bzip2_lifted_lean_decompress(size_t stack, size_t fuel, lean_object *source,
                                                 uint32_t cap, uint32_t small);
extern lean_object *bzip2_lifted_lean_compress(size_t stack, size_t fuel, lean_object *source,
                                               uint32_t cap, uint32_t level, uint32_t work_factor);

/*
 * Lean keeps constants for the life of the process, and makes some at their first use, so
 * LeakSanitizer looks at the native side only: what the lifted side allocates is left out.
 */
extern void __lsan_disable(void);
extern void __lsan_enable(void);

/*
 * GMP's memory. A Lean number of more than 63 bits (a pointer-sized integer or its mask) is a GMP
 * integer, and most operations of the semantics make some; with ASan's malloc they took most of
 * the run. libbz2 does not use GMP. Sizes up to 64 bytes come from free lists that are never
 * returned, larger ones from malloc.
 */
extern void __gmp_set_memory_functions(void *(*)(size_t), void *(*)(void *, size_t, size_t),
                                       void (*)(void *, size_t));

typedef union gmp_cell {
    union gmp_cell *next;
    char bytes[16];
} gmp_cell;

static gmp_cell *gmp_free_cells[5]; /* cells of 16 * i bytes */

static void *gmp_alloc(size_t size)
{
    size_t class = (size + 15) / 16;
    if (class >= 5 || class == 0) {
        void *block = malloc(size);
        if (block == NULL)
            abort();
        return block;
    }
    if (gmp_free_cells[class] == NULL) {
        enum { CELLS = 4096 };
        gmp_cell *slab = malloc(CELLS * class * sizeof(gmp_cell));
        if (slab == NULL)
            abort();
        for (size_t i = 0; i < CELLS; i++) {
            slab[i * class].next = gmp_free_cells[class];
            gmp_free_cells[class] = &slab[i * class];
        }
    }
    gmp_cell *cell = gmp_free_cells[class];
    gmp_free_cells[class] = cell->next;
    return cell;
}

static void gmp_free(void *block, size_t size)
{
    size_t class = (size + 15) / 16;
    if (class >= 5 || class == 0) {
        free(block);
        return;
    }
    gmp_cell *cell = block;
    cell->next = gmp_free_cells[class];
    gmp_free_cells[class] = cell;
}

static void *gmp_realloc(void *block, size_t old_size, size_t new_size)
{
    void *moved = gmp_alloc(new_size);
    memcpy(moved, block, old_size < new_size ? old_size : new_size);
    gmp_free(block, old_size);
    return moved;
}

static void die(const char *what)
{
    fprintf(stderr, "bridge-fuzz: the harness itself failed: %s\n", what); /* no finding */
    abort();
}

void lifted_init(void)
{
    __gmp_set_memory_functions(gmp_alloc, gmp_realloc, gmp_free);
    __lsan_disable();
    lean_object *res = initialize_bzip2_Bzip2_BridgeFfi(1);
    __lsan_enable();
    if (lean_io_result_is_error(res))
        die("the Lean module does not initialize");
    lean_dec(res);
    lean_io_mark_end_initialization();
}

static lean_object *byte_array(const uint8_t *data, size_t size)
{
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    if (size != 0)
        memcpy(lean_sarray_cptr(bytes), data, size);
    return bytes;
}

static uint8_t *copy_field(lean_object *value, unsigned field, unsigned cap)
{
    lean_object *bytes = lean_ctor_get(value, field);
    if (lean_sarray_size(bytes) != cap)
        die("the lifted destination changed its size");
    uint8_t *copy = malloc(cap == 0 ? 1 : cap);
    if (copy == NULL)
        die("out of memory");
    memcpy(copy, lean_sarray_cptr(bytes), cap);
    return copy;
}

/* `value` is a Bzip2.BridgeFfi.Result: three object fields, then two UInt32 fields. */
static run_result finish(lean_object *value, unsigned cap)
{
    lean_object *stop = lean_ctor_get(value, 2);
    if (lean_string_size(stop) > 1) { /* the size counts the final NUL */
        fprintf(stderr, "BRIDGE-FUZZ: the lifted code stopped: %s\n", lean_string_cstr(stop));
        abort();
    }
    run_result result;
    result.dest = copy_field(value, 0, cap);
    result.defined = copy_field(value, 1, cap);
    result.dest_len = lean_ctor_get_uint32(value, 3 * sizeof(void *));
    result.ret = (int)lean_ctor_get_uint32(value, 3 * sizeof(void *) + 4);
    lean_dec(value);
    return result;
}

run_result lifted_decompress(const uint8_t *source, unsigned source_len, unsigned cap, int small)
{
    __lsan_disable();
    lean_object *value = bzip2_lifted_lean_decompress(LIFTED_DECOMPRESS_STACK, LIFTED_FUEL,
                                                      byte_array(source, source_len), cap,
                                                      (uint32_t)small);
    __lsan_enable();
    return finish(value, cap);
}

run_result lifted_compress(const uint8_t *source, unsigned source_len, unsigned cap, int level,
                           int work_factor)
{
    __lsan_disable();
    lean_object *value = bzip2_lifted_lean_compress(LIFTED_COMPRESS_STACK, LIFTED_FUEL,
                                                    byte_array(source, source_len), cap,
                                                    (uint32_t)level, (uint32_t)work_factor);
    __lsan_enable();
    return finish(value, cap);
}

void compare_runs(const run_result *lifted, const run_result *native, unsigned cap)
{
    if (lifted->ret != native->ret) {
        fprintf(stderr, "BRIDGE-FUZZ: return values differ: lifted %d, native %d\n", lifted->ret,
                native->ret);
        abort();
    }
    if (lifted->dest_len != native->dest_len) {
        fprintf(stderr, "BRIDGE-FUZZ: *destLen differs: lifted %u, native %u (both returned %d)\n",
                lifted->dest_len, native->dest_len, native->ret);
        abort();
    }
    for (unsigned i = 0; i < cap; i++) {
        uint8_t expected = lifted->defined[i] ? lifted->dest[i] : NATIVE_FILL;
        if (expected != native->dest[i]) {
            fprintf(stderr, "BRIDGE-FUZZ: output byte %u of %u differs: lifted %s0x%02x, native "
                    "0x%02x (both returned %d)\n", i, cap,
                    lifted->defined[i] ? "" : "unwritten, so ", expected, native->dest[i],
                    native->ret);
            abort();
        }
    }
}
