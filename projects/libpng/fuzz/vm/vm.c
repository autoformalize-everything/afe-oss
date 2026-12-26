/* The libpng half of push-vm: see vm.h for what vm_run does and docs/PLAN.md ("The VM") for the
   program and the trace. This file says how libpng is driven.

   The read struct is made with png_create_read_struct_2 (pngread.c:40-80), which gives it the
   default configuration: benign errors are warnings (pngread.c:61-62), and the error and
   warning functions below record events. The info, row and end callbacks (pngpread.c:883-903)
   record an event each. The info callback is the reference application's
   (fuzz/ffi/libpng_app.c, docs/PLAN.md, "The reference application"): png_get_IHDR, and on the
   first call only png_start_read_image, preceded by png_set_interlace_handling when the program
   asked for it (pngtrans.c:126-138). A late IDAT can invoke the info callback again
   (pngpread.c:203-237, 269-278). A second start would call png_app_error (pngread.c:209-215),
   which warns after SETBENIGN 1 (pngset.c:1936-1938, pngerror.c:350-356). Each later info
   callback is an event too.

   The instructions run in a loop around setjmp. If a custom error function returns, png_error
   calls the default handler (pngerror.c:38-49), which calls png_longjmp (pngerror.c:657-668).
   That jumps to the installed target and aborts if control reaches its fallback
   (pngerror.c:671-691). The error function here records its event and calls png_longjmp to
   return to the setjmp of run_program. Without RESUME that ends the program. With RESUME
   the loop goes on with the next instruction, and the piece the failing FEED was given is spent.
   Everything the loop and the callbacks share lives in the heap (vm_state): automatic variables
   that change between setjmp and longjmp are indeterminate afterwards (C11 7.13.2.1).

   The row callback hands over the row buffer, and libpng's row_info (the width and the byte
   count of the row) is a local of png_push_process_row (pngpread.c:612-619) that the callback
   cannot see. The bytes of a row are PNG_ROWBYTES(pixel_depth, w) with w the width of the row
   after png_do_read_interlace when the application asked for interlace handling and the pass is
   below 6 (pngpread.c:656-661), else iwidth (pngpread.c:614), so the callback reads iwidth and
   pixel_depth of the png_struct, from libpng's own header (pngpriv.h, the copy build.sh compiled
   libpng from). That keeps the comparison on what libpng believes the row is: a row the harness
   computed by itself could disagree with libpng's where the oracle, which mirrors libpng, does not.

   Memory. The allocator keeps the live blocks in an open-addressing table keyed by address, so
   that a free of a pointer that is not in it is found without reading the pointer. */

#include "vm.h"

#include "pngpriv.h"
#include "unit.h"

#include <setjmp.h>
#include <stdlib.h>
#include <string.h>

#if defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    include <sanitizer/asan_interface.h>
#    define VM_HAVE_ASAN 1
#  endif
#endif

/* The number of leaked blocks whose details the harness prints. */
#define VM_SHOW_BLOCKS 6

/* png_pass_inc (pngpread.c:39-40): the factor png_do_read_interlace spreads a pixel by. */
static const unsigned char pass_inc[7] = {8, 8, 4, 4, 2, 2, 1};

/* The chunks whose content the oracle does not interpret (Png.Oracle.Vm.skippedChunks): see
   skipped_chunk below for what is done with them. */
const char vm_skipped_chunks[VM_SKIPPED_CHUNKS][5] = {
    "cHRM", "cICP", "cLLI", "eXIf", "gAMA", "hIST", "iCCP", "iTXt", "mDCV", "oFFs",
    "pCAL", "pHYs", "sBIT", "sCAL", "sPLT", "sRGB", "tEXt", "tIME", "zTXt"};

/* A deleted slot of the table of blocks: no block lives at address 1. */
#define TOMB ((void *)(uintptr_t)1)

typedef struct {
    void *ptr; /* NULL: free slot, TOMB: deleted, else the address of a live block */
    size_t size;
} vm_block;

/* Everything one run shares between vm_run, the instructions and the callbacks. */
typedef struct {
    /* The program and the datastream: borrowed from the caller. `pc` and `pos` are what has
       been read of them, advanced before an instruction runs, so that the one that fails is
       spent. */
    const uint8_t *prog;
    size_t prog_len, pc;
    const uint8_t *data;
    size_t size, pos;

    png_structp png_ptr;
    png_infop info_ptr;

    int interlace;  /* SETINTERLACE: the first info callback calls png_set_interlace_handling */
    int resume;     /* RESUME: after an error, go on */
    int feeding;    /* png_process_data is running */
    int errored;    /* an error has returned to the setjmp */
    int resumed;    /* a FEED ran after an error: libpng is used outside its contract */
    int have_info;  /* the info callback has recorded an event */
    int recording;  /* the callbacks and the warning and error functions write the trace */
    int destroying; /* png_destroy_read_struct is running */
    int nomem;      /* the system refused memory: the run says nothing about libpng */

    uint8_t *piece; /* the piece png_process_data is working on, freed when it is done */

    uint8_t *trace;
    size_t trace_len, trace_cap;

    /* What the caller gets as vm_unmodelled. `errors` has room for one error of each instruction:
       an error ends the instruction that raised it. */
    size_t *errors;
    size_t errors_len;
    uint32_t uncounted;
    /* libpng warned of the CRC of an iCCP while the handler held the stream: it may have counted
       that chunk as seen, which the oracle has not (note_iccp_crc). */
    int iccp_crc_counted;

    /* The live blocks of libpng's allocator. */
    vm_block *blocks;
    size_t blocks_cap; /* a power of 2 */
    size_t live;       /* slots that hold a block */
    size_t used;       /* slots that are not free: blocks and deleted ones */
} vm_state;

/* --- The trace ---------------------------------------------------------------------------- */

static void put(vm_state *vm, const void *bytes, size_t n)
{
    if (vm->nomem || n == 0)
        return;
    if (n > vm->trace_cap - vm->trace_len) {
        size_t cap = vm->trace_cap != 0 ? vm->trace_cap : 4096;
        uint8_t *grown;

        while (n > cap - vm->trace_len) {
            if (cap > SIZE_MAX / 2) {
                vm->nomem = 1;
                return;
            }
            cap *= 2;
        }
        grown = realloc(vm->trace, cap);
        if (grown == NULL) {
            vm->nomem = 1;
            return;
        }
        vm->trace = grown;
        vm->trace_cap = cap;
    }
    memcpy(vm->trace + vm->trace_len, bytes, n);
    vm->trace_len += n;
}

static void put8(vm_state *vm, unsigned v)
{
    uint8_t b = (uint8_t)v;

    put(vm, &b, 1);
}

static void put16(vm_state *vm, unsigned v)
{
    uint8_t b[2] = {(uint8_t)(v >> 8), (uint8_t)v};

    put(vm, b, 2);
}

static void put32(vm_state *vm, uint32_t v)
{
    uint8_t b[4] = {(uint8_t)(v >> 24), (uint8_t)(v >> 16), (uint8_t)(v >> 8), (uint8_t)v};

    put(vm, b, 4);
}

/* A warning or an error: the tag, the length in 2 bytes, one byte for each character. libpng's
   messages are far shorter (PNG_MAX_ERROR_TEXT is 196, pngerror.c:364). */
static void put_text(vm_state *vm, unsigned tag, png_const_charp message)
{
    size_t n = message != NULL ? strlen(message) : 0;

    if (n > 0xffff)
        n = 0xffff;
    put8(vm, tag);
    put16(vm, (unsigned)n);
    put(vm, message, n);
}

/* --- Memory: libpng's allocator, with a table of the live blocks -------------------------- */

static size_t block_hash(const void *p)
{
    uintptr_t x = ((uintptr_t)p >> 4) * (uintptr_t)0x9E3779B97F4A7C15ull;

    return (size_t)(x ^ (x >> 29));
}

/* The slot of the live block at `p`, or NULL. */
static vm_block *block_find(vm_state *vm, const void *p)
{
    size_t mask = vm->blocks_cap - 1;

    for (size_t i = block_hash(p) & mask;; i = (i + 1) & mask) {
        if (vm->blocks[i].ptr == p)
            return &vm->blocks[i];
        if (vm->blocks[i].ptr == NULL)
            return NULL;
    }
}

/* Puts the blocks into a table of `cap` slots (a power of 2): without the deleted slots.
   Returns 0 when the system has no memory for it. */
static int blocks_rehash(vm_state *vm, size_t cap)
{
    vm_block *table = calloc(cap, sizeof *table);

    if (table == NULL)
        return 0;
    for (size_t i = 0; i < vm->blocks_cap; i++) {
        void *p = vm->blocks[i].ptr;

        if (p != NULL && p != TOMB) {
            size_t j = block_hash(p) & (cap - 1);

            while (table[j].ptr != NULL)
                j = (j + 1) & (cap - 1);
            table[j] = vm->blocks[i];
        }
    }
    free(vm->blocks);
    vm->blocks = table;
    vm->blocks_cap = cap;
    vm->used = vm->live;
    return 1;
}

/* Records the live block at `p` of `size` bytes. Returns 0 when the system has no memory for
   the table. */
static int block_add(vm_state *vm, void *p, size_t size)
{
    size_t mask, i;

    if ((vm->used + 1) * 2 > vm->blocks_cap &&
        !blocks_rehash(vm, vm->live * 4 > vm->blocks_cap ? vm->blocks_cap * 2 : vm->blocks_cap))
        return 0;
    mask = vm->blocks_cap - 1;
    for (i = block_hash(p) & mask; vm->blocks[i].ptr != NULL && vm->blocks[i].ptr != TOMB;
         i = (i + 1) & mask)
        ;
    if (vm->blocks[i].ptr == NULL)
        vm->used++;
    vm->blocks[i].ptr = p;
    vm->blocks[i].size = size;
    vm->live++;
    return 1;
}

/* The malloc function of png_create_read_struct_2 (png.h:885-886), called by png_malloc_base
   (pngmem.c:91-92) with the png_struct, which during png_create_png_struct (png.c:258-362) is a
   temporary: the table is found through the mem_ptr that png_set_mem_fn stored. */
static png_voidp vm_malloc(png_structp png_ptr, png_alloc_size_t size)
{
    vm_state *vm = png_get_mem_ptr(png_ptr);
    void *p = malloc(size != 0 ? size : 1);

    if (p == NULL) {
        vm->nomem = 1;
        return NULL;
    }
    if (!block_add(vm, p, size)) {
        free(p);
        vm->nomem = 1;
        return NULL;
    }
    return p;
}

/* The free function (png.h:887-888), called by png_free (pngmem.c:240-241). A pointer that is
   not a live block is not freed, since freeing it is undefined: on a run that was not resumed
   it is the finding (the stack at the abort shows who freed it). */
static void vm_free(png_structp png_ptr, png_voidp ptr)
{
    vm_state *vm = png_get_mem_ptr(png_ptr);
    vm_block *block;

    if (ptr == NULL)
        return;
    block = block_find(vm, ptr);
    if (block == NULL) {
        if (vm->resumed)
            return;
        fprintf(stderr, "push-vm: free(%p): not a block libpng allocated and has not freed\n", ptr);
        unit_fail("push-vm: libpng freed a pointer it did not allocate");
        return;
    }
    block->ptr = TOMB;
    vm->live--;
    free(ptr);
}

/* Prints the blocks still live (details for the leak finding). */
static void show_live_blocks(const vm_state *vm)
{
    size_t shown = 0;

    fprintf(stderr, "push-vm: %zu block(s) of libpng's still live after png_destroy_read_struct\n",
            vm->live);
    for (size_t i = 0; i < vm->blocks_cap && shown < VM_SHOW_BLOCKS; i++) {
        void *p = vm->blocks[i].ptr;

        if (p == NULL || p == TOMB)
            continue;
        fprintf(stderr, "push-vm: live block %p of %zu bytes\n", p, vm->blocks[i].size);
#ifdef VM_HAVE_ASAN
        __asan_describe_address(p);
#endif
        shown++;
    }
}

/* Frees the blocks that are still live, and the table. */
static void free_blocks(vm_state *vm)
{
    for (size_t i = 0; i < vm->blocks_cap; i++)
        if (vm->blocks[i].ptr != NULL && vm->blocks[i].ptr != TOMB)
            free(vm->blocks[i].ptr);
    free(vm->blocks);
    vm->blocks = NULL;
    vm->blocks_cap = vm->live = vm->used = 0;
}

/* --- The error and warning functions, and the callbacks ----------------------------------- */

/* The index in vm_skipped_chunks of the chunk libpng is processing, or -1 when it is none of them.

   png_struct::chunk_name alone does not say so: it keeps its value until the next header is read
   (pngrutil.c:198, pngpread.c:417).
   - Between two FEEDs it still names the last chunk, and SETCRC can warn there
     (pngrtran.c:65-67): hence `feeding`.
   - While the next header is read, a length over 2^31-1 is an error before the new name is
     stored (pngrutil.c:45-46, 197-198), and a bad header is one after it (pngrutil.c:210-215).
     Neither is about the content of a chunk: hence PNG_HAVE_CHUNK_HEADER, set once
     png_read_chunk_header has returned (pngpread.c:197-198) and cleared once the chunk is done
     (pngpread.c:287).
   In between, with one of the 19 names, png_push_read_chunk only waits for the whole chunk and
   calls png_handle_chunk (pngpread.c:281-285), so every warning is about this chunk. (The errors
   of the waiting, pngpread.c:358-378, need a system out of memory or a buffer of 2^64 bytes.) One
   error is not: see is_mirrored. */
static int skipped_chunk(const vm_state *vm, png_const_structrp png_ptr)
{
    if (!vm->feeding || (png_ptr->mode & PNG_HAVE_CHUNK_HEADER) == 0)
        return -1;
    for (int i = 0; i < VM_SKIPPED_CHUNKS; i++)
        if (png_ptr->chunk_name == PNG_CHUNK_FROM_STRING(vm_skipped_chunks[i]))
            return i;
    return -1;
}

/* Whether the oracle mirrors the check that raised `message` while libpng was processing the
   skipped chunk `chunk`. Those checks are

   - the CRC (pngrutil.c:342-351), which handleSkipped makes too;
   - what png_handle_chunk checks before it calls the handler (pngrutil.c:3142-3193), which
     Png.Oracle.Dispatch.handleChunk makes too. libpng's `duplicate` is one of them, but for the
     iCCP of note_iccp_crc, which the caller handles. `too short` is also what the handler of iCCP
     says of its content (pngrutil.c:1360-1365); the table's is for less than LKMin = 14 bytes
     (pngrutil.c:3033, 3061, 3163-3164);
   - `Not enough compressed data` (pngpread.c:420-425), about the IDAT before the chunk, raised
     once the header of the chunk has been read.

   All other messages come from the chunk's handler and the functions it calls. */
static int is_mirrored(png_const_structrp png_ptr, int chunk, png_const_charp message)
{
    static const char *const reasons[] = {"CRC error", "missing IHDR", "out of place", "duplicate",
                                          "too long", "length exceeds libpng limit"};

    if (message == NULL)
        return 0;
    if (strcmp(message, "Not enough compressed data") == 0)
        return 1;
    if (strncmp(message, vm_skipped_chunks[chunk], 4) != 0 || strncmp(message + 4, ": ", 2) != 0)
        return 0;
    message += 6;
    if (strcmp(message, "too short") == 0)
        return png_ptr->chunk_name != png_iCCP || png_ptr->push_length < 14;
    for (size_t i = 0; i < sizeof reasons / sizeof reasons[0]; i++)
        if (strcmp(message, reasons[i]) == 0)
            return 1;
    return 0;
}

/* Notes that libpng complained about the content of the skipped chunk `chunk`. Its handler may
   then have returned handled_error, and png_handle_chunk has not counted the chunk as seen
   (pngrutil.c:3219-3223). That matters where a second one is a duplicate, so not for the four
   that may occur more than once (pngrutil.c:3068-3071, 3076). */
static void note_content(vm_state *vm, png_const_structrp png_ptr, int chunk)
{
    if (png_ptr->chunk_name != png_iTXt && png_ptr->chunk_name != png_sPLT &&
        png_ptr->chunk_name != png_tEXt && png_ptr->chunk_name != png_zTXt)
        vm->uncounted |= (uint32_t)1 << chunk;
}

/* Notes the one place where libpng counts as seen a chunk that the oracle does not: the handler
   of iCCP ignores the result of the CRC check it makes on a profile it accepted, while it still
   holds the zlib stream (pngrutil.c:1466), so a CRC error that only warns leaves handled_ok, and
   handleSkipped gives `error`. A later `iCCP: duplicate` is then libpng's alone. The handler's
   other CRC checks (pngrutil.c:1362, 1547) come where it holds no stream. A stream that an earlier
   iCCP left owned, after an error, can still be owned there, and the flag is then set for a chunk
   that neither side counts. That hides nothing: unless libpng has counted a chunk that the oracle
   has not, the oracle raises each `duplicate` libpng raises, and equal events are compared. */
static void note_iccp_crc(vm_state *vm, png_const_structrp png_ptr, png_const_charp message)
{
    if (png_ptr->zowner == png_iCCP && message != NULL && strcmp(message, "iCCP: CRC error") == 0)
        vm->iccp_crc_counted = 1;
}

/* png_error calls this (pngerror.c:38-49); it must not return, so the event is recorded and
   control goes back to the setjmp of run_program (or of png_create_png_struct, while the read
   struct is made). An error that only libpng can reach because of the content of a skipped chunk is
   marked as unmodelled. */
static void vm_error(png_structp png_ptr, png_const_charp message)
{
    vm_state *vm = png_get_error_ptr(png_ptr);

    if (vm->destroying) {
        fprintf(stderr, "push-vm: error \"%s\" in png_destroy_read_struct\n",
                message != NULL ? message : "");
        unit_fail("push-vm: libpng raised an error while it was destroyed");
    }
    if (vm->recording) {
        int chunk = skipped_chunk(vm, png_ptr);

        if (chunk >= 0 && !is_mirrored(png_ptr, chunk, message)) {
            note_content(vm, png_ptr, chunk);
            vm->errors[vm->errors_len++] = vm->trace_len;
        } else if (chunk >= 0 && vm->iccp_crc_counted && message != NULL &&
                   strcmp(message, "iCCP: duplicate") == 0) {
            vm->errors[vm->errors_len++] = vm->trace_len;
        }
        put_text(vm, 5, message);
    }
    png_longjmp(png_ptr, 1);
}

/* png_warning calls this (pngerror.c:176-185): the event is recorded, unless libpng is processing
   a skipped chunk. */
static void vm_warning(png_structp png_ptr, png_const_charp message)
{
    vm_state *vm = png_get_error_ptr(png_ptr);
    int chunk;

    if (!vm->recording)
        return;
    chunk = skipped_chunk(vm, png_ptr);
    if (chunk < 0) {
        put_text(vm, 4, message);
    } else if (!is_mirrored(png_ptr, chunk, message)) {
        note_content(vm, png_ptr, chunk);
    } else {
        note_iccp_crc(vm, png_ptr, message);
    }
}

/* png_push_have_info (pngpread.c:883-888). png_get_IHDR checks the header again with the
   limits of the moment (png_check_IHDR, pngget.c:974-976), which can warn and fail where
   png_handle_IHDR did not, if SETLIMITS ran in between: libpng does that to any application
   that calls it, and so does this one. */
static void vm_info(png_structp png_ptr, png_infop info_ptr)
{
    vm_state *vm = png_get_progressive_ptr(png_ptr);
    png_uint_32 width = 0, height = 0;
    int bit_depth = 0, color_type = 0, interlace_type = 0;
    int first = !vm->have_info;

    png_get_IHDR(png_ptr, info_ptr, &width, &height, &bit_depth, &color_type, &interlace_type,
                 NULL, NULL);
    put8(vm, 1);
    put32(vm, width);
    put32(vm, height);
    put8(vm, (unsigned)bit_depth);
    put8(vm, (unsigned)color_type);
    put8(vm, (unsigned)interlace_type);
    vm->have_info = 1;
    if (first) {
        if (vm->interlace)
            png_set_interlace_handling(png_ptr);
        png_start_read_image(png_ptr);
    }
}

/* The bytes of the row the row callback is given (see the comment at the top of the file). */
static size_t row_bytes(png_structp png_ptr, int pass)
{
    png_uint_32 w = png_ptr->iwidth;

    if (png_ptr->interlaced != 0 && (png_ptr->transformations & PNG_INTERLACE) != 0 && pass < 6)
        w *= pass_inc[pass];
    return PNG_ROWBYTES(png_ptr->pixel_depth, w);
}

/* png_push_have_row (pngpread.c:897-903): `new_row` is NULL for the rows that interlace handling
   asks for and the pass has no data for (pngpread.c:663-829). */
static void vm_row(png_structp png_ptr, png_bytep new_row, png_uint_32 row_num, int pass)
{
    vm_state *vm = png_get_progressive_ptr(png_ptr);

    put8(vm, 2);
    put32(vm, row_num);
    put8(vm, (unsigned)pass);
    if (new_row == NULL) {
        put8(vm, 0);
    } else {
        size_t n = row_bytes(png_ptr, pass);

        put8(vm, 1);
        put32(vm, (uint32_t)n);
        put(vm, new_row, n);
    }
}

/* png_push_have_end (pngpread.c:890-895): the palette and tRNS of the info struct, as the
   reference application reads them (png_get_PLTE, pngget.c:1130-1146, and png_get_tRNS,
   pngget.c:1211-1254). The tRNS of a palette image is its alpha values, else the two bytes of
   the grey sample, or the six of red, green and blue, big-endian. */
static void vm_end(png_structp png_ptr, png_infop info_ptr)
{
    vm_state *vm = png_get_progressive_ptr(png_ptr);
    png_colorp palette = NULL;
    int num_palette = 0;
    png_bytep trans_alpha = NULL;
    int num_trans = 0;
    png_color_16p trans_color = NULL;

    if (png_get_PLTE(png_ptr, info_ptr, &palette, &num_palette) == 0 || palette == NULL ||
        num_palette < 0)
        num_palette = 0;
    put8(vm, 3);
    put32(vm, (uint32_t)num_palette);
    for (int i = 0; i < num_palette; i++) {
        put8(vm, palette[i].red);
        put8(vm, palette[i].green);
        put8(vm, palette[i].blue);
    }
    if (png_get_tRNS(png_ptr, info_ptr, &trans_alpha, &num_trans, &trans_color) == 0) {
        put8(vm, 0);
        return;
    }
    put8(vm, 1);
    if (png_get_color_type(png_ptr, info_ptr) == PNG_COLOR_TYPE_PALETTE) {
        size_t n = trans_alpha != NULL && num_trans > 0 ? (size_t)num_trans : 0;

        put32(vm, (uint32_t)n);
        put(vm, trans_alpha, n);
    } else if (png_get_color_type(png_ptr, info_ptr) == PNG_COLOR_TYPE_RGB && trans_color != NULL) {
        put32(vm, 6);
        put16(vm, trans_color->red);
        put16(vm, trans_color->green);
        put16(vm, trans_color->blue);
    } else {
        put32(vm, 2);
        put16(vm, trans_color != NULL ? trans_color->gray : 0);
    }
}

/* --- The instructions ----------------------------------------------------------------------- */

static uint32_t le32(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

/* FEED: png_process_data (pngpread.c:49-62) with the next `n` bytes of the datastream, or the
   rest of it. The piece is a copy of its own. If png_process_data does not return (an error),
   `piece` stays in the state and run_program frees it. */
static void feed(vm_state *vm, size_t n)
{
    static uint8_t none;
    size_t left = vm->size - vm->pos;

    if (n > left)
        n = left;
    vm->piece = n != 0 ? malloc(n) : NULL;
    if (n != 0 && vm->piece == NULL) {
        vm->nomem = 1;
        return;
    }
    if (n != 0)
        memcpy(vm->piece, vm->data + vm->pos, n);
    vm->pos += n;
    if (vm->errored)
        vm->resumed = 1;
    vm->feeding = 1;
    png_process_data(vm->png_ptr, vm->info_ptr, n != 0 ? vm->piece : &none, n);
    vm->feeding = 0;
    free(vm->piece);
    vm->piece = NULL;
}

/* Runs the instruction at `pc` and returns 1, or returns 0 at the end of the program: END, a
   byte that is no opcode, an operand cut short (Png.Oracle.Vm.decodeOp). */
static int step(vm_state *vm)
{
    const uint8_t *p;
    size_t left = vm->prog_len - vm->pc;
    png_structp png_ptr = vm->png_ptr;

    if (left == 0)
        return 0;
    p = vm->prog + vm->pc;
    switch (p[0]) {
    case 0x01: /* FEED n */
        if (left < 3)
            return 0;
        vm->pc += 3;
        feed(vm, (size_t)p[1] | (size_t)p[2] << 8);
        return 1;
    case 0x02: /* FEEDALL */
        vm->pc += 1;
        feed(vm, vm->size - vm->pos);
        return 1;
    case 0x03: /* SETINTERLACE on */
        if (left < 2)
            return 0;
        vm->pc += 2;
        if (!vm->have_info)
            vm->interlace = p[1] != 0;
        return 1;
    case 0x04: /* SETCRC critical ancillary */
        if (left < 3)
            return 0;
        vm->pc += 3;
        png_set_crc_action(png_ptr, p[1], p[2]);
        return 1;
    case 0x05: /* SETBENIGN on */
        if (left < 2)
            return 0;
        vm->pc += 2;
        png_set_benign_errors(png_ptr, p[1] != 0);
        return 1;
    case 0x06: /* SETLIMITS width height */
        if (left < 9)
            return 0;
        vm->pc += 9;
        png_set_user_limits(png_ptr, le32(p + 1), le32(p + 5));
        return 1;
    case 0x07: /* SETCHUNKCACHE n */
        if (left < 5)
            return 0;
        vm->pc += 5;
        png_set_chunk_cache_max(png_ptr, le32(p + 1));
        return 1;
    case 0x08: /* SETCHUNKMALLOC n */
        if (left < 5)
            return 0;
        vm->pc += 5;
        png_set_chunk_malloc_max(png_ptr, le32(p + 1));
        return 1;
    case 0x09: /* RESUME on */
        if (left < 2)
            return 0;
        vm->pc += 2;
        vm->resume = p[1] != 0;
        return 1;
    default: /* END, and a byte that is no opcode */
        return 0;
    }
}

/* The instructions, in a loop around the setjmp: an error comes back here, and the program goes
   on only with RESUME. */
static void run_program(vm_state *vm)
{
    for (;;) {
        if (setjmp(png_jmpbuf(vm->png_ptr)) != 0) {
            free(vm->piece);
            vm->piece = NULL;
            vm->feeding = 0;
            vm->errored = 1;
            if (!vm->resume || vm->nomem)
                return;
        }
        if (vm->nomem || !step(vm))
            return;
    }
}

/* Releases what a finished (or failed) run holds, and the state. */
static void finish(vm_state *vm)
{
    free_blocks(vm);
    free(vm->piece);
    free(vm->trace);
    free(vm->errors);
    free(vm);
}

int vm_run(const uint8_t *prog, size_t prog_len, const uint8_t *data, size_t size,
           uint8_t **trace, size_t *trace_len, vm_unmodelled *unmodelled)
{
    vm_state *vm;
    png_structp png_ptr;
    png_infop info_ptr;
    int status = VM_FAILED;

    if (trace == NULL || trace_len == NULL || unmodelled == NULL)
        return VM_FAILED;
    *trace = NULL;
    *trace_len = 0;
    memset(unmodelled, 0, sizeof *unmodelled);
    if ((prog == NULL && prog_len != 0) || (data == NULL && size != 0))
        return VM_FAILED;

    vm = calloc(1, sizeof *vm);
    if (vm == NULL)
        return VM_FAILED;
    vm->prog = prog;
    vm->prog_len = prog_len;
    vm->data = data;
    vm->size = size;
    vm->blocks = calloc(64, sizeof *vm->blocks);
    vm->errors = calloc(prog_len + 1, sizeof *vm->errors);
    if (vm->blocks == NULL || vm->errors == NULL) {
        free(vm->blocks);
        free(vm->errors);
        free(vm);
        return VM_FAILED;
    }
    vm->blocks_cap = 64;

    png_ptr = png_create_read_struct_2(PNG_LIBPNG_VER_STRING, vm, vm_error, vm_warning, vm,
                                       vm_malloc, vm_free);
    info_ptr = png_ptr != NULL ? png_create_info_struct(png_ptr) : NULL;
    if (info_ptr != NULL) {
        vm->png_ptr = png_ptr;
        vm->info_ptr = info_ptr;
        png_set_progressive_read_fn(png_ptr, vm, vm_info, vm_row, vm_end);

        vm->recording = 1;
        run_program(vm);
        vm->recording = 0;
        status = VM_OK;
    }

    /* libpng's cleanup also accepts either struct being NULL (pngread.c:831-855, png.c:398-411). */
    vm->destroying = 1;
    png_destroy_read_struct(&png_ptr, &info_ptr, NULL);
    vm->destroying = 0;

    if (vm->live != 0 && !vm->resumed) {
        show_live_blocks(vm);
        unit_fail("push-vm: libpng leaked memory");
    }
    if (vm->nomem)
        status = VM_FAILED;
    if (status == VM_OK) {
        /* A trace of no event is a buffer all the same. */
        *trace = vm->trace != NULL ? vm->trace : malloc(1);
        if (*trace == NULL) {
            status = VM_FAILED;
        } else {
            *trace_len = vm->trace_len;
            vm->trace = NULL;
            unmodelled->errors = vm->errors;
            unmodelled->errors_len = vm->errors_len;
            unmodelled->uncounted = vm->uncounted;
            vm->errors = NULL;
        }
    }
    finish(vm);
    return status;
}
