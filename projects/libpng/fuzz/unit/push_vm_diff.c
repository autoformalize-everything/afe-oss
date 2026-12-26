/* push_vm_diff: libpng's progressive reader against the oracle's VM, driven by the same byte-coded
   program (docs/PLAN.md, "The VM"). The two traces of what the application's callbacks saw, and of
   the warnings and errors libpng raised, must be equal byte for byte, up to the first error that
   only one side can reach ("Skipped chunks" below).

   Input, front to back:

       n           1 byte
       program     n bytes: the instructions Png.Oracle.Vm.decodeProgram reads of them, which stops
                   at END (0), at a byte that is no opcode and at an operand cut short (the opcodes
                   and operands are in fuzz/vm/vm.h); vm_run reads them the same way
       datastream  the rest of the input

   An input shorter than 1 + n is skipped, and so is one whose first IHDR claims more than 2^24
   samples (libpng_app_skip, fuzz/ffi/libpng_app.h). The inputs are short to focus on the program,
   at most 255 bytes, and the chunking and settings it chooses (plan/fuzz.toml runs it with
   -max_len=2048 and 16384).

   libpng is given the program and the datastream (vm_run, fuzz/vm/vm.c): a read struct made with
   png_create_read_struct_2 and its own allocator, the info, row and end callbacks of the PLAN, and
   the instructions, each FEED a png_process_data call on a copy of its piece (pngpread.c:49-62).
   The oracle is given the same bytes (Png.Ffi.Unit.PushVm.trace): the program decoded by
   decodeProgram and run by Png.Oracle.Vm.run on real zlib (Png.Ffi.Zlib.real). Both sides write
   the events in the PLAN's format.

   Skipped chunks: the oracle reads 19 ancillary chunks and checks their CRC, but not their content
   (vm_skipped_chunks, vm.h).

   - Warnings about them are in neither trace. libpng's side drops what is raised while libpng is
     processing one of them, the oracle's (filterWarnings) what starts with the name of one and
     `: `.
   - An error is *unmodelled* when only one side can reach it for that reason: an error of libpng's
     over the content of such a chunk, libpng's `iCCP: duplicate` after an iCCP it counted in spite
     of its CRC (pngrutil.c:1466), or the oracle's `duplicate` for a chunk libpng has complained
     about before and so may not have counted (vm_unmodelled, vm.h). When the next event of one side
     is an unmodelled error and the other's is not the same, or there is none, the comparison ends
     there without a finding: what came before it has been compared, and what follows is outside
     the oracle's model. If the two are the same, the comparison goes on.
   - All other errors are compared: `CRC error`, and what png_handle_chunk checks before it calls a
     handler, such as `out of place` (but for that `iCCP: duplicate`).

   The preconditions of png_process_data, and how vm_run meets them:

   - the read struct and the info struct exist (pngpread.c:53-54): png_create_read_struct_2
     (pngread.c:40-80) and png_create_info_struct (png.c:365-388); a run where libpng gives none is
     skipped, as is one where the system refused memory: the oracle does not model that;
   - png_set_progressive_read_fn installs png_push_fill_buffer (pngpread.c:923-935) along with
     the callbacks. A NULL callback suppresses that event's callback (pngpread.c:883-903).
     Errors and warnings go to their own handlers (pngerror.c:38-49, 176-185);
   - png_start_read_image is called once, from the first info callback. A second call invokes
     png_app_error (pngread.c:209-215), which can warn after SETBENIGN 1 (pngset.c:1936-1938,
     pngerror.c:350-356). When requested, png_set_interlace_handling sets PNG_INTERLACE before
     row initialization reads it (pngtrans.c:126-138, pngrutil.c:4423-4435);
   - the struct is not fed again after an error: libpng's errors do not return to their caller
     (libpng-manual.txt:4258-4264) and the manual's answer to one is png_destroy_read_struct
     (libpng-manual.txt:419-421). RESUME makes the program feed it again all the same, which the
     oracle mirrors, so the traces are compared (vm.h says what is then not judged: memory).

   Memory: vm_run's allocator reports a block libpng leaked, and a pointer it freed that it did
   not own, with unit_fail (vm.h). On a run without RESUME that is an upstream bug.

   A disagreement prints the first event on which the traces differ, from each side, on lines of
   their own, then the program and the size of the datastream, then one of
   `AFE-FUZZ: push-vm: the traces differ in an info event`, `... in a row event`, `... in a finish
   event`, `... in a warning`, `... in an error` (the kind is the tag of libpng's event), or
   `push-vm: the oracle's trace ends early`, `push-vm: libpng's trace ends early`. With
   AFE_FUZZ_DUMP=PATH the harness writes libpng's trace to PATH and compares nothing. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libpng_app.h"
#include "unit.h"
#include "../vm/vm.h"

/* Png.Ffi.Unit.PushVm (Lean's own prototypes: the byte arrays are owned). */
extern lean_object *initialize_libpng_Png_Ffi_Unit_PushVm(uint8_t builtin);
extern lean_object *png_push_vm_lean_trace(lean_object *prog, lean_object *input);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_libpng_Png_Ffi_Unit_PushVm);
    return 0;
}

static uint32_t be32(const uint8_t *p)
{
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

/* The size of the event of the trace t[0..n) that starts at `pos` (< n), or 0 when what starts
   there is no whole event: an unknown tag, or an event the trace is too short for (docs/PLAN.md,
   "The VM", the table of the trace format). */
static size_t event_size(const uint8_t *t, size_t n, size_t pos)
{
    size_t left = n - pos;
    uint64_t size;

    switch (t[pos]) {
    case 1: /* info: tag, width, height, bit depth, colour type, interlace type */
        size = 12;
        break;
    case 2: /* row: tag, row, pass, 0, or 1 and the length and the bytes */
        if (left < 7)
            return 0;
        size = 7;
        if (t[pos + 6] != 0) {
            if (left < 11)
                return 0;
            size = 11 + (uint64_t)be32(t + pos + 7);
        }
        break;
    case 3: /* finish: tag, the palette (count, triples), 0, or 1 and the length and the bytes */
        if (left < 5)
            return 0;
        size = 6 + 3 * (uint64_t)be32(t + pos + 1);
        if (size > left)
            return 0;
        if (t[pos + size - 1] != 0) {
            if (left - size < 4)
                return 0;
            size += 4 + (uint64_t)be32(t + pos + size);
        }
        break;
    case 4: /* warning */
    case 5: /* error: tag, the length in 2 bytes, the text */
        if (left < 3)
            return 0;
        size = 3 + ((size_t)t[pos + 1] << 8 | t[pos + 2]);
        break;
    default:
        return 0;
    }
    return size <= left ? (size_t)size : 0;
}

/* The words of the finding for the kind of event with tag `tag`. */
static const char *differ_in(uint8_t tag)
{
    switch (tag) {
    case 1: return "push-vm: the traces differ in an info event";
    case 2: return "push-vm: the traces differ in a row event";
    case 3: return "push-vm: the traces differ in a finish event";
    case 4: return "push-vm: the traces differ in a warning";
    default: return "push-vm: the traces differ in an error";
    }
}

/* Shows the next event, or the end of the trace, when the other side has a different length. */
static void show_trace_result(const char *label, const uint8_t *trace, size_t len, size_t pos)
{
    if (pos == len) {
        fprintf(stderr, "%s: end of trace\n", label);
    } else {
        size_t n = event_size(trace, len, pos);

        unit_show(label, trace + pos, n != 0 ? n : len - pos);
    }
}

/* Whether the event of libpng's trace at `pos` is an unmodelled error. */
static int libpng_unmodelled(const vm_unmodelled *unmodelled, size_t pos)
{
    for (size_t i = 0; i < unmodelled->errors_len; i++)
        if (unmodelled->errors[i] == pos)
            return 1;
    return 0;
}

/* Whether the oracle's event, of `size` bytes, is an unmodelled error: `NAME: duplicate`, where
   libpng may not have counted an earlier chunk NAME. */
static int oracle_unmodelled(const vm_unmodelled *unmodelled, const uint8_t *event, size_t size)
{
    static const char duplicate[] = ": duplicate";
    const size_t n = sizeof duplicate - 1;

    if (size != 3 + 4 + n || event[0] != 5 || memcmp(event + 3 + 4, duplicate, n) != 0)
        return 0;
    for (int i = 0; i < VM_SKIPPED_CHUNKS; i++)
        if (memcmp(event + 3, vm_skipped_chunks[i], 4) == 0)
            return unmodelled->uncounted >> i & 1;
    return 0;
}

/* NULL if the traces are the same, up to an unmodelled error if there is one; if not, prints where
   they first differ and returns the words of the finding. The traces are read event by event, so
   that the finding names the kind of the first event that differs. */
static const char *first_difference(const uint8_t *lib, size_t lib_len, const uint8_t *orc,
                                    size_t orc_len, const vm_unmodelled *unmodelled)
{
    size_t a = 0, b = 0, index = 0;

    for (;; index++) {
        size_t la, lb;

        if (a == lib_len && b == orc_len)
            return NULL;
        if (a == lib_len || b == orc_len) {
            if (a < lib_len ? libpng_unmodelled(unmodelled, a)
                            : oracle_unmodelled(unmodelled, orc + b, event_size(orc, orc_len, b)))
                return NULL;
            fprintf(stderr, "push-vm: event %zu is the first of one trace only\n", index);
            show_trace_result("libpng's result", lib, lib_len, a);
            show_trace_result("the oracle's result", orc, orc_len, b);
            return a == lib_len ? "push-vm: libpng's trace ends early"
                                : "push-vm: the oracle's trace ends early";
        }
        la = event_size(lib, lib_len, a);
        lb = event_size(orc, orc_len, b);
        if (la == 0 || lb == 0) {
            /* No event: the harness's own format is broken, on one side or both. */
            fprintf(stderr, "push-vm: event %zu is not an event, libpng's at byte %zu, the "
                    "oracle's at byte %zu\n", index, a, b);
            unit_show("libpng's bytes", lib + a, lib_len - a);
            unit_show("the oracle's bytes", orc + b, orc_len - b);
            unit_fail("push-vm: a trace is not a sequence of events");
        }
        if (la != lb || memcmp(lib + a, orc + b, la) != 0) {
            if (libpng_unmodelled(unmodelled, a) || oracle_unmodelled(unmodelled, orc + b, lb))
                return NULL;
            fprintf(stderr, "push-vm: the traces first differ in event %zu, libpng's at byte %zu "
                    "of %zu, the oracle's at byte %zu of %zu\n", index, a, lib_len, b, orc_len);
            unit_show("libpng's event", lib + a, la);
            unit_show("the oracle's event", orc + b, lb);
            return differ_in(lib[a]);
        }
        a += la;
        b += lb;
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    const uint8_t *prog, *stream;
    size_t n, stream_size, trace_len;
    uint8_t *trace;
    vm_unmodelled unmodelled;
    lean_object *oracle;
    const char *what;

    if (size < 1)
        return 0;
    n = data[0];
    if (size - 1 < n)
        return 0;
    prog = data + 1;
    stream = data + 1 + n;
    stream_size = size - 1 - n;
    if (libpng_app_skip(stream, stream_size))
        return 0;

    if (vm_run(prog, n, stream, stream_size, &trace, &trace_len, &unmodelled) != VM_OK)
        return 0;
    if (unit_dump("AFE_FUZZ_DUMP", trace, trace_len)) {
        free(unmodelled.errors);
        free(trace);
        return 0;
    }

    oracle = png_push_vm_lean_trace(unit_bytes(prog, n), unit_bytes(stream, stream_size));
    what = first_difference(trace, trace_len, unit_data(oracle), unit_size(oracle), &unmodelled);
    if (what != NULL) {
        unit_show("program", prog, n);
        fprintf(stderr, "datastream: %zu bytes\n", stream_size);
        unit_fail(what);
    }
    lean_dec(oracle);
    free(unmodelled.errors);
    free(trace);
    return 0;
}
