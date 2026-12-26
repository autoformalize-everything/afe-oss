/* The libpng half of the stateful fuzzer push-vm (docs/PLAN.md, "The VM"): libpng's progressive
   reader driven by a byte-coded program, and the trace of what the application's callbacks saw.
   The oracle's half is Png.Oracle.Vm.run (oracle/Png/Oracle/Vm.lean); the harness
   unit/push_vm_diff.c runs both on the same program and datastream and compares the traces byte
   for byte. vm.c is linked into every program of fuzz/ (build.sh compiles every .c file of
   fuzz/vm/ and links it into each).

   The program is the bytes of the PLAN's table, instructions back to back, little-endian
   operands:

     00 END                          stop reading the program
     01 FEED n (2 bytes)             png_process_data with the next min(n, left) bytes, also none
     02 FEEDALL                      png_process_data with all that is left
     03 SETINTERLACE on (1)          the info callback calls png_set_interlace_handling
     04 SETCRC critical ancillary    png_set_crc_action(critical, ancillary), one byte each
     05 SETBENIGN on (1)             png_set_benign_errors(on)
     06 SETLIMITS width height       png_set_user_limits, 4 bytes each
     07 SETCHUNKCACHE n (4)          png_set_chunk_cache_max
     08 SETCHUNKMALLOC n (4)         png_set_chunk_malloc_max (0 is unlimited)
     09 RESUME on (1)                after an error, go on with the next instruction

   A byte that is no opcode, or an operand cut short, ends the program like END, as
   Png.Oracle.Vm.decodeProgram does; a flag is true when its byte is not 0. vm_run does exactly what
   the program says: when it ends, nothing more is fed.

   The trace is the events in order (numbers big-endian):

     01 width(4) height(4) bit_depth(1) color_type(1) interlace_type(1)     the info callback
     02 row(4) pass(1) 00 | 02 row(4) pass(1) 01 length(4) bytes            the row callback
     03 count(4) count*(r g b) 00 | 03 count(4) count*(r g b) 01 length(4) bytes   the end callback
     04 length(2) text                                                      a warning
     05 length(2) text                                                      an error

   The oracle does not interpret the content of the 19 chunks of vm_skipped_chunks (docs/PLAN.md,
   "Normalisation"). A warning raised while libpng is processing one of them is not in the trace,
   whatever its text: some do not begin with the chunk's name and `: ` (pngrutil.c:1635). In the
   oracle all do, and Png.Oracle.Vm.filterWarnings drops them by it. An error raised there is in the
   trace, and vm_unmodelled says which of them the oracle does not model.

   libpng allocates through this file's malloc and free functions, which keep a table of the live
   blocks (png_create_read_struct_2, png.h:885-888, and PNG_USER_MEM_SUPPORTED,
   scripts/pnglibconf.h.prebuilt:131). The checks are in vm_run. */
#ifndef LIBPNG_VM_H
#define LIBPNG_VM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Status of vm_run. */
#define VM_OK 0
/* vm_run could not do its work: the system refused memory (to the harness, or for a request of
   libpng's: the oracle does not model memory exhaustion, so the run says nothing about libpng),
   libpng gave no read or info struct, or the arguments cannot be a program and a datastream
   (`prog` or `data` NULL with a non-zero size, an output pointer NULL). Nothing is returned;
   a harness skips the input. */
#define VM_FAILED (-1)

/* The chunks whose content the oracle does not interpret: Png.Oracle.Vm.skippedChunks, in its
   order. */
#define VM_SKIPPED_CHUNKS 19
extern const char vm_skipped_chunks[VM_SKIPPED_CHUNKS][5];

/* Which errors only one side can reach, because the oracle does not model the content of the
   skipped chunks. A harness that finds such an error on one side, and not the same event on the
   other, has compared all there is to compare. */
typedef struct {
    /* libpng's side: the positions in the trace of the errors raised by the handler of a skipped
       chunk over its content, `errors_len` of them, ascending. Not among them are the errors the
       oracle mirrors: the CRC error and what png_handle_chunk checks before it calls the handler
       (is_mirrored, vm.c). Of the latter, one is among them: `iCCP: duplicate` after libpng has
       warned of the CRC of an iCCP and may have counted it all the same (pngrutil.c:1466), which
       the oracle has not. A buffer the caller releases with `free`. */
    size_t *errors;
    size_t errors_len;
    /* The oracle's side: bit i is set when libpng complained about the content of a chunk
       vm_skipped_chunks[i] that may occur only once. libpng may then not have counted it as seen
       (pngrutil.c:3219-3223), and the oracle has: the next one is a `duplicate` for the oracle
       alone. */
    uint32_t uncounted;
} vm_unmodelled;

/* Runs the program `prog[0..prog_len)` on the datastream `data[0..size)`: a new read struct,
   made with png_create_read_struct_2 and the allocator described above, with an error and a
   warning function and the info, row and end callbacks of docs/PLAN.md that record the events
   above, and the instructions in order. On VM_OK `*trace` holds the trace in a malloc'd buffer
   of `*trace_len` bytes (possibly 0, the buffer is there all the same), which the caller
   releases with `free`, and `*unmodelled` is filled in. On VM_FAILED `*trace` is NULL,
   `*trace_len` is 0 and `*unmodelled` is all zero (if the three pointers are valid).

   Each piece a FEED hands to png_process_data is a copy of its own, of exactly its size, so that
   AddressSanitizer sees a read past the end of the piece. The run ends with
   png_destroy_read_struct after an incomplete setup, at the program's end, after an error that
   longjmp returned to the setjmp of the run (the manual's answer to one, libpng-manual.txt:419-421),
   and after RESUME. libpng's errors do not return to their caller (libpng-manual.txt:4258-4264), so a
   program that feeds the struct again after one uses libpng outside its contract: that is what
   RESUME makes the run do ("resumed", below).

   Memory is judged here, and the failure is unit_fail (unit/unit.h: one `AFE-FUZZ:` line, then
   abort), after details on lines of their own:

     "push-vm: libpng freed a pointer it did not allocate"   libpng's free function got a pointer
                                    that is not a live block (a block it freed before, or never
                                    allocated), reported where it happens, so that the stack shows
                                    who freed it;
     "push-vm: libpng leaked memory"  a block is still live after png_destroy_read_struct (the
                                    details give the allocation stack of the first blocks under
                                    AddressSanitizer);
     "push-vm: libpng raised an error while it was destroyed"  the error function was called
                                    inside png_destroy_read_struct, where there is nothing to
                                    jump back to.

   On a run that was not resumed these judge libpng alone: a finding there is an upstream bug
   (reported where plan/fuzz.toml's `upstream_bugs` says), not a change to the oracle. A run is
   *resumed* when a FEED or FEEDALL ran after an error: then the first two are not reported (a
   free of a pointer that is not live is ignored, and the blocks still live after
   png_destroy_read_struct are freed), the traces are still compared, since the oracle mirrors
   libpng's code there too. No allocation is made to fail. */
int vm_run(const uint8_t *prog, size_t prog_len, const uint8_t *data, size_t size,
           uint8_t **trace, size_t *trace_len, vm_unmodelled *unmodelled);

#ifdef __cplusplus
}
#endif

#endif
