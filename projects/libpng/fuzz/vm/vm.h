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

   with the warnings of the 19 chunks the oracle does not interpret ("tEXt: ...") dropped, which is
   what Png.Oracle.Vm.filterWarnings does on the other side (docs/PLAN.md, "Normalisation"); vm_run
   drops as well the warnings libpng raises while it handles one of those chunks without writing
   the name (the sPLT handler's png_warning texts: vm.c, in_skipped_chunk).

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
   libpng gave no read struct, or the arguments cannot be a program and a datastream (`prog` or
   `data` NULL with a non-zero size, `trace` or `trace_len` NULL). Nothing is returned; a harness
   skips the input. */
#define VM_FAILED (-1)

/* Runs the program `prog[0..prog_len)` on the datastream `data[0..size)`: a new read struct,
   made with png_create_read_struct_2 and the allocator described above, with an error and a
   warning function and the info, row and end callbacks of docs/PLAN.md that record the events
   above, and the instructions in order. On VM_OK `*trace` holds the trace in a malloc'd buffer
   of `*trace_len` bytes (possibly 0, the buffer is there all the same), which the caller
   releases with `free`. On VM_FAILED `*trace` is NULL and `*trace_len` is 0 (if both are valid).

   Each piece a FEED hands to png_process_data is a copy of its own, of exactly its size, so that
   AddressSanitizer sees a read past the end of the piece. The run ends with
   png_destroy_read_struct on every path: the program's end, an error that longjmp returned to
   the setjmp of the run (the manual's answer to one, libpng-manual.txt:419-421), and after
   RESUME. libpng's errors do not return to their caller (libpng-manual.txt:4258-4264), so a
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
           uint8_t **trace, size_t *trace_len);

#ifdef __cplusplus
}
#endif

#endif
