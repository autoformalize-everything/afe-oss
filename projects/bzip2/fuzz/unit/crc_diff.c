/* Differential fuzzing of libbz2's CRC code against the oracle's (Bzip2.Oracle.Crc), called
   directly, with no block or stream around it: the table BZ2_crc32Table (crctable.c:31-99), the
   macros BZ_UPDATE_CRC and BZ_FINALISE_CRC (bzlib_private.h:162-172), and the combined CRC step
   of the compressor (compress.c:607-608).

   Input, read front to back; missing bytes are 0, so every input is used:
     1 byte    flags: bit 0 set starts the update from BZ_INITIALISE_CRC's 0xffffffff
               (bzlib_private.h:157-160), as every block does (bzlib.c:123,
               decompress.c:526), instead of from the next word
     4 bytes   the starting state otherwise, little-endian: any value, as BZ_UPDATE_CRC has no
               precondition on it
     2 bytes   start, little-endian, taken modulo n + 2
     2 bytes   stop, little-endian, taken modulo n + 2
     4 bytes   combined, the combined CRC before the step, little-endian
     4 bytes   blockCRC, the finalised block CRC folded in, little-endian
     n bytes   data: the rest of the input

   The C macros work on one byte and have no slice; the slice is Crc.update's: data[start, stop)
   with stop clamped to n, and empty when start is not below the clamped stop. Taking start and
   stop modulo n + 2 reaches every slice, stop past the end and start past stop. The step
   (compress.c:607-608) has no precondition: combinedCRC and blockCRC are UInt32s.

   Checks, each printing `AFE-FUZZ: crc: ...` on a disagreement:
     0. Once, in LLVMFuzzerInitialize: BZ2_crc32Table and Crc.table have 256 entries each and
        agree entry by entry.
     1. BZ_UPDATE_CRC (bzlib_private.h:167-172) over data[start, stop), from the starting state,
        and Crc.update give the same state; BZ_FINALISE_CRC (bzlib_private.h:162-165) of it and
        Crc.finalise give the same CRC. From BZ_INITIALISE_CRC, Crc.crc32 gives that CRC too.
     2. The step of compress.c:607-608 and Crc.combine give the same combined CRC, from the
        input's combined and blockCRC, and from the input's combined and the CRC of check 1. */

#include <stdint.h>
#include <stdio.h>

#include "bzlib_private.h"
#include "unit.h"

/* Generated from Bzip2.Ffi.Unit.Crc's @[export] declarations. */
extern lean_object *initialize_bzip2_Bzip2_Ffi_Unit_Crc(uint8_t builtin);
extern lean_object *bzip2_unit_lean_crc_table(lean_object *unit);
extern uint32_t bzip2_unit_lean_crc_update(uint32_t c, lean_object *data, uint32_t start,
                                           uint32_t stop);
extern uint32_t bzip2_unit_lean_crc_finalise(uint32_t c);
extern uint32_t bzip2_unit_lean_crc32(lean_object *data, uint32_t start, uint32_t stop);
extern uint32_t bzip2_unit_lean_crc_combine(uint32_t combined, uint32_t block_crc);

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_bzip2_Bzip2_Ffi_Unit_Crc);
    lean_object *r = bzip2_unit_lean_crc_table(lean_box(0));
    if (unit_size(r) != 4 * 256)
        unit_fail("crc: table: the oracle's table has a wrong number of entries");
    for (size_t i = 0; i < 256; i++) {
        if (BZ2_crc32Table[i] != unit_word(r, i)) {
            fprintf(stderr, "BZ2_crc32Table[%zu]: libbz2 0x%08x, oracle 0x%08x\n", i,
                    (unsigned)BZ2_crc32Table[i], (unsigned)unit_word(r, i));
            unit_fail("crc: table: entries differ");
        }
    }
    lean_dec(r);
    return 0;
}

static uint32_t unit_u32(unit_input *in)
{
    uint32_t lo = unit_u16(in);
    return lo | (uint32_t)unit_u16(in) << 16;
}

/* The step of compress.c:607-608 on (combined, block_crc), checked against Crc.combine. */
static void check_combine(UInt32 combined, UInt32 block_crc)
{
    UInt32 c = combined;
    c = (c << 1) | (c >> 31);
    c ^= block_crc;
    uint32_t o = bzip2_unit_lean_crc_combine(combined, block_crc);
    if (c != o) {
        fprintf(stderr, "combine(0x%08x, 0x%08x): libbz2 0x%08x, oracle 0x%08x\n",
                (unsigned)combined, (unsigned)block_crc, (unsigned)c, (unsigned)o);
        unit_fail("crc: combine: combined CRCs differ");
    }
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    unit_input in = {data, size, 0};
    uint8_t flags = unit_u8(&in);
    int from_init = flags & 1;
    UInt32 chosen = unit_u32(&in);
    uint16_t start_raw = unit_u16(&in);
    uint16_t stop_raw = unit_u16(&in);
    UInt32 combined = unit_u32(&in);
    UInt32 block_crc = unit_u32(&in);
    const uint8_t *bytes = in.pos < in.size ? in.data + in.pos : in.data;
    size_t n = in.size - in.pos;
    uint32_t start = (uint32_t)(start_raw % (n + 2));
    uint32_t stop = (uint32_t)(stop_raw % (n + 2));

    UInt32 init = chosen;
    if (from_init) {
        BZ_INITIALISE_CRC(init);
    }

    /* Check 1: Crc.update's slice, then the macros byte by byte. */
    UInt32 crc = init;
    size_t end = stop < n ? stop : n;
    for (size_t i = start; i < end; i++)
        BZ_UPDATE_CRC(crc, bytes[i]);
    lean_object *arr = unit_bytes(bytes, n);
    if (from_init)
        lean_inc(arr);
    uint32_t o = bzip2_unit_lean_crc_update(init, arr, start, stop);
    if (crc != o) {
        fprintf(stderr, "update from 0x%08x over [%u, %u) of %zu bytes: libbz2 0x%08x, "
                "oracle 0x%08x\n", (unsigned)init, (unsigned)start, (unsigned)stop, n,
                (unsigned)crc, (unsigned)o);
        unit_fail("crc: update: states differ");
    }
    UInt32 state = crc;
    BZ_FINALISE_CRC(crc);
    o = bzip2_unit_lean_crc_finalise(state);
    if (crc != o) {
        fprintf(stderr, "finalise(0x%08x): libbz2 0x%08x, oracle 0x%08x\n", (unsigned)state,
                (unsigned)crc, (unsigned)o);
        unit_fail("crc: finalise: CRCs differ");
    }
    if (from_init) {
        o = bzip2_unit_lean_crc32(arr, start, stop);
        if (crc != o) {
            fprintf(stderr, "crc32 over [%u, %u) of %zu bytes: libbz2 0x%08x, oracle 0x%08x\n",
                    (unsigned)start, (unsigned)stop, n, (unsigned)crc, (unsigned)o);
            unit_fail("crc: crc32: CRCs differ");
        }
    }

    /* Check 2. */
    check_combine(combined, block_crc);
    check_combine(combined, crc);
    return 0;
}
