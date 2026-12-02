# `BZ2_bzDecompress` called again after an error: undefined behaviour, or a leak

libbz2 does not make an error stick. After `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or
`BZ_MEM_ERROR`, a further `BZ2_bzDecompress` call resumes the decoder in the state where the
error left it (`RETURN` saves it, `decompress.c:40-41`, `619`). The stream VM found two
consequences.

## After a data error: undefined behaviour

In a 30-minute ASan+UBSan campaign, 105 of the first 143 failures were UBSan reports. All of
them came from a `BZ2_bzDecompress` call after `BZ_DATA_ERROR` on the same stream. All of them
went away once the VM stopped making such calls. The sites, all in `BZ2_decompress`:

| site | report |
|---|---|
| `decompress.c:259` | left shift of a negative or too large `Int32` (`origPtr`, read again after its range check failed) |
| `decompress.c:270-271` | index 16 out of bounds for `Bool[16]`: a write to `inUse16` after the loop resumed past its end |
| `decompress.c:315` | index 6 out of bounds for `UChar[6]`: a read of `pos`, the selectors' MTF table on the stack, at a stale `selectorMtf` value |
| `decompress.c:379`, `400`, `489` | left shift out of range of `Int32` (`zvec` in `GET_MTF_VAL`, resumed with a stale code length) |

The write to `inUse16` stays inside `DState`, which ASan does not watch: it overwrites the next
field. UBSan stops each run at the first report, so later effects were not seen.

## After `BZ_MEM_ERROR`: a leak (small mode)

Found by the stream VM's seeds (`fuzz/corpus/stream_vm-seed/oom-*`), before any fuzzing. The
VM checks that a decompressor has no live allocations after `BZ2_bzDecompressEnd`. It failed:

    AFE-FUZZ: leak: a decompressor has live allocations after End

**Outside the documented API.** The manual allows only `BZ2_bzDecompressEnd` after a return
other than `BZ_OK` ("Allowable next actions: BZ2_bzDecompress if BZ_OK was returned,
BZ2_bzDecompressEnd otherwise", `manual.xml:1592-1600`; also `manual.xml:1567-1569`). Nothing
checks this, and the library's behaviour when it is broken is worth knowing. The stream VM
does not call `BZ2_bzDecompress` again on a lane that returned one of these errors
(`skip:after-error`, `fuzz/VM_FORMAT.md`). It still makes calls after `BZ_STREAM_END`,
`BZ_SEQUENCE_ERROR` and `BZ_PARAM_ERROR`; those do not change the decoder's state.

### What happens

The block arrays are allocated as soon as the stream header's block size has been read.
`BZ2_decompress` (`decompress.c:206-219`) does it:

    GET_BITS(BZ_X_MAGIC_4, s->blockSize100k, 8)
    ...
    if (s->smallDecompress) {
       s->ll16 = BZALLOC( s->blockSize100k * 100000 * sizeof(UInt16) );
       s->ll4  = BZALLOC( ((1 + s->blockSize100k * 100000) >> 1) * sizeof(UChar) );
       if (s->ll16 == NULL || s->ll4 == NULL) RETURN(BZ_MEM_ERROR);
    }

When one of the two allocations fails, the other has already succeeded. `RETURN` saves the
state (`decompress.c:40-41`, `619`). That state is still `BZ_X_MAGIC_4`: `GET_BITS` sets it
on entry (`decompress.c:43-44`). On a second call the decoder resumes at `BZ_X_MAGIC_4`. It
reads the *next* 8 bits of input as a block size; for a real stream that is the `1` (`0x31`)
of the block magic, a valid size. It then allocates `ll16` and `ll4` again, overwriting the
pointers from the first call. `BZ2_bzDecompressEnd` frees only the current pointers
(`bzlib.c:870-872`), so the array that succeeded the first time is never freed.

With `small` = 0 there is one array (`tt`), whose failure leaves nothing allocated. The second
call allocates it again and decodes from the wrong position (`BZ_DATA_ERROR` follows), but
nothing leaks.

### Reproducer

The program below uses only the public API. Its allocator fails the third allocation (`DState`
and `ll16` succeed, `ll4` fails):

```c
#include <bzlib.h>
#include <stdio.h>
#include <stdlib.h>
static int live, calls;
static void *a(void *o, int n, int m) { (void)o; if (calls++ == 2) return NULL; live++; return malloc((size_t)n * m); }
static void f(void *o, void *p) { (void)o; if (p) { live--; free(p); } }
int main(void) {
    char text[] = "hello, hello, hello", comp[256], out[64];
    unsigned clen = sizeof comp;
    BZ2_bzBuffToBuffCompress(comp, &clen, text, sizeof text, 1, 0, 0);
    bz_stream s = {0};
    s.bzalloc = a; s.bzfree = f;
    BZ2_bzDecompressInit(&s, 0, 1 /* small */);
    s.next_in = comp; s.avail_in = clen; s.next_out = out; s.avail_out = sizeof out;
    int r1 = BZ2_bzDecompress(&s);   /* BZ_MEM_ERROR */
    int r2 = BZ2_bzDecompress(&s);   /* outside the API: called again after the error */
    BZ2_bzDecompressEnd(&s);
    printf("first=%d second=%d live allocations after End=%d\n", r1, r2, live);
    return live != 0;
}
```

    first=-3 second=-4 live allocations after End=1

Without the second call: `first=-3 second=0 live allocations after End=0`.

## For the specification and the oracle

- In the model, `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` and `BZ_MEM_ERROR` end the stream. The
  Lean model of the VM need not say what a further call does, and the VM never makes one.
- A fix upstream would remember the error in `DState` and return it again (or
  `BZ_SEQUENCE_ERROR`) on every later call, as `BZ_STREAM_END` already leads to
  `BZ_SEQUENCE_ERROR` (`bzlib.c:818`).
