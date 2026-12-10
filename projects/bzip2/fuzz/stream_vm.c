/*
 * The stream VM: libbz2's stateful streaming API driven by a byte-coded program, with
 * self-checks that need no oracle. fuzz/VM_FORMAT.md is the contract (wire format, operations,
 * fingerprints, skip reasons); a Lean model of the same VM will be compared trace for trace.
 *
 * Three streams ("lanes"): c compresses (BZ2_bzCompressInit/Compress/End, bzlib.c:148-480),
 * d0 and d1 decompress with small = 0 and small = 1 (BZ2_bzDecompressInit/Decompress/End,
 * bzlib.c:501-891), fed the same chunks. Every lane allocates through a counting allocator
 * that can be told to fail its n-th allocation.
 *
 * Checks (each failure prints `AFE-FUZZ: <reason>` and aborts):
 *
 *   lockstep   d0 and d1 return the same status, consume the same number of bytes and produce
 *              the same bytes on every call, until an injected allocation failure takes one of
 *              them elsewhere (on BZ_DATA_ERROR d0 may produce a prefix, and may return it where
 *              d1 still returns BZ_OK: "Corrupt data" below).
 *   chunking   what a d lane has produced is always a prefix of what BZ2_bzDecompress with
 *              small 1 and all of the input produces (the reference, run at d_init); when a d
 *              lane ends the stream or first fails, it does so with the reference's status,
 *              output and consumed count. A finished c stream decompresses to exactly the bytes c
 *              consumed, and, unless it was flushed, equals the one-shot compression of them:
 *              BZ2_bzBuffToBuffCompress, or one BZ_RUN and then BZ_FINISH when the last input
 *              came under BZ_RUN (check_c_stream says why).
 *   leaks      a lane has no live allocation after its End, or after an Init that failed.
 *   End        End returns BZ_OK on an initialised stream and BZ_PARAM_ERROR otherwise.
 *
 * Not called: BZ2_bzDecompress on a stream that returned BZ_DATA_ERROR, BZ_DATA_ERROR_MAGIC or
 * BZ_MEM_ERROR (skip:after-error). The manual allows only End after an error; libbz2 does not
 * check it and resumes its state machine where the error left it: after a data error that is
 * undefined behaviour (signed shifts past the range at decompress.c:259, index 16 of a Bool[16]
 * at decompress.c:270-271), after BZ_MEM_ERROR in small mode a leak
 * (docs/upstream-bugs/stream-vm-call-after-error.md).
 * flip on comp leaves alone the stream c is still writing (it would test the VM).
 *
 * Corrupt data. In fast mode (small 0) the call that finds the block walk corrupt returns
 * BZ_DATA_ERROR from inside its output loop (bzlib.c:633-634; bzlib_private.h:446, 453), before
 * it saves its progress (bzlib.c:664-679): the bytes it wrote in that call are in the buffer
 * but not reported (avail_out, next_out, total_out stay). Small mode reports them. So in that
 * call fast mode may report fewer bytes than small mode, and how many depends on the output
 * chunks: the reference is small mode's, fast mode's output is a prefix of it, and the
 * fingerprint shows both lanes with quirk:unreported-output. Fast mode also finds a run that the
 * end of its block cuts off right after writing the run's last byte (bzlib.c:633-634), even when
 * the call has no room left; small mode tests the room first (bzlib.c:715, 764) and finds it in
 * the next call that has some (bzlib.c:730-731, 779-780). So a call may return BZ_DATA_ERROR from
 * d0 and BZ_OK from d1, with d1's bytes the superset. d1 then returns BZ_OK, consuming and
 * producing nothing, on every call with no room (bzlib.c:764, 838) while d0 is skipped
 * (skip:after-error), and BZ_DATA_ERROR on its first call with room. If d_end comes first, d1 never
 * finds it: until the next d_init, d1 answers BZ_PARAM_ERROR (bzlib.c:814, 875) while d0 is still
 * skipped with BZ_DATA_ERROR.
 *
 * Against the oracle. Built with -DSTREAM_VM_ORACLE (fuzz/build.sh does, unless told to build
 * without Lean), the program also hands its input to Bzip2.Oracle.StreamVM.trace through the
 * FFI (ffi/bzip2_oracle.h) and, when the checks above have passed, compares the oracle's lines
 * with its own, one by one. At the first difference it prints both lines and
 * `AFE-FUZZ: stream VM: <op> differs from the oracle (<field>)`: <op> is the operation's name
 * on this side's line, <field> the first field that differs (ret, in, out, crc, allocs, or
 * `line` for anything else: a different operand, a skip reason, a missing or extra line).
 * Without the switch it needs no Lean.
 *
 * Set AFE_VM_TRACE=1 to print every step's fingerprint to stdout.
 */
#include <bzlib.h>
#ifdef STREAM_VM_ORACLE
#include "bzip2_oracle.h"
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* -- the wire format (VM_FORMAT.md) ---------------------------------------------------------- */

static const unsigned char WIRE_MAGIC[] = {'B', 'Z', '2', 'V', 'M', 0x01, 0x00};
#define WIRE_MAGIC_LEN 7
#define NOPS 12        /* operations in this version; ids are permanent */
#define LEGACY_NOPS 12 /* operations an input without the header selects among */
#define MAX_STEPS 256

#define PLAIN_CAP (256u << 10)
#define RAW_CAP (64u << 10)
#define COMP_CAP (2u * PLAIN_CAP + (256u << 10))
#define DOUT_CAP (2u << 20)
#define ALL ((size_t)-1)

struct dec {
    const uint8_t *p;
    size_t len, pos, nops;
};

static int dec_init(struct dec *d, const uint8_t *data, size_t size)
{
    d->p = data;
    d->len = size;
    d->pos = 0;
    d->nops = LEGACY_NOPS;
    if (size >= WIRE_MAGIC_LEN && memcmp(data, WIRE_MAGIC, WIRE_MAGIC_LEN) == 0) {
        if (size < WIRE_MAGIC_LEN + 2) return 0;
        size_t n = (size_t)data[WIRE_MAGIC_LEN] | (size_t)data[WIRE_MAGIC_LEN + 1] << 8;
        if (n < 1 || n > 256) return 0;
        d->nops = n;
        d->pos = WIRE_MAGIC_LEN + 2;
    }
    return 1;
}

static int dec_u8(struct dec *d, unsigned *out)
{
    if (d->pos >= d->len) return 0;
    *out = d->p[d->pos++];
    return 1;
}

static int dec_modn(struct dec *d, unsigned m, unsigned *out)
{
    unsigned b;
    if (!dec_u8(d, &b)) return 0;
    *out = m == 0 ? 0 : b % m;
    return 1;
}

/* A chunk size: one byte, class = b >> 5, low = b & 31 (VM_FORMAT.md, "Sizes"). */
static int dec_size(struct dec *d, size_t *out)
{
    unsigned b;
    if (!dec_u8(d, &b)) return 0;
    unsigned cls = b >> 5, low = b & 31;
    switch (cls) {
    case 0: *out = low; break;
    case 1: *out = 32 + (size_t)low * 8; break;
    case 2: *out = 512 + (size_t)low * 128; break;
    case 3: *out = 4096 + (size_t)low * 2048; break;
    case 4: *out = (size_t)1 << (low > 20 ? 20 : low); break;
    case 5: *out = 99970 + (size_t)low; break; /* 99970..100001: a level-1 block holds 99981 */
    default: *out = ALL; break;
    }
    return 1;
}

/* n = u8 % (max + 1), then n bytes */
static int dec_slice(struct dec *d, unsigned max, const uint8_t **out, size_t *n)
{
    unsigned k;
    if (!dec_modn(d, max + 1, &k)) return 0;
    if (d->len - d->pos < k) return 0;
    *out = d->p + d->pos;
    *n = k;
    d->pos += k;
    return 1;
}

/* -- lanes and their allocator ------------------------------------------------------------- */

struct lane {
    const char *name;
    bz_stream s;
    int init;      /* Init returned BZ_OK and End has not been called */
    long allocs;   /* live allocations */
    long fail_in;  /* -1: none; else this many more allocations succeed, then one fails */
    int oom_hit;   /* an injected failure happened since this lane's last Init */
    int ended;     /* d lanes: a terminal status (stream end or an error) was seen */
    int failed;    /* d lanes: BZ2_bzDecompress returned BZ_DATA_ERROR(_MAGIC) or BZ_MEM_ERROR since Init */
    size_t cursor; /* input consumed */
    unsigned char *out;
    size_t out_len;
};

static void *vm_alloc(void *opaque, int n, int m)
{
    struct lane *l = opaque;
    if (l->fail_in == 0) {
        l->fail_in = -1;
        l->oom_hit = 1;
        return NULL;
    }
    if (l->fail_in > 0) l->fail_in--;
    void *p = malloc((size_t)n * (size_t)m);
    if (p != NULL) l->allocs++;
    return p;
}

static void vm_free(void *opaque, void *p)
{
    struct lane *l = opaque;
    if (p != NULL) {
        l->allocs--;
        free(p);
    }
}

static void lane_prepare(struct lane *l)
{
    l->s.bzalloc = vm_alloc;
    l->s.bzfree = vm_free;
    l->s.opaque = l;
}

/* -- reporting ----------------------------------------------------------------------------- */

static const char *status_name(int status)
{
    switch (status) {
    case BZ_OK: return "BZ_OK";
    case BZ_RUN_OK: return "BZ_RUN_OK";
    case BZ_FLUSH_OK: return "BZ_FLUSH_OK";
    case BZ_FINISH_OK: return "BZ_FINISH_OK";
    case BZ_STREAM_END: return "BZ_STREAM_END";
    case BZ_SEQUENCE_ERROR: return "BZ_SEQUENCE_ERROR";
    case BZ_PARAM_ERROR: return "BZ_PARAM_ERROR";
    case BZ_MEM_ERROR: return "BZ_MEM_ERROR";
    case BZ_DATA_ERROR: return "BZ_DATA_ERROR";
    case BZ_DATA_ERROR_MAGIC: return "BZ_DATA_ERROR_MAGIC";
    case BZ_IO_ERROR: return "BZ_IO_ERROR";
    case BZ_UNEXPECTED_EOF: return "BZ_UNEXPECTED_EOF";
    case BZ_OUTBUFF_FULL: return "BZ_OUTBUFF_FULL";
    case BZ_CONFIG_ERROR: return "BZ_CONFIG_ERROR";
    default: return "?";
    }
}

#define TRACE_SHOWN 48 /* lines a failure prints */
#define LINE_CAP 224   /* the longest fingerprint line is about 190 characters */
/* every line of the run: one per step, then the closing c_end and d_end (VM_FORMAT.md) */
#define TRACE_LINES (MAX_STEPS + 2)
static char trace[TRACE_LINES][LINE_CAP];
static unsigned trace_n;
static int trace_all;

static void fingerprint(const char *line)
{
    snprintf(trace[trace_n++], sizeof trace[0], "%s", line);
    if (trace_all) printf("%s\n", line);
}

static void fail(const char *reason)
{
    unsigned first = trace_n > TRACE_SHOWN ? trace_n - TRACE_SHOWN : 0;
    fprintf(stderr, "stream_vm: last steps:\n");
    for (unsigned i = first; i < trace_n; i++) fprintf(stderr, "  %s\n", trace[i]);
    fprintf(stderr, "AFE-FUZZ: %s\n", reason);
    abort();
}

static uint32_t crc_table[256];

static void crc_init(void)
{
    for (uint32_t i = 0; i < 256; i++) {
        uint32_t c = i;
        for (int k = 0; k < 8; k++) c = c & 1 ? 0xEDB88320u ^ (c >> 1) : c >> 1;
        crc_table[i] = c;
    }
}

/* CRC-32 (IEEE 802.3, reflected), the fingerprint's hash32 */
static uint32_t crc32_of(const unsigned char *p, size_t n)
{
    uint32_t c = 0xFFFFFFFFu;
    for (size_t i = 0; i < n; i++) c = crc_table[(c ^ p[i]) & 0xFF] ^ (c >> 8);
    return c ^ 0xFFFFFFFFu;
}

/* -- the machine --------------------------------------------------------------------------- */

static struct vm {
    unsigned char *plain, *raw, *comp, *src, *ref;
    size_t plain_len, raw_len, comp_len, src_len, ref_len, ref_consumed;
    int ref_ret, ref_capped, ref_valid;
    struct lane c, d[2];
    int c_level, c_wf, c_flushed;
    int c_writing; /* c is initialised and has not returned BZ_STREAM_END: comp from c_comp0 on is its */
    int c_last_run; /* the last byte c consumed came in a BZ_RUN call (check_c_stream) */
    size_t c_plain0, c_comp0; /* where c's current stream started, in plain and comp */
    int lockstep;
    int d1_pending; /* since d_init, d0 found a cut-off run that d1 has not (op_d_step) */
    unsigned step;
} vm;

static size_t clamp(size_t want, size_t avail)
{
    return want == ALL || want > avail ? avail : want;
}

static void line_lane(const char *op, const struct lane *l, const char *ret, size_t in, size_t out,
                      const unsigned char *buf, size_t buf_len)
{
    char line[LINE_CAP];
    snprintf(line, sizeof line, "step=%u op=%s lane=%s ret=%s in=%zu out=%zu crc=%08x allocs=%ld", vm.step, op,
             l->name, ret, in, out, crc32_of(buf, buf_len), l->allocs);
    fingerprint(line);
}

static void line_d(const char *op, const int ret[2], const size_t in[2], const size_t out[2])
{
    char line[LINE_CAP];
    if (vm.lockstep && vm.d[0].out_len == vm.d[1].out_len && ret[0] == ret[1] && in[0] == in[1]
        && out[0] == out[1])
        snprintf(line, sizeof line, "step=%u op=%s lane=d ret=%s in=%zu out=%zu crc=%08x allocs=%ld/%ld", vm.step,
                 op, status_name(ret[0]), in[0], out[0], crc32_of(vm.d[0].out, vm.d[0].out_len), vm.d[0].allocs,
                 vm.d[1].allocs);
    else
        snprintf(line, sizeof line,
                 "step=%u op=%s lane=d ret=%s/%s in=%zu/%zu out=%zu/%zu crc=%08x/%08x allocs=%ld/%ld %s",
                 vm.step, op, status_name(ret[0]), status_name(ret[1]), in[0], in[1], out[0], out[1],
                 crc32_of(vm.d[0].out, vm.d[0].out_len), crc32_of(vm.d[1].out, vm.d[1].out_len), vm.d[0].allocs,
                 vm.d[1].allocs, vm.lockstep ? "quirk:unreported-output" : "skip:oom-path");
    fingerprint(line);
}

static void line_plain(const char *op, const char *what)
{
    char line[LINE_CAP];
    snprintf(line, sizeof line, "step=%u op=%s %s", vm.step, op, what);
    fingerprint(line);
}

static void check_end(struct lane *l, int was_init, int ret)
{
    if (was_init && ret != BZ_OK) fail("End of an initialised stream did not return BZ_OK");
    if (!was_init && ret != BZ_PARAM_ERROR) fail("End of a stream that is not initialised did not return BZ_PARAM_ERROR");
    if (l->allocs != 0) fail(l == &vm.c ? "leak: the compressor has live allocations after End"
                                        : "leak: a decompressor has live allocations after End");
}

/* Decompress src in one call (the reference for the chunking check). */
static void reference(void)
{
    bz_stream s;
    memset(&s, 0, sizeof s);
    vm.ref_len = vm.ref_consumed = 0;
    vm.ref_capped = 0;
    /* small 1: it reports every byte it writes, also in the call that fails (fast mode does not:
     * the header comment, "Corrupt data") */
    if (BZ2_bzDecompressInit(&s, 0, 1) != BZ_OK) fail("reference BZ2_bzDecompressInit failed");
    s.next_in = (char *)vm.src;
    s.avail_in = (unsigned)vm.src_len;
    int ret;
    for (;;) {
        s.next_out = (char *)vm.ref + vm.ref_len;
        s.avail_out = (unsigned)(DOUT_CAP - vm.ref_len);
        unsigned in0 = s.avail_in, out0 = s.avail_out;
        ret = BZ2_bzDecompress(&s);
        vm.ref_len += out0 - s.avail_out;
        if (ret != BZ_OK) break;
        if (vm.ref_len == DOUT_CAP) {
            vm.ref_capped = 1;
            break;
        }
        if (s.avail_in == in0 && s.avail_out == out0) break; /* needs more input: the stream is cut short */
    }
    vm.ref_ret = ret;
    vm.ref_consumed = vm.src_len - s.avail_in;
    BZ2_bzDecompressEnd(&s);
}

static void op_c_init(struct dec *dd)
{
    unsigned level, wf;
    if (!dec_modn(dd, 11, &level) || !dec_modn(dd, 256, &wf)) return;
    if (vm.c.init) {
        line_plain("c_init", "lane=c skip:reinit");
        return;
    }
    lane_prepare(&vm.c);
    vm.c.oom_hit = 0;
    int ret = BZ2_bzCompressInit(&vm.c.s, (int)level, 0, (int)wf);
    if (ret == BZ_OK) {
        vm.c.init = 1;
        vm.c_level = (int)level;
        vm.c_wf = (int)wf;
        vm.c_flushed = 0;
        vm.c_writing = 1;
        vm.c_last_run = 0;
        vm.c_plain0 = vm.c.cursor;
        vm.c_comp0 = vm.comp_len;
    } else if (vm.c.allocs != 0) {
        fail("leak: allocations left after a failed BZ2_bzCompressInit");
    }
    line_lane("c_init", &vm.c, status_name(ret), 0, 0, vm.comp, vm.comp_len);
}

static void check_c_stream(void)
{
    const unsigned char *stream = vm.comp + vm.c_comp0, *plain = vm.plain + vm.c_plain0;
    size_t slen = vm.comp_len - vm.c_comp0, plen = vm.c.cursor - vm.c_plain0;
    if (vm.c.s.total_in_lo32 != (unsigned)plen || vm.c.s.total_out_lo32 != (unsigned)slen)
        fail("compress: total_in or total_out disagrees with what was consumed or produced");
    unsigned char *back = malloc(plen + 1);
    unsigned blen = (unsigned)plen + 1;
    int r = BZ2_bzBuffToBuffDecompress((char *)back, &blen, (char *)stream, (unsigned)slen, 0, 0);
    if (r != BZ_OK || blen != plen || memcmp(back, plain, plen) != 0)
        fail("compress round trip: the finished stream does not decompress to what was consumed");
    free(back);
    if (vm.c_flushed) return;
    /* The stream depends on the chunks in one way only. A block that the input fills exactly
     * (nblock reaches nblockMAX) with the stream's last byte is closed there under BZ_RUN
     * (bzlib.c:390-393), and the run still pending goes into a block of its own at BZ_FINISH;
     * under BZ_FINISH that run is flushed into the same block, which ends the stream
     * (bzlib.c:384-388). So the reference is BZ2_bzBuffToBuffCompress (all input under
     * BZ_FINISH) when the last byte came under BZ_FINISH, else one BZ_RUN with all of it, then
     * BZ_FINISH. */
    unsigned cap = (unsigned)(plen + plen / 100 + 601), olen = cap;
    unsigned char *one = malloc(cap);
    if (!vm.c_last_run) {
        r = BZ2_bzBuffToBuffCompress((char *)one, &olen, (char *)plain, (unsigned)plen, vm.c_level, 0, vm.c_wf);
    } else {
        bz_stream rs;
        memset(&rs, 0, sizeof rs);
        r = BZ2_bzCompressInit(&rs, vm.c_level, 0, vm.c_wf);
        if (r != BZ_OK) fail("reference BZ2_bzCompressInit failed");
        rs.next_in = (char *)plain;
        rs.avail_in = (unsigned)plen;
        rs.next_out = (char *)one;
        rs.avail_out = cap;
        r = BZ2_bzCompress(&rs, BZ_RUN);
        while (r == BZ_RUN_OK || r == BZ_FINISH_OK) r = BZ2_bzCompress(&rs, BZ_FINISH);
        olen = cap - rs.avail_out;
        BZ2_bzCompressEnd(&rs);
        if (r == BZ_STREAM_END) r = BZ_OK;
    }
    if (r != BZ_OK || olen != slen || memcmp(one, stream, slen) != 0)
        fail("compress chunking: the stream differs from the one-shot compression of the same bytes");
    free(one);
}

static void op_c_step(struct dec *dd)
{
    static const int actions[4] = {BZ_RUN, BZ_FLUSH, BZ_FINISH, 99};
    static const char *names[4] = {"c_step:run", "c_step:flush", "c_step:finish", "c_step:bad"};
    unsigned a;
    size_t want_in, want_out;
    if (!dec_modn(dd, 4, &a) || !dec_size(dd, &want_in) || !dec_size(dd, &want_out)) return;
    struct lane *l = &vm.c;
    unsigned avail_in = (unsigned)clamp(want_in, vm.plain_len - l->cursor);
    unsigned avail_out = (unsigned)clamp(want_out, COMP_CAP - vm.comp_len);
    l->s.next_in = (char *)vm.plain + l->cursor;
    l->s.avail_in = avail_in;
    l->s.next_out = (char *)vm.comp + vm.comp_len;
    l->s.avail_out = avail_out;
    int ret = BZ2_bzCompress(&l->s, actions[a]);
    size_t in = avail_in - l->s.avail_in, out = avail_out - l->s.avail_out;
    if (l->init) {
        l->cursor += in;
        vm.comp_len += out;
        if (in) vm.c_last_run = actions[a] == BZ_RUN;
    } else if (in || out) {
        fail("compress: a stream that is not initialised consumed or produced bytes");
    }
    if (actions[a] == BZ_FLUSH && ret != BZ_PARAM_ERROR && ret != BZ_SEQUENCE_ERROR) vm.c_flushed = 1;
    line_lane(names[a], l, status_name(ret), in, out, vm.comp, vm.comp_len);
    if (ret == BZ_STREAM_END && l->init) {
        vm.c_writing = 0;
        if (!l->oom_hit) check_c_stream();
    }
}

static void op_c_end(void)
{
    int was = vm.c.init;
    int ret = BZ2_bzCompressEnd(&vm.c.s);
    vm.c.init = 0;
    vm.c_writing = 0;
    line_lane("c_end", &vm.c, status_name(ret), 0, 0, vm.comp, vm.comp_len);
    check_end(&vm.c, was, ret);
}

static void op_d_init(struct dec *dd)
{
    unsigned which;
    if (!dec_modn(dd, 2, &which)) return;
    if (vm.d[0].init || vm.d[1].init) {
        line_plain("d_init", "lane=d skip:reinit");
        return;
    }
    const unsigned char *from = which == 0 ? vm.comp : vm.raw;
    size_t len = which == 0 ? vm.comp_len : vm.raw_len;
    /* the reference depends on src alone: computed again only when src changes */
    if (!vm.ref_valid || len != vm.src_len || memcmp(vm.src, from, len) != 0) {
        vm.src_len = len;
        memcpy(vm.src, from, len);
        reference();
        vm.ref_valid = 1;
    }
    int ret[2];
    size_t zero[2] = {0, 0};
    for (int k = 0; k < 2; k++) {
        struct lane *l = &vm.d[k];
        lane_prepare(l);
        l->oom_hit = 0;
        l->ended = 0;
        l->cursor = 0;
        l->out_len = 0;
        l->failed = 0;
        ret[k] = BZ2_bzDecompressInit(&l->s, 0, k);
        if (ret[k] == BZ_OK)
            l->init = 1;
        else if (l->allocs != 0)
            fail("leak: allocations left after a failed BZ2_bzDecompressInit");
    }
    vm.lockstep = !vm.d[0].oom_hit && !vm.d[1].oom_hit;
    vm.d1_pending = 0;
    line_d(which == 0 ? "d_init:comp" : "d_init:raw", ret, zero, zero);
    if (vm.lockstep && ret[0] != ret[1]) fail("lockstep small=0/1: Init statuses differ");
}

static void check_d_chunking(struct lane *l, int ret, size_t before)
{
    if (l->oom_hit || !l->init) return;
    if (vm.ref_capped) {
        if (l->out_len <= vm.ref_len && memcmp(l->out + before, vm.ref + before, l->out_len - before) != 0)
            fail("decompress chunking: the output is not a prefix of the one-shot output");
        return;
    }
    if (l->out_len > vm.ref_len || memcmp(l->out + before, vm.ref + before, l->out_len - before) != 0)
        fail("decompress chunking: the output is not a prefix of the one-shot output");
    if (l->ended) return; /* calls after the end: lockstep only */
    if (ret == BZ_STREAM_END || ret < 0) {
        l->ended = 1;
        if (ret != vm.ref_ret) fail("decompress chunking: the stream ends or fails differently from one-shot");
        /* the reference is small mode's; fast mode reports less of it on a data error */
        if (l->out_len != vm.ref_len && !(ret == BZ_DATA_ERROR && l == &vm.d[0]))
            fail("decompress chunking: at the end the output differs from one-shot");
        if (ret == BZ_STREAM_END && l->cursor != vm.ref_consumed)
            fail("decompress chunking: at the end the consumed count differs from one-shot");
    }
}

static void op_d_step(struct dec *dd)
{
    size_t want_in, want_out;
    if (!dec_size(dd, &want_in) || !dec_size(dd, &want_out)) return;
    int ret[2], skipped = 0;
    size_t in[2], out[2], before[2];
    for (int k = 0; k < 2; k++) {
        struct lane *l = &vm.d[k];
        before[k] = l->out_len;
        if (l->failed) { /* skip:after-error (the header comment) */
            ret[k] = l->failed;
            in[k] = out[k] = 0;
            skipped = 1;
            continue;
        }
        unsigned avail_in = (unsigned)clamp(want_in, vm.src_len - l->cursor);
        unsigned avail_out = (unsigned)clamp(want_out, DOUT_CAP - l->out_len);
        l->s.next_in = (char *)vm.src + l->cursor;
        l->s.avail_in = avail_in;
        l->s.next_out = (char *)l->out + l->out_len;
        l->s.avail_out = avail_out;
        ret[k] = BZ2_bzDecompress(&l->s);
        if (ret[k] == BZ_MEM_ERROR || ret[k] == BZ_DATA_ERROR || ret[k] == BZ_DATA_ERROR_MAGIC) l->failed = ret[k];
        in[k] = avail_in - l->s.avail_in;
        out[k] = avail_out - l->s.avail_out;
        if (!l->init && (in[k] || out[k])) fail("decompress: a stream that is not initialised consumed or produced bytes");
        l->cursor += in[k];
        l->out_len += out[k];
    }
    if (vm.d[0].oom_hit || vm.d[1].oom_hit) vm.lockstep = 0;
    line_d(skipped ? "d_step:skip:after-error" : "d_step", ret, in, out);
    if (vm.lockstep) {
        /* fast mode finds a run cut off by the end of its block in the call that writes the run's
           last byte, even with no room left; small mode tests the room first and finds it in the
           next call that has some (bzlib.c:633-634 against 715, 730-731, 764, 779-780): there
           fast mode says BZ_DATA_ERROR where small mode says BZ_OK. Both lanes really ran. Until
           small mode gets room it keeps saying BZ_OK, consuming and producing nothing (bzlib.c:764,
           838), while fast mode is skipped with its BZ_DATA_ERROR. A d_end in that time ends small
           mode before it has found it: from then on it says BZ_PARAM_ERROR (bzlib.c:814, 875),
           until a d_init clears fast mode's error. */
        int early = ret[0] == BZ_DATA_ERROR && ret[1] == BZ_OK && !skipped;
        int pending = vm.d1_pending && ret[0] == BZ_DATA_ERROR && vm.d[0].failed && !vm.d[1].failed
                      && ret[1] == (vm.d[1].init ? BZ_OK : BZ_PARAM_ERROR) && in[1] == 0
                      && out[1] == 0;
        if (ret[0] != ret[1] && !early && !pending) fail("lockstep small=0/1: statuses differ");
        if (early) vm.d1_pending = 1;
        else if (!pending) vm.d1_pending = 0;
        if (in[0] != in[1]) fail("lockstep small=0/1: consumed counts differ");
        /* fast mode does not report what it wrote in the call that finds the data corrupt */
        if (ret[0] == BZ_DATA_ERROR && !skipped ? out[0] > out[1] : out[0] != out[1])
            fail("lockstep small=0/1: produced counts differ");
        if (memcmp(vm.d[0].out + before[0], vm.d[1].out + before[1], out[0]) != 0)
            fail("lockstep small=0/1: output bytes differ");
    }
    for (int k = 0; k < 2; k++) check_d_chunking(&vm.d[k], ret[k], before[k]);
}

static void op_d_end(void)
{
    int ret[2], was[2];
    size_t zero[2] = {0, 0};
    for (int k = 0; k < 2; k++) {
        was[k] = vm.d[k].init;
        ret[k] = BZ2_bzDecompressEnd(&vm.d[k].s);
        vm.d[k].init = 0;
    }
    line_d("d_end", ret, zero, zero);
    for (int k = 0; k < 2; k++) check_end(&vm.d[k], was[k], ret[k]);
}

static size_t append(unsigned char *buf, size_t *len, size_t cap, const uint8_t *p, size_t n)
{
    if (n > cap - *len) n = cap - *len;
    memcpy(buf + *len, p, n);
    *len += n;
    return n;
}

static void run(struct dec *dd)
{
    for (vm.step = 0; vm.step < MAX_STEPS; vm.step++) {
        unsigned op;
        if (!dec_modn(dd, (unsigned)dd->nops, &op)) break;
        char what[96];
        const uint8_t *bytes;
        size_t n;
        unsigned u, v, w;
        switch (op) {
        case 0: /* plain_bytes */
            if (!dec_slice(dd, 255, &bytes, &n)) return;
            n = append(vm.plain, &vm.plain_len, PLAIN_CAP, bytes, n);
            snprintf(what, sizeof what, "len=%zu total=%zu", n, vm.plain_len);
            line_plain("plain_bytes", what);
            break;
        case 1: { /* plain_run */
            size_t len;
            if (!dec_u8(dd, &u) || !dec_size(dd, &len)) return;
            if (len == ALL) len = 300; /* a run over the 255 of one RLE1 group */
            len = clamp(len, PLAIN_CAP - vm.plain_len);
            memset(vm.plain + vm.plain_len, (int)u, len);
            vm.plain_len += len;
            snprintf(what, sizeof what, "byte=%02x len=%zu total=%zu", u, len, vm.plain_len);
            line_plain("plain_run", what);
            break;
        }
        case 2: op_c_init(dd); break;
        case 3: op_c_step(dd); break;
        case 4: op_c_end(); break;
        case 5: op_d_init(dd); break;
        case 6: op_d_step(dd); break;
        case 7: op_d_end(); break;
        case 8: /* raw_bytes */
            if (!dec_slice(dd, 255, &bytes, &n)) return;
            n = append(vm.raw, &vm.raw_len, RAW_CAP, bytes, n);
            snprintf(what, sizeof what, "len=%zu total=%zu", n, vm.raw_len);
            line_plain("raw_bytes", what);
            break;
        case 9: { /* flip: target, position (u16, little-endian), xor */
            if (!dec_modn(dd, 2, &u) || !dec_u8(dd, &v) || !dec_u8(dd, &w)) return;
            unsigned x;
            if (!dec_u8(dd, &x)) return;
            unsigned char *buf = u == 0 ? vm.comp : vm.raw;
            /* not the stream c is writing: that would test the VM, not the library */
            size_t len = u == 0 ? (vm.c_writing ? vm.c_comp0 : vm.comp_len) : vm.raw_len;
            if (len == 0) {
                line_plain("flip", "skip:empty");
                break;
            }
            size_t pos = ((size_t)v | (size_t)w << 8) % len;
            buf[pos] ^= (unsigned char)x;
            snprintf(what, sizeof what, "target=%s pos=%zu xor=%02x", u == 0 ? "comp" : "raw", pos, x);
            line_plain("flip", what);
            break;
        }
        case 10: { /* oom: lane, n */
            static struct lane *const lanes[3] = {&vm.c, &vm.d[0], &vm.d[1]};
            if (!dec_modn(dd, 3, &u) || !dec_modn(dd, 8, &v)) return;
            lanes[u]->fail_in = (long)v;
            snprintf(what, sizeof what, "lane=%s n=%u", lanes[u]->name, v);
            line_plain("oom", what);
            break;
        }
        case 11: { /* plain_noise: seed, mask, size; x = seed, then x = x * 1103515245 + 12345 (mod 2^32)
                    * for each byte, which is (x >> 24) & mask */
            size_t len;
            if (!dec_u8(dd, &u) || !dec_u8(dd, &v) || !dec_size(dd, &len)) return;
            if (len == ALL) len = 150000; /* past a level-1 block */
            len = clamp(len, PLAIN_CAP - vm.plain_len);
            uint32_t x = u;
            for (size_t i = 0; i < len; i++) {
                x = x * 1103515245u + 12345u;
                vm.plain[vm.plain_len + i] = (unsigned char)((x >> 24) & v);
            }
            vm.plain_len += len;
            snprintf(what, sizeof what, "seed=%02x mask=%02x len=%zu total=%zu", u, v, len, vm.plain_len);
            line_plain("plain_noise", what);
            break;
        }
        default: /* an operation of a later version: no operands, nothing happens */
            line_plain("unknown", "skip:unknown-op");
            break;
        }
    }
}

static void reset(void)
{
    vm.plain_len = vm.raw_len = vm.comp_len = vm.src_len = vm.ref_len = 0;
    vm.ref_valid = 0;
    vm.lockstep = 1;
    vm.c_level = vm.c_wf = vm.c_flushed = vm.c_writing = vm.c_last_run = 0;
    vm.c_plain0 = vm.c_comp0 = 0;
    struct lane *lanes[3] = {&vm.c, &vm.d[0], &vm.d[1]};
    static const char *names[3] = {"c", "d0", "d1"};
    for (int k = 0; k < 3; k++) {
        unsigned char *out = lanes[k]->out;
        memset(lanes[k], 0, sizeof *lanes[k]);
        lanes[k]->out = out;
        lanes[k]->name = names[k];
        lanes[k]->fail_in = -1;
    }
    trace_n = 0;
}

#ifdef STREAM_VM_ORACLE
/* -- the oracle's trace ---------------------------------------------------------------------- */

/* The value of the token's name in `op=<name>`, or the whole line's when it has none: the
 * operation's name, copied to out. */
static void op_name(const char *line, char *out, size_t cap)
{
    const char *p = strstr(line, " op=");
    size_t n = 0;
    if (p != NULL)
        for (p += 4; *p && *p != ' ' && n + 1 < cap; p++) out[n++] = *p;
    out[n] = 0;
}

/* The field of the first space-separated token that differs between two lines: the name before
 * its `=` if it is one of the five the fingerprint reports, else "line". */
static const char *first_field(const char *a, const char *b)
{
    for (;;) {
        const char *ea = strchr(a, ' '), *eb = strchr(b, ' ');
        size_t la = ea ? (size_t)(ea - a) : strlen(a), lb = eb ? (size_t)(eb - b) : strlen(b);
        if (la != lb || memcmp(a, b, la) != 0) {
            static const char *const fields[] = {"ret", "in", "out", "crc", "allocs"};
            for (size_t k = 0; k < sizeof fields / sizeof *fields; k++) {
                size_t fl = strlen(fields[k]);
                if (la > fl && a[fl] == '=' && memcmp(a, fields[k], fl) == 0) return fields[k];
            }
            return "line";
        }
        if (!ea || !eb) return "line";
        a = ea + 1;
        b = eb + 1;
    }
}

static void differs(const char *mine, const char *theirs, const char *field)
{
    char op[LINE_CAP], reason[LINE_CAP + 64];
    op_name(mine[0] ? mine : theirs, op, sizeof op);
    fprintf(stderr, "stream_vm: libbz2: %s\n", mine[0] ? mine : "(no line)");
    fprintf(stderr, "stream_vm: oracle: %s\n", theirs[0] ? theirs : "(no line)");
    snprintf(reason, sizeof reason, "stream VM: %s differs from the oracle (%s)", op, field);
    fail(reason);
}

extern void __lsan_disable(void) __attribute__((weak));
extern void __lsan_enable(void) __attribute__((weak));

/* The program, run by the oracle: its lines are this run's, or the first difference aborts. */
static void compare_with_oracle(const uint8_t *data, size_t size)
{
    bzip2_oracle_result r = {0};
    /* The Lean runtime leaves a 16-byte GMP number allocated for the rest of the process on
     * runs that compress or decompress successfully (seen with LeakSanitizer; not libbz2's):
     * the leak check is for libbz2, so it does not look at the oracle's call. bzip2_oracle.c
     * hides the same kind of object in its initialisation. */
    if (__lsan_disable != NULL) __lsan_disable();
    int status = bzip2_oracle_stream_vm(data, size, &r);
    if (__lsan_enable != NULL) __lsan_enable();
    if (status != BZ_OK) fail("stream VM: the oracle call failed");
    const char *p = (const char *)r.data, *end = p + r.size;
    unsigned k = 0;
    while (p < end || k < trace_n) {
        char theirs[LINE_CAP] = "";
        if (p < end) {
            const char *nl = memchr(p, '\n', (size_t)(end - p));
            size_t n = nl ? (size_t)(nl - p) : (size_t)(end - p);
            if (n >= sizeof theirs) n = sizeof theirs - 1;
            memcpy(theirs, p, n);
            theirs[n] = 0;
            p = nl ? nl + 1 : end;
        }
        const char *mine = k < trace_n ? trace[k] : "";
        if (!mine[0] || !theirs[0] || strcmp(mine, theirs) != 0)
            differs(mine, theirs, mine[0] && theirs[0] ? first_field(mine, theirs) : "line");
        k++;
    }
    bzip2_oracle_result_free(&r);
}
#endif

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    crc_init();
    vm.plain = malloc(PLAIN_CAP);
    vm.raw = malloc(RAW_CAP);
    vm.comp = malloc(COMP_CAP);
    vm.src = malloc(COMP_CAP);
    vm.ref = malloc(DOUT_CAP);
    vm.d[0].out = malloc(DOUT_CAP);
    vm.d[1].out = malloc(DOUT_CAP);
    if (!vm.plain || !vm.raw || !vm.comp || !vm.src || !vm.ref || !vm.d[0].out || !vm.d[1].out) {
        fprintf(stderr, "stream_vm: initialisation failed\n");
        abort();
    }
#ifdef STREAM_VM_ORACLE
    if (bzip2_oracle_init() != BZ_OK) {
        fprintf(stderr, "stream_vm: the oracle did not initialise\n");
        abort();
    }
#endif
    const char *t = getenv("AFE_VM_TRACE");
    trace_all = t != NULL && *t && strcmp(t, "0") != 0;
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    struct dec d;
    reset();
    if (dec_init(&d, data, size)) run(&d);
    /* the program is over: end what is still open, with the same checks */
    vm.step = MAX_STEPS;
    if (vm.c.init) op_c_end();
    if (vm.d[0].init || vm.d[1].init) op_d_end();
    if (vm.c.allocs || vm.d[0].allocs || vm.d[1].allocs) fail("leak: allocations left at the end of the program");
#ifdef STREAM_VM_ORACLE
    compare_with_oracle(data, size);
#endif
    return 0;
}
