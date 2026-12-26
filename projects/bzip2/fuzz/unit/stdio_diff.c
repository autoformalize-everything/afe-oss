/* stdio_diff: libbz2's stdio layer (bzlib.c:915-1241, bzlib.c:1463-1569) against
   Bzip2.Oracle.Stdio.

   The input is a program of calls. This harness makes them on libbz2 and notes, after each, all
   that a caller can see. It then hands the calls it made to Bzip2.Ffi.Unit.Stdio.run, which
   makes them on the oracle and builds the same trace, and aborts at the first field in which the
   two traces differ. After each call: the return value, *bzerror, the number and string of
   BZ2_bzerror on the handle, whether there is a handle, the bytes delivered (BZ2_bzRead,
   BZ2_bzread, BZ2_bzReadGetUnused, the caller's own fread), the byte counters of
   BZ2_bzWriteClose and BZ2_bzWriteClose64, the live allocations, and for each of the three files
   (what fopen returns, stdin, stdout) the position, the error indicator, whether it is closed and
   the bytes written since the last call. The program ends by closing the handle and reading what
   is left of each file that can be read.

   The FILE
   --------
   bzlib.c is included from build/upstream/ with fread, fwrite, fgetc, ungetc, ferror, fflush,
   fopen, fdopen, fclose, stdin and stdout replaced, and malloc and free too (to count the live
   allocations and fail one). Bit 0 of the first byte chooses what the replacements do:

   model   they are a FILE of this harness with the behaviour the oracle's module doc states
           ("The model of I/O"): a test of the library's logic.
   cookie  they call the C library's own functions on unbuffered fopencookie streams, with the
           failures injected in the cookie's read and write functions: a test of the oracle's
           model of stdio. Some things cannot be had from such a stream. An unbuffered fflush
           calls nothing, so it never fails here: an entry of the script that the oracle's fflush
           would take is given to it as a success. A write that fails after taking every byte is
           reported to the C library as one byte short (the library looks at the count and the
           error indicator only). The position cannot be asked for, so it is compared only
           through the bytes left in the file at the end. A call that would use one stream in
           both directions is not made (C11 7.21.5.3p7 wants a positioning call between).

   Calls outside the model
   -----------------------
   The preconditions of the functions, from the oracle's header ("What C leaves undefined,
   outside the model"). Such calls are not made:

     - BZ2_bzread and BZ2_bzerror read through the handle (bzlib.c:1484, bzlib.c:1564): not
       called without one.
     - A closed handle is freed memory: NULL is passed instead.
     - A buffer holds at least the length passed with it, which BZ2_bzWrite hands to the
       compressor (bzlib.c:984-985), BZ2_bzRead to the decompressor (bzlib.c:1184-1185) and
       BZ2_bzReadOpen copies from (bzlib.c:1127-1131).
     - BZ2_bzRead calls BZ2_bzDecompress whatever it answered before (bzlib.c:1202). After
       BZ_DATA_ERROR, BZ_DATA_ERROR_MAGIC or BZ_MEM_ERROR that can be undefined behaviour or a
       leak (docs/upstream-bugs/stream-vm-call-after-error.md): no further read on such a handle.

   There is one handle at a time (two users of one FILE are not modelled), so an open call with
   a file and the caller's own fread are made only when there is none. The mode BZ2_bzopen passes
   to fopen is not compared: the model has no such argument.

   Input
   -----
   Every number is read from the input in order; past its end every byte is 0.

     u8 mode       bit 0: cookie; bits 1-2: how the handle is closed at the end
     u8 alloc      below 24: that many allocations succeed and the next fails
     u8 rfail, u16 where
                   rfail odd: reading the input fails at offset where % (size + 2)
     u8 n          n % 6 entries of the script of the output calls, each a u8, odd for a
                   failure, then for a failure a u16: the bytes fwrite still takes
     u8 n          n % 4 segments of the input file, each a u8 kind % 4:
                     0, 2  content      as below
                     1     u8 level, content: the content compressed by libbz2
                     3     u8 v, u16 at: v = 0 cuts bytes off the end (at % 16 + 1 of them for
                           at < 32768), else byte at is changed by v
                   content is u8 type % 4: 0 literal (u8 length), 1 pseudo-random (u8 seed, u16
                   length), 2 one byte repeated (u8, u16), 3 a short period (u8, bytes, u16);
                   a u16 length above 8000 counts % 301
     calls         while input is left, at most 24: u8 op, then the arguments `call` reads

   Disagreements print the call and both values, then one line
   `AFE-FUZZ: stdio: <model|cookie> FILE: <function>: <field> differs`. */

#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>

#include "unit.h"

/* The oracle side (Bzip2.Ffi.Unit.Stdio). */
extern lean_object *initialize_bzip2_Bzip2_Ffi_Unit_Stdio(uint8_t builtin);
extern lean_object *bzip2_unit_lean_stdio_run(lean_object *setup, lean_object *calls,
                                              lean_object *blob, lean_object *data,
                                              lean_object *scripts);

#define ABSENT 0xFFFFFFFFu    /* a NULL buffer, no failure */
#define NO_CODE 99            /* *bzerror, *errnum: nothing stored */
#define UNTOUCHED 0xA5A5A5A5u /* an output argument the call left alone */
#define MAX_CALLS 24
#define MAX_SCRIPT 5
#define MAX_FILES 64 /* stdin, stdout and at most one new file per call */
#define MAX_DATA 65536

enum op {
    READ_OPEN, WRITE_OPEN, READ, WRITE, GET_UNUSED, READ_CLOSE, WRITE_CLOSE64, WRITE_CLOSE,
    BZOPEN, BZDOPEN, BZREAD, BZWRITE, BZFLUSH, BZCLOSE, CALLER_READ, DRAIN
};

static const char *const op_name[] = {
    "BZ2_bzReadOpen", "BZ2_bzWriteOpen", "BZ2_bzRead", "BZ2_bzWrite", "BZ2_bzReadGetUnused",
    "BZ2_bzReadClose", "BZ2_bzWriteClose64", "BZ2_bzWriteClose", "BZ2_bzopen", "BZ2_bzdopen",
    "BZ2_bzread", "BZ2_bzwrite", "BZ2_bzflush", "BZ2_bzclose", "caller fread",
    "rest of the file"
};

enum field {
    F_OP, F_BZERROR, F_RET, F_DATA, F_HANDLE, F_ERRNUM, F_ERRSTR, F_COUNTS, F_ALLOC, F_POS,
    F_ERROR, F_CLOSED, F_WRITTEN, F_BYTES
};

static const char *const field_name[] = {
    "function", "bzerror", "return value", "bytes delivered", "handle", "BZ2_bzerror number",
    "BZ2_bzerror string", "byte counters", "live allocations", "file position",
    "error indicator", "closed flag", "number of bytes written", "bytes written"
};

/*---------------------------------------------------*/
/* Growing byte buffers. */

typedef struct { uint8_t *p; size_t n, cap; } buf_t;

static void put(buf_t *b, const void *bytes, size_t n)
{
    if (n > b->cap - b->n) {
        size_t cap = 2 * b->cap + n + 64;
        b->p = realloc(b->p, cap);
        if (b->p == NULL)
            unit_fail("stdio: harness out of memory");
        b->cap = cap;
    }
    if (n != 0)
        memcpy(b->p + b->n, bytes, n);
    b->n += n;
}

static void put_u8(buf_t *b, uint8_t v) { put(b, &v, 1); }

static void put_u32(buf_t *b, uint32_t v)
{
    uint8_t p[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)};
    put(b, p, 4);
}

static void field(buf_t *b, enum field tag, const void *bytes, size_t n)
{
    put_u8(b, (uint8_t)tag);
    put_u32(b, (uint32_t)n);
    put(b, bytes, n);
}

static void field_u32(buf_t *b, enum field tag, uint32_t v)
{
    put_u8(b, (uint8_t)tag);
    put_u32(b, 4);
    put_u32(b, v);
}

/*---------------------------------------------------*/
/* The files. */

typedef struct {
    size_t pos;      /* bytes taken from the input */
    size_t next;     /* entries of the script used */
    int error, closed;
    char dir;        /* cookie: 'r' or 'w' once the stream exists, else 0 */
    int script;      /* the index of its script in `given` */
    buf_t written;
    size_t reported; /* how much of `written` is in the trace */
    FILE *stream;    /* cookie: the C library's stream */
} file_t;

static file_t files[3]; /* what fopen returns, stdin, stdout */
static int real;        /* cookie mode */
static uint8_t *data;   /* the input file, also stdin's */
static size_t data_size;
static uint32_t fail_at;            /* ABSENT: reading never fails */
static uint32_t script[MAX_SCRIPT]; /* 0 a success, k + 1 a failure that takes k bytes */
static size_t script_len;
static buf_t given[MAX_FILES]; /* the oracle's scripts, one per file, as words */
static int n_given;
static int write_calls; /* cookie writes during one fwrite */

static void new_file(int slot)
{
    file_t *f = &files[slot];
    if (f->stream != NULL && !f->closed)
        fclose(f->stream);
    free(f->written.p);
    memset(f, 0, sizeof *f);
    if (n_given == MAX_FILES)
        unit_fail("stdio: harness has too many files");
    f->script = n_given++;
    given[f->script].n = 0;
    if (!real)
        for (size_t i = 0; i < script_len; i++)
            put_u32(&given[f->script], script[i]);
}

/* The offset at which reading `f` stops, and whether it stops with an error. stdout has no
   input. */
static size_t read_limit(const file_t *f, int *fails)
{
    size_t size = f == &files[2] ? 0 : data_size;
    *fails = f != &files[2] && fail_at != ABSENT && fail_at <= size;
    return *fails ? fail_at : size;
}

/* What the next output call of `f` does, taken from the script. */
static uint32_t next_outcome(file_t *f)
{
    if (f->next >= script_len)
        return 0;
    uint32_t o = script[f->next++];
    if (real)
        put_u32(&given[f->script], o);
    return o;
}

static ssize_t cookie_read(void *cookie, char *buf, size_t n)
{
    file_t *f = cookie;
    int fails;
    size_t limit = read_limit(f, &fails);
    if (f->pos >= limit) {
        if (!fails)
            return 0;
        errno = EIO;
        return -1;
    }
    if (n > limit - f->pos)
        n = limit - f->pos;
    memcpy(buf, data + f->pos, n);
    f->pos += n;
    return (ssize_t)n;
}

static ssize_t cookie_write(void *cookie, const char *buf, size_t n)
{
    file_t *f = cookie;
    if (write_calls++ != 0)
        unit_fail("stdio: harness: one fwrite wrote twice to the cookie");
    uint32_t o = next_outcome(f);
    if (o == 0) {
        put(&f->written, buf, n);
        return (ssize_t)n;
    }
    size_t taken = o - 1 < n ? o - 1 : n;
    put(&f->written, buf, taken);
    return (ssize_t)(taken == n ? n - 1 : taken);
}

/* Cookie mode: makes the stream of `f` if it has none; 0 if it has one of the other direction. */
static int direction(file_t *f, char dir)
{
    if (!real)
        return 1;
    if (f->stream == NULL) {
        cookie_io_functions_t io = {cookie_read, cookie_write, NULL, NULL};
        f->stream = fopencookie(f, dir == 'r' ? "r" : "w", io);
        if (f->stream == NULL || setvbuf(f->stream, NULL, _IONBF, 0) != 0)
            unit_fail("stdio: harness: fopencookie failed");
        f->dir = dir;
    }
    return f->dir == dir;
}

/* The FILE* the library sees for slot `slot`. */
static FILE *file_of(int slot)
{
    return real ? files[slot].stream : (FILE *)&files[slot];
}

/* The open file behind `stream`; the library must not use a closed one. */
static file_t *file_behind(FILE *stream)
{
    for (int i = 0; i < 3; i++)
        if (stream != NULL && file_of(i) == stream) {
            if (files[i].closed)
                unit_fail("stdio: the library used a closed FILE");
            return &files[i];
        }
    unit_fail("stdio: the library used a FILE it was not given");
    return NULL;
}

/*---------------------------------------------------*/
/* What replaces the C library in bzlib.c. */

static int fail_alloc; /* allocations that succeed before one fails; -1: none fails */
static int live;       /* allocations made and not freed */
static void *handle;   /* the open handle */
static int handle_freed;

static void *h_malloc(size_t n)
{
    if (fail_alloc == 0) {
        fail_alloc = -1;
        return NULL;
    }
    if (fail_alloc > 0)
        fail_alloc--;
    void *p = malloc(n);
    if (p == NULL)
        unit_fail("stdio: harness out of memory");
    live++;
    return p;
}

static void h_free(void *p)
{
    if (p == NULL)
        return;
    live--;
    if (p == handle)
        handle_freed = 1;
    free(p);
}

static size_t h_fread(void *ptr, size_t size, size_t n, FILE *stream)
{
    file_t *f = file_behind(stream);
    if (size != 1)
        unit_fail("stdio: harness: fread of an element size other than 1");
    if (real)
        return fread(ptr, size, n, stream);
    int fails;
    size_t limit = read_limit(f, &fails);
    size_t take = f->pos < limit ? limit - f->pos : 0;
    if (take > n)
        take = n;
    if (take != 0)
        memcpy(ptr, data + f->pos, take);
    f->pos += take;
    if (take < n && fails)
        f->error = 1;
    return take;
}

static size_t h_fwrite(const void *ptr, size_t size, size_t n, FILE *stream)
{
    file_t *f = file_behind(stream);
    if (size != 1)
        unit_fail("stdio: harness: fwrite of an element size other than 1");
    if (real) {
        write_calls = 0;
        return fwrite(ptr, size, n, stream);
    }
    if (n == 0)
        return 0;
    uint32_t o = next_outcome(f);
    if (o == 0) {
        put(&f->written, ptr, n);
        return n;
    }
    size_t taken = o - 1 < n ? o - 1 : n;
    put(&f->written, ptr, taken);
    f->error = 1;
    return taken;
}

static int h_fgetc(FILE *stream)
{
    file_t *f = file_behind(stream);
    if (real)
        return fgetc(stream);
    int fails;
    size_t limit = read_limit(f, &fails);
    if (f->pos < limit)
        return data[f->pos++];
    if (fails)
        f->error = 1;
    return EOF;
}

static int h_ungetc(int c, FILE *stream)
{
    file_t *f = file_behind(stream);
    if (real)
        return ungetc(c, stream);
    if (c == EOF || f->pos == 0 || data[f->pos - 1] != (uint8_t)c)
        unit_fail("stdio: the library pushed back a byte it did not read");
    f->pos--;
    return c;
}

static int h_ferror(FILE *stream)
{
    file_t *f = file_behind(stream);
    return real ? ferror(stream) : f->error;
}

static int h_fflush(FILE *stream)
{
    file_t *f = file_behind(stream);
    if (real) {
        /* the oracle's fflush takes an entry of its script: give it a success */
        if (f->next < script_len)
            put_u32(&given[f->script], 0);
        return fflush(stream);
    }
    if (next_outcome(f) != 0) {
        f->error = 1;
        return EOF;
    }
    return 0;
}

static int h_fclose(FILE *stream)
{
    file_t *f = file_behind(stream);
    if (f != &files[0])
        unit_fail("stdio: the library closed stdin or stdout");
    if (real) {
        f->error = ferror(stream) != 0;
        fclose(stream);
    }
    f->closed = 1;
    return 0;
}

static int open_fails; /* fopen and fdopen return NULL */
#define FD 7           /* the descriptor given to BZ2_bzdopen */

static FILE *open_new(const char *mode)
{
    if (open_fails)
        return NULL;
    new_file(0);
    direction(&files[0], mode[0] == 'w' ? 'w' : 'r');
    return file_of(0);
}

static FILE *h_fopen(const char *path, const char *mode)
{
    if (strcmp(path, "f") != 0)
        unit_fail("stdio: the library opened another path");
    return open_new(mode);
}

static FILE *h_fdopen(int fd, const char *mode)
{
    if (fd != FD)
        unit_fail("stdio: the library opened another descriptor");
    return open_new(mode);
}

#undef stdin
#undef stdout
#define stdin file_of(1)
#define stdout file_of(2)
#define fread h_fread
#define fwrite h_fwrite
#define fgetc h_fgetc
#define ungetc h_ungetc
#define ferror h_ferror
#define fflush h_fflush
#define fopen h_fopen
#define fdopen h_fdopen
#define fclose h_fclose
#define malloc h_malloc
#define free h_free
#include "bzlib.c"
#undef stdin
#undef stdout
#undef fread
#undef fwrite
#undef fgetc
#undef ungetc
#undef ferror
#undef fflush
#undef fopen
#undef fdopen
#undef fclose
#undef malloc
#undef free

/*---------------------------------------------------*/
/* The input. */

typedef struct { const uint8_t *p; size_t n; } input_t;

static uint32_t u8(input_t *in)
{
    if (in->n == 0)
        return 0;
    in->n--;
    return *in->p++;
}

static uint32_t u16(input_t *in)
{
    uint32_t low = u8(in);
    return low | u8(in) << 8;
}

/* Appends `n` pseudo-random bytes. */
static void put_random(buf_t *b, uint32_t seed, size_t n)
{
    uint32_t x = seed * 2654435761u + 1;
    for (size_t i = 0; i < n; i++) {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        put_u8(b, (uint8_t)(x >> 24));
    }
}

/* A length of content: up to 8000 as written, and small for the larger words, so that most
   programs are quick. */
static uint32_t content_length(input_t *in)
{
    uint32_t n = u16(in);
    return n <= 8000 ? n : n % 301;
}

static void content(input_t *in, buf_t *out)
{
    switch (u8(in) % 4) {
    case 0:
        for (uint32_t n = u8(in); n > 0 && in->n > 0; n--)
            put_u8(out, (uint8_t)u8(in));
        break;
    case 1: {
        uint32_t seed = u8(in);
        put_random(out, seed, content_length(in));
        break;
    }
    case 2: {
        uint8_t byte = (uint8_t)u8(in);
        for (uint32_t n = content_length(in); n > 0; n--)
            put_u8(out, byte);
        break;
    }
    default: {
        uint8_t period[8];
        uint32_t k = u8(in) % 7 + 1;
        for (uint32_t i = 0; i < k; i++)
            period[i] = (uint8_t)u8(in);
        uint32_t n = content_length(in);
        for (uint32_t i = 0; i < n; i++)
            put_u8(out, period[i % k]);
        break;
    }
    }
}

/* The input file: segments, some of them compressed streams, so that reading finds whole,
   concatenated, cut short and damaged ones. */
static void input_file(input_t *in, buf_t *file)
{
    static buf_t plain;
    static char *packed;
    static unsigned int packed_cap;

    file->n = 0;
    for (uint32_t segments = u8(in) % 4; segments > 0; segments--) {
        uint32_t kind = u8(in) % 4;
        if (kind == 1) {
            uint32_t v = u8(in);
            int level = v < 192 ? 1 : (int)(v % 9) + 1;
            plain.n = 0;
            content(in, &plain);
            unsigned int size = (unsigned int)(plain.n + plain.n / 100 + 700);
            if (size > packed_cap) {
                packed = realloc(packed, size);
                packed_cap = size;
                if (packed == NULL)
                    unit_fail("stdio: harness out of memory");
            }
            put_u8(&plain, 0); /* so that the source is not NULL */
            if (BZ2_bzBuffToBuffCompress(packed, &size, (char *)plain.p,
                                         (unsigned int)(plain.n - 1), level, 0, 0) != BZ_OK)
                unit_fail("stdio: harness could not compress");
            put(file, packed, size);
        } else if (kind == 3) {
            uint32_t v = u8(in);
            uint32_t at = u16(in);
            if (file->n == 0)
                continue;
            /* Half the cuts are short: they end a stream inside its trailer, where a block can
               be read whole but the stream does not end (bzlib.c:1207-1208). */
            if (v == 0)
                file->n -= (at < 32768 ? at % 16 : at) % file->n + 1;
            else
                file->p[at % file->n] ^= (uint8_t)v;
        } else {
            content(in, file);
        }
        if (file->n > MAX_DATA)
            file->n = MAX_DATA;
    }
}

/*---------------------------------------------------*/
/* Making the calls on libbz2. */

static buf_t calls; /* the calls made, eight words each */
static buf_t blob;  /* their buffers */
static buf_t trace; /* what they showed */

static buf_t last_unused; /* the bytes BZ2_bzReadGetUnused or the caller's fread gave last */
static int decode_failed; /* the handle's decompressor has answered an error */
static int big_writes;

typedef struct {
    uint32_t op, bz_null, a, b, c, d;
    const uint8_t *buf; /* NULL: no buffer */
    size_t len;
} call_t;

typedef struct {
    int bzerror;
    uint32_t ret;
    const void *bytes;
    size_t size;
    uint32_t counts[4];
} obs_t;

static void record_call(const call_t *c)
{
    put_u32(&calls, c->op);
    put_u32(&calls, c->bz_null);
    put_u32(&calls, c->a);
    put_u32(&calls, c->b);
    put_u32(&calls, c->c);
    put_u32(&calls, c->d);
    put_u32(&calls, (uint32_t)blob.n);
    if (c->buf == NULL) {
        put_u32(&calls, ABSENT);
    } else {
        put_u32(&calls, (uint32_t)c->len);
        put(&blob, c->buf, c->len);
    }
}

/* What a caller can see after the call, in the order of Bzip2.Ffi.Unit.Stdio.record. */
static void record(const call_t *c, const obs_t *o)
{
    int errnum = NO_CODE;
    const char *errstr = "";
    if (handle != NULL)
        errstr = BZ2_bzerror(handle, &errnum);
    field_u32(&trace, F_OP, c->op);
    field_u32(&trace, F_BZERROR, (uint32_t)(c->bz_null ? NO_CODE : o->bzerror));
    field_u32(&trace, F_RET, o->ret);
    field(&trace, F_DATA, o->bytes, o->size);
    field_u32(&trace, F_HANDLE, handle != NULL);
    field_u32(&trace, F_ERRNUM, (uint32_t)errnum);
    field(&trace, F_ERRSTR, errstr, strlen(errstr));
    put_u8(&trace, F_COUNTS);
    put_u32(&trace, 16);
    for (int i = 0; i < 4; i++)
        put_u32(&trace, o->counts[i]);
    field_u32(&trace, F_ALLOC, (uint32_t)live);
    for (int i = 0; i < 3; i++) {
        file_t *f = &files[i];
        int error = f->error;
        if (real && !f->closed)
            error = f->stream != NULL && ferror(f->stream) != 0;
        field_u32(&trace, F_POS, real ? ABSENT : (uint32_t)f->pos);
        field_u32(&trace, F_ERROR, (uint32_t)error);
        field_u32(&trace, F_CLOSED, (uint32_t)f->closed);
        field_u32(&trace, F_WRITTEN, (uint32_t)f->written.n);
        field(&trace, F_BYTES, f->written.p == NULL ? NULL : f->written.p + f->reported,
              f->written.n - f->reported);
        f->reported = f->written.n;
    }
}

/* Before the caller uses the file of slot `slot`: a closed one is replaced by a new one. */
static void reopen(int slot)
{
    if (slot == 0 && files[0].closed)
        new_file(0);
}

/* A buffer of exactly `len` bytes (one if `len` is negative), for ASan to guard. */
static uint8_t *exact(int len)
{
    uint8_t *p = malloc(len < 0 ? 1 : (size_t)len);
    if (p == NULL)
        unit_fail("stdio: harness out of memory");
    return p;
}

/* Makes the call `c` on libbz2 and records it, with what it showed. */
static void make_call(const call_t *c)
{
    int bzerr = NO_CODE;
    int *pe = c->bz_null ? NULL : &bzerr;
    obs_t o = {0, 0, NULL, 0, {UNTOUCHED, UNTOUCHED, UNTOUCHED, UNTOUCHED}};
    void *h = c->a == 0 ? NULL : handle; /* for the calls that take a handle */
    uint8_t *out = NULL;
    buf_t got = {NULL, 0, 0};
    handle_freed = 0;

    switch (c->op) {
    case READ_OPEN:
    case WRITE_OPEN: {
        FILE *fp = NULL;
        if (c->a != 0) {
            int slot = (int)c->a - 1;
            reopen(slot);
            if (!direction(&files[slot], c->op == READ_OPEN ? 'r' : 'w'))
                return;
            fp = file_of(slot);
        }
        BZFILE *b;
        if (c->op == READ_OPEN) {
            uint8_t *unused = NULL;
            if (c->buf != NULL) {
                unused = exact((int)c->len);
                if (c->len != 0)
                    memcpy(unused, c->buf, c->len);
            }
            b = BZ2_bzReadOpen(pe, fp, (int)c->b, (int)c->c, unused, (int)c->d);
            free(unused);
        } else {
            b = BZ2_bzWriteOpen(pe, fp, (int)c->b, (int)c->c, (int)c->d);
        }
        if (b != NULL) {
            handle = b;
            decode_failed = 0;
        }
        o.ret = b != NULL;
        break;
    }
    case READ:
    case BZREAD: {
        int len = (int)c->b;
        out = c->buf != NULL ? exact(len) : NULL;
        int n = c->op == READ ? BZ2_bzRead(pe, h, out, len) : BZ2_bzread(handle, out, len);
        o.ret = (uint32_t)n;
        if (n > 0) {
            o.bytes = out;
            o.size = (size_t)n;
        }
        break;
    }
    case WRITE:
    case BZWRITE: {
        int len = (int)c->b;
        uint8_t *in = NULL;
        if (c->buf != NULL) {
            in = exact(len);
            if (len > 0)
                memcpy(in, c->buf, (size_t)len);
        }
        if (c->op == WRITE)
            BZ2_bzWrite(pe, h, in, len);
        else
            o.ret = (uint32_t)BZ2_bzwrite(h, in, len);
        free(in);
        break;
    }
    case GET_UNUSED: {
        void *unused = NULL;
        int n = (int)UNTOUCHED;
        BZ2_bzReadGetUnused(pe, h, (c->b & 1) ? NULL : &unused, (c->b & 2) ? NULL : &n);
        o.ret = (uint32_t)n;
        if (n != (int)UNTOUCHED) {
            put(&got, unused, (size_t)n);
            o.bytes = got.p;
            o.size = got.n;
            last_unused.n = 0;
            put(&last_unused, got.p, got.n);
        }
        break;
    }
    case READ_CLOSE:
        BZ2_bzReadClose(pe, h);
        break;
    case WRITE_CLOSE64:
        BZ2_bzWriteClose64(pe, h, (int)c->b, (c->c & 1) ? &o.counts[0] : NULL,
                           (c->c & 2) ? &o.counts[1] : NULL, (c->c & 4) ? &o.counts[2] : NULL,
                           (c->c & 8) ? &o.counts[3] : NULL);
        break;
    case WRITE_CLOSE:
        BZ2_bzWriteClose(pe, h, (int)c->b, (c->c & 1) ? &o.counts[0] : NULL,
                         (c->c & 2) ? &o.counts[1] : NULL);
        break;
    case BZOPEN:
    case BZDOPEN: {
        char *mode = NULL;
        if (c->buf != NULL) {
            mode = (char *)exact((int)c->len + 1);
            if (c->len != 0)
                memcpy(mode, c->buf, c->len);
            mode[c->len] = 0;
        }
        open_fails = c->b != 0;
        BZFILE *b = c->op == BZDOPEN ? BZ2_bzdopen(FD, mode)
                    : BZ2_bzopen(c->a == 0 ? NULL : c->a == 1 ? "" : "f", mode);
        if (b != NULL) {
            handle = b;
            decode_failed = 0;
        }
        o.ret = b != NULL;
        free(mode);
        break;
    }
    case BZFLUSH:
        o.ret = (uint32_t)BZ2_bzflush(h);
        break;
    case BZCLOSE:
        BZ2_bzclose(h);
        break;
    case CALLER_READ:
    case DRAIN: {
        int slot = c->op == DRAIN ? (int)c->a : 0;
        if (c->op == CALLER_READ)
            reopen(0);
        if (!direction(&files[slot], 'r'))
            return;
        uint8_t chunk[4096];
        size_t left = c->op == CALLER_READ ? c->b : (size_t)-1;
        while (left > 0) {
            size_t want = left < sizeof chunk ? left : sizeof chunk;
            size_t n = h_fread(chunk, 1, want, file_of(slot));
            put(&got, chunk, n);
            if (n < want)
                break;
            left -= n;
        }
        if (c->op == CALLER_READ) {
            last_unused.n = 0;
            put(&last_unused, got.p, got.n);
        }
        o.ret = (uint32_t)got.n;
        o.bytes = got.p;
        o.size = got.n;
        break;
    }
    }

    o.bzerror = bzerr;
    if (handle_freed)
        handle = NULL;
    /* the decompressor's own errors: they can only come from a read */
    if ((c->op == READ || c->op == BZREAD) && handle != NULL) {
        const bzFile *bzf = handle;
        if (!bzf->writing && (bzf->lastErr == BZ_DATA_ERROR ||
                              bzf->lastErr == BZ_DATA_ERROR_MAGIC ||
                              bzf->lastErr == BZ_MEM_ERROR))
            decode_failed = 1;
    }
    record_call(c);
    record(c, &o);
    free(out);
    free(got.p);
}

/* Whether a read on `h` would call BZ2_bzDecompress again after its error. */
static int reads_after_error(const void *h)
{
    return h != NULL && decode_failed && !((const bzFile *)h)->writing;
}

/* A length for a read. */
static int read_length(input_t *in)
{
    uint32_t v = u8(in);
    switch (v % 4) {
    case 0: return (int)(v / 4);
    case 1: return (int)(u16(in) % 6000);
    case 2: return (int)(4990 + u8(in) % 20);
    default: return (int)(u16(in) * 3);
    }
}

/* The bytes of a write: mostly small, sometimes (once a program) enough to fill a block of level
   1, so that BZ2_bzWrite itself writes to the file. */
static void write_bytes(input_t *in, buf_t *out)
{
    out->n = 0;
    uint32_t v = u8(in);
    if (v == 255 && big_writes == 0) {
        big_writes++;
        uint32_t seed = u8(in);
        put_random(out, seed, 99900 + u16(in) % 2000);
    } else {
        content(in, out);
    }
}

/* The mode string of BZ2_bzopen and BZ2_bzdopen, over the characters that matter. */
static void mode_string(input_t *in, buf_t *out)
{
    static const char alphabet[] = "rwsrwsrw0123456789b+x"; /* and its NUL */
    out->n = 0;
    for (uint32_t n = u8(in) % 6; n > 0; n--)
        put_u8(out, (uint8_t)alphabet[u8(in) % sizeof alphabet]);
}

/* Reads one call and its arguments from the input and makes it, if the model covers it. */
static void call(input_t *in)
{
    static const uint8_t ops[16] = {
        READ_OPEN, WRITE_OPEN, READ, READ, WRITE, WRITE, GET_UNUSED, READ_CLOSE, WRITE_CLOSE64,
        BZOPEN, BZDOPEN, BZREAD, BZWRITE, BZFLUSH, BZCLOSE, CALLER_READ
    };
    static const int verbosities[8] = {0, 0, 0, 0, 1, -1, 5, 4};
    static const uint8_t nothing[1] = {0};
    static buf_t arg;

    uint32_t v = u8(in);
    call_t c = {0};
    c.op = ops[v % 16];
    c.bz_null = v >= 240;
    if (c.op == WRITE_CLOSE64 && (v & 16))
        c.op = WRITE_CLOSE;

    switch (c.op) {
    case READ_OPEN:
    case WRITE_OPEN: {
        uint32_t file = u8(in) % 8; /* NULL, stdin, stdout, or else the file */
        c.a = file == 7 ? 0 : file == 6 ? 2 : file == 5 ? 3 : 1;
        if (c.op == READ_OPEN) {
            static const int smalls[8] = {0, 1, 0, 1, 0, 1, -1, 2};
            c.b = (uint32_t)verbosities[u8(in) % 8];
            c.c = (uint32_t)smalls[u8(in) % 8];
            uint32_t kind = u8(in);
            arg.n = 0;
            switch (kind % 8) {
            case 0: case 1: case 2: /* NULL */
                c.d = kind / 8 == 1; /* sometimes with a length */
                break;
            case 3: case 4: /* what was left over */
                c.buf = last_unused.n != 0 ? last_unused.p : nothing;
                c.len = last_unused.n > 5000 ? 5000 : last_unused.n;
                c.d = (uint32_t)c.len;
                break;
            case 5: /* bytes of the program's choosing */
                content(in, &arg);
                c.buf = arg.n != 0 ? arg.p : nothing;
                c.len = arg.n > 5000 ? 5000 : arg.n;
                c.d = (uint32_t)c.len;
                break;
            case 6: /* the first bytes of the file */
                c.buf = data_size != 0 ? data : nothing;
                c.len = u16(in) % 5001;
                if (c.len > data_size)
                    c.len = data_size;
                c.d = (uint32_t)c.len;
                break;
            default: { /* the limits of nUnused; the buffer holds as much as they allow */
                static const int limits[4] = {-1, 5000, 5001, 0};
                put_random(&arg, kind, 5000);
                c.buf = arg.p;
                c.len = 5000;
                c.d = (uint32_t)limits[kind / 8 % 4];
                break;
            }
            }
        } else {
            static const int levels[8] = {1, 1, 1, 2, 9, 0, 10, 1};
            static const int factors[8] = {0, 30, 1, 250, -1, 251, 0, 0};
            c.b = (uint32_t)levels[u8(in) % 8];
            c.c = (uint32_t)verbosities[u8(in) % 8];
            /* compress.c prints from verbosity 2 on: make that rare */
            if (c.c == 4 && u8(in) % 8 != 7)
                c.c = 1;
            c.d = (uint32_t)factors[u8(in) % 8];
        }
        /* one handle at a time */
        if (handle != NULL && c.a != 0)
            return;
        break;
    }
    case READ:
    case BZREAD: {
        uint32_t flags = u8(in);
        c.a = flags != 255;
        int len = read_length(in);
        if (flags == 253)
            len = -1 - len % 3;
        c.b = (uint32_t)len;
        c.buf = flags == 254 ? NULL : nothing;
        if (c.op == BZREAD && handle == NULL)
            return;
        if (reads_after_error(c.op == BZREAD || c.a ? handle : NULL))
            return;
        break;
    }
    case WRITE:
    case BZWRITE: {
        uint32_t flags = u8(in);
        c.a = flags != 255;
        write_bytes(in, &arg);
        int len = (int)arg.n;
        if (flags == 253)
            len = -1 - len % 3;
        c.b = (uint32_t)len;
        c.buf = flags == 254 ? NULL : len > 0 ? arg.p : nothing;
        c.len = len > 0 && c.buf != NULL ? (size_t)len : 0;
        break;
    }
    case GET_UNUSED: {
        uint32_t flags = u8(in);
        c.a = flags % 16 != 15;
        c.b = flags / 16 < 4 ? flags / 16 : 0; /* which pointers are NULL */
        break;
    }
    case READ_CLOSE:
    case BZFLUSH:
    case BZCLOSE:
        c.a = u8(in) % 16 != 15;
        break;
    case WRITE_CLOSE64:
    case WRITE_CLOSE: {
        uint32_t flags = u8(in);
        c.a = flags % 16 != 15;
        c.b = flags / 16 % 4 == 3 ? 1 + flags / 64 : 0; /* abandon */
        c.c = 15 ^ (u8(in) % 16);                        /* which counters are not NULL */
        break;
    }
    case BZOPEN:
    case BZDOPEN: {
        uint32_t flags = u8(in);
        if (c.op == BZOPEN)
            c.a = flags % 4 == 3 ? 0 : flags % 4 == 2 ? 1 : 2; /* the path: NULL, "" or "f" */
        c.b = flags % 32 >= 28;                                 /* fopen fails */
        mode_string(in, &arg);
        if (flags < 240) {
            c.buf = arg.n != 0 ? arg.p : nothing;
            c.len = arg.n;
        }
        if (handle != NULL)
            return;
        break;
    }
    case CALLER_READ:
        c.b = (uint32_t)read_length(in) % 8192;
        if (handle != NULL)
            return;
        break;
    }
    make_call(&c);
}

/* Closes the handle, as the mode byte asks, so that nothing is left. */
static void close_handle(int how)
{
    if (handle != NULL && how != 0) {
        call_t c = {.a = 1, .c = 15};
        c.op = !((const bzFile *)handle)->writing ? READ_CLOSE
               : how == 1 ? WRITE_CLOSE64 : WRITE_CLOSE;
        make_call(&c);
    }
    if (handle != NULL && how != 0) { /* the close failed: abandon */
        call_t c = {.op = WRITE_CLOSE64, .a = 1, .b = 1, .c = 15};
        make_call(&c);
    }
    if (handle != NULL) {
        call_t c = {.op = BZCLOSE, .a = 1};
        make_call(&c);
    }
    if (handle != NULL)
        unit_fail("stdio: the handle survived its close");
}

/*---------------------------------------------------*/
/* Comparing the two traces. */

static uint32_t word_at(const uint8_t *p)
{
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

/* Prints the value from its first differing byte `from` on. */
static void print_value(const char *side, const uint8_t *p, size_t n, size_t from)
{
    fprintf(stderr, "  %s: %zu bytes", side, n);
    if (n == 4)
        fprintf(stderr, " (%d)", (int)word_at(p));
    if (from < 8)
        from = 0;
    fprintf(stderr, ", from byte %zu:", from);
    for (size_t i = from; i < n && i < from + 32; i++)
        fprintf(stderr, " %02x", p[i]);
    fprintf(stderr, "%s\n", n > from + 32 ? " ..." : "");
}

static void compare(const uint8_t *a, size_t an, const uint8_t *b, size_t bn)
{
    static const char *const slot_name[3] = {"the fopen file", "stdin", "stdout"};
    size_t i = 0, j = 0, call_index = 0;
    uint32_t op = 0;
    int slot = -1;
    while (i + 5 <= an) {
        int tag = a[i];
        size_t n = word_at(a + i + 1);
        if (tag == F_OP) {
            op = word_at(a + i + 5);
            call_index++;
            slot = -1;
        }
        if (tag == F_POS)
            slot++;
        if (j + 5 > bn || b[j] != tag)
            unit_fail("stdio: harness: the two traces have different layouts");
        size_t m = word_at(b + j + 1);
        if (n != m || memcmp(a + i + 5, b + j + 5, n) != 0) {
            static char line[160];
            size_t k = 0;
            while (k < n && k < m && a[i + 5 + k] == b[j + 5 + k])
                k++;
            fprintf(stderr, "stdio: call %zu (%s), field %s%s%s\n", call_index, op_name[op],
                    field_name[tag], tag >= F_POS ? " of " : "",
                    tag >= F_POS ? slot_name[slot] : "");
            print_value("libbz2", a + i + 5, n, k);
            print_value("oracle", b + j + 5, m, k);
            snprintf(line, sizeof line, "stdio: %s FILE: %s: %s differs",
                     real ? "cookie" : "model", op_name[op], field_name[tag]);
            unit_fail(line);
        }
        i += 5 + n;
        j += 5 + m;
    }
    if (j != bn)
        unit_fail("stdio: harness: the two traces have different lengths");
}

/*---------------------------------------------------*/

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    (void)argc;
    (void)argv;
    unit_init(initialize_bzip2_Bzip2_Ffi_Unit_Stdio);
    return 0;
}

int LLVMFuzzerTestOneInput(const uint8_t *bytes, size_t size)
{
    static buf_t file, scripts;
    input_t in = {bytes, size};

    uint32_t mode = u8(&in);
    uint32_t alloc = u8(&in);
    uint32_t read_fails = u8(&in);
    uint32_t where = u16(&in);
    script_len = u8(&in) % (MAX_SCRIPT + 1);
    for (size_t i = 0; i < script_len; i++)
        script[i] = (u8(&in) & 1) ? 1 + u16(&in) % 5003 : 0;
    real = mode & 1;

    fail_alloc = -1; /* the input file is made before any failure */
    input_file(&in, &file);
    data = file.p;
    data_size = file.n;
    fail_at = (read_fails & 1) ? where % (uint32_t)(data_size + 2) : ABSENT;
    uint32_t setup[3] = {(uint32_t)real, alloc < 24 ? alloc : ABSENT, fail_at};
    fail_alloc = alloc < 24 ? (int)alloc : -1;
    live = 0;
    handle = NULL;
    decode_failed = 0;
    big_writes = 0;
    calls.n = blob.n = trace.n = last_unused.n = 0;
    n_given = 0;
    /* the scripts go in this order: stdin's, stdout's, then each new file's */
    new_file(1);
    new_file(2);
    new_file(0);
    direction(&files[1], 'r');
    direction(&files[2], 'w');

    for (int i = 0; i < MAX_CALLS && in.n > 0; i++)
        call(&in);
    close_handle((int)(mode >> 1 & 3) % 3);
    for (uint32_t slot = 0; slot < 3; slot++)
        if (!files[slot].closed && (!real || files[slot].dir == 'r')) {
            call_t c = {.op = DRAIN, .a = slot};
            make_call(&c);
        }
    for (int i = 0; i < 3; i++)
        if (files[i].stream != NULL && !files[i].closed) {
            fclose(files[i].stream);
            files[i].closed = 1;
        }

    scripts.n = 0;
    put_u32(&scripts, (uint32_t)n_given);
    for (int i = 0; i < n_given; i++) {
        put_u32(&scripts, (uint32_t)(given[i].n / 4));
        put(&scripts, given[i].p, given[i].n);
    }
    lean_object *r = bzip2_unit_lean_stdio_run(unit_words(setup, 3), unit_bytes(calls.p, calls.n),
                                               unit_bytes(blob.p, blob.n),
                                               unit_bytes(data, data_size),
                                               unit_bytes(scripts.p, scripts.n));
    compare(trace.p, trace.n, lean_sarray_cptr(r), unit_size(r));
    lean_dec(r);
    return 0;
}
