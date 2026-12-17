# The stream VM: wire format and contract

`stream_vm.c` runs a byte-coded program against libbz2's streaming API and checks libbz2
against itself (`small` 0 against `small` 1, chunked against one-shot, allocations against
frees). The Lean model of the same VM (task `bzip2/oracle/stream-vm`) must decode the same
bytes into the same steps and print the same fingerprints. That is what this file fixes.
Change it only by appending operations; never renumber or change one.

## Input

    "BZ2VM" 0x01 0x00   u16 op_count (little-endian, 1..=256)   program bytes ...

An input that does not start with the 7-byte magic is all program, with
`op_count = LEGACY_NOPS`. A header whose count is outside `1..=256` (or is cut short) makes
the input empty: nothing runs. Today `NOPS = LEGACY_NOPS = 12`; an operation id at or above
`NOPS` (possible in a header-declared count) is `unknown`, has no operands, and does nothing.

### Decoding (`Dec`)

All reads consume program bytes in order. When one runs out, the program ends at once, in the
middle of the operation if need be. A partly decoded operation has no effect.

| read | bytes | value |
|---|---|---|
| `u8` | 1 | the byte |
| `modn(m)` | 1 | `byte % m` (`0` if `m = 0`) |
| `op` | 1 | `modn(op_count)` |
| `size` | 1 | see "Sizes" |
| `slice(max)` | 1 + n | `n = modn(max + 1)`, then `n` bytes (the program ends if fewer remain) |

### Sizes

One byte `b`; `class = b >> 5`, `low = b & 31`:

| class | size |
|---|---|
| 0 | `low` (0..31) |
| 1 | `32 + 8·low` (32..280) |
| 2 | `512 + 128·low` (512..4480) |
| 3 | `4096 + 2048·low` (4096..67584) |
| 4 | `2^min(low, 20)` |
| 5 | `99970 + low` (99970..100001; a level-1 block holds 99981 bytes, `bzlib.c:194`) |
| 6, 7 | `ALL`: everything available |

A size is then clamped to what is available (input left, output room left).

## State

| name | what | capacity |
|---|---|---|
| `plain` | bytes to compress | 262144 |
| `raw` | bytes to decompress as they are | 65536 |
| `comp` | what lane `c` produced, all its streams back to back | 786432 |
| `src` | the decompressors' input: a copy of `comp` or `raw`, taken at `d_init` | |
| lane `c` | a compressing `bz_stream`, its cursor into `plain` | |
| lanes `d0`, `d1` | decompressing `bz_stream`s, `small` = 0 and 1; each has a cursor into `src` and its output (capacity 2097152) | |

All state starts empty (cursors 0, nothing initialised) for each input. `c`'s cursor
persists across `c_end` and `c_init`: a new stream compresses the bytes after what the last
one consumed, and `comp` keeps every stream. `d_init` (when it makes the calls) sets both `d`
lanes' cursors to 0 and empties their output.

Appends beyond a capacity are cut at it, and the fingerprint's `len` is what was appended. Every lane allocates through its own counter
(`allocs`: live allocations), which can be told to fail one allocation (`oom`).

## Operations

Ids are permanent. Operands are read in the order listed.

| id | name | operands | effect |
|---|---|---|---|
| 0 | `plain_bytes` | `slice(255)` | append to `plain` |
| 1 | `plain_run` | `u8` byte, `size` n | append n copies (`ALL` = 300) |
| 2 | `c_init` | `modn(11)` level, `modn(256)` workFactor | `BZ2_bzCompressInit(c, level, 0, workFactor)` (level 0, 10 and workFactor > 250 are invalid); if `c` is already initialised: `skip:reinit`, no call |
| 3 | `c_step` | `modn(4)` action, `size` in, `size` out | `BZ2_bzCompress(c, RUN / FLUSH / FINISH / 99)` with `next_in` at `c`'s cursor in `plain`, `avail_in` = in, `next_out` at the end of `comp`, `avail_out` = out |
| 4 | `c_end` | | `BZ2_bzCompressEnd(c)` |
| 5 | `d_init` | `modn(2)` source | `src` := copy of `comp` (0) or `raw` (1); the one-shot reference is computed; `BZ2_bzDecompressInit(dK, 0, K)` for K = 0, 1. If either lane is initialised: `skip:reinit`, no call |
| 6 | `d_step` | `size` in, `size` out | for each lane: `BZ2_bzDecompress` with `next_in` at its cursor in `src`, `avail_in` = in, `next_out` at the end of its output, `avail_out` = out. A lane that has returned `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` since its Init is not called (`skip:after-error`) and reports that status, 0, 0 |
| 7 | `d_end` | | `BZ2_bzDecompressEnd` on both lanes |
| 8 | `raw_bytes` | `slice(255)` | append to `raw` |
| 9 | `flip` | `modn(2)` target, `u8` lo, `u8` hi, `u8` x | in `comp` (0) or `raw` (1): byte `(lo + 256·hi) % len` ^= x, where for `comp` `len` leaves out the stream `c` is writing (from its `c_init` until `BZ_STREAM_END` or `c_end`); `skip:empty` if `len` is 0 |
| 10 | `oom` | `modn(3)` lane, `modn(8)` n | lane `c`, `d0` or `d1`: the next n allocations succeed, the one after fails (once). The count is the lane's, not its stream's: it goes on across `c_end`/`d_end` and the next Init, and only another `oom` on the lane replaces it |
| 11 | `plain_noise` | `u8` seed, `u8` mask, `size` n | append n bytes: `x := seed`; per byte `x := x·1103515245 + 12345 mod 2^32`, byte = `(x >> 24) & mask` (`ALL` = 150000) |

`d_step` reports `op=d_step:skip:after-error` when either lane is skipped (the other is called
as usual).

A program runs at most `MAX_STEPS = 256` operations. Then, as if by further steps numbered 256,
`c_end` if `c` is initialised and `d_end` if either `d` lane is.

Calls on a stream that is not initialised are made: libbz2 answers `BZ_PARAM_ERROR` (its
`state` is `NULL` before the first Init and after End). Calls after `BZ_STREAM_END`, after
`BZ_SEQUENCE_ERROR` and after `BZ_PARAM_ERROR` are made too. Decompression calls after
`BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR` are not: libbz2 does not make those
errors stick, and a further call runs the decoder on the state the error left, with undefined
behaviour or a leak (`docs/upstream-bugs/stream-vm-call-after-error.md`).

### Corrupt data: fast mode does not report its last output

In fast mode (`small` = 0) the call that finds the block walk corrupt returns `BZ_DATA_ERROR`
from inside its output loop (`bzlib.c:633-634`, via `bzlib_private.h:446`, `453`) before it
saves its progress (`bzlib.c:664-679`). The bytes it wrote in that call are in the buffer, but
`avail_out`, `next_out` and `total_out` do not count them. Small mode updates them byte by byte
and reports everything. So on such a call `d0` may report fewer bytes than `d1`, and how many
depends on how the output was chunked. The block CRC check (`bzlib.c:830-831`) fails after the
save, and both modes report the same there.

## Fingerprints

One line per operation, `step=<k> op=<name> ...`, step counting from 0:

    step=<k> op=<name> lane=c ret=<status> in=<consumed> out=<produced> crc=<hash32> allocs=<n>
    step=<k> op=<name> lane=d ret=<status> in=<consumed> out=<produced> crc=<hash32> allocs=<n0>/<n1>
    step=<k> op=<name> lane=d ret=<s0>/<s1> in=<i0>/<i1> out=<o0>/<o1> crc=<h0>/<h1> allocs=<n0>/<n1> skip:oom-path
    step=<k> op=<name> <operands and totals, or a skip reason>

- `name`: the operation's, with `c_step:run|flush|finish|bad`, `d_init:comp|raw`,
  `d_step:skip:after-error`.
- `status`: libbz2's name for the return value (`BZ_OK`, `BZ_RUN_OK`, ... `BZ_PARAM_ERROR`).
- `in`, `out`: bytes consumed and produced by this call.
- `hash32`: CRC-32 (IEEE 802.3, reflected, init and final xor `0xFFFFFFFF`) of everything the
  lane has produced: all of `comp` for `c`, the lane's output since `d_init` for `d`. Eight
  lowercase hex digits.
- `allocs`: live allocations after the call.
- For `d`, one value stands for both lanes while their status, counts and output length agree.
  Otherwise both values are printed, `d0`'s first. The line ends in `skip:oom-path` once an
  injected allocation failure has hit either lane since the last `d_init` that made its calls
  (through the `d_end` after it, until the next such `d_init`), else in
  `quirk:unreported-output` (the lanes differ only by the corrupt-data quirks above: `d0` reports fewer bytes, or `BZ_DATA_ERROR` where `d1` still returns `BZ_OK`, or, after a `d_end` that came first, `BZ_PARAM_ERROR`).
- Lines are at most 223 characters.

The other operations print, after `step=<k> op=<name> `:

| operation | rest of the line |
|---|---|
| `plain_bytes`, `raw_bytes` | `len=<appended> total=<buffer length>` |
| `plain_run` | `byte=<xx> len=<appended> total=<plain length>` |
| `plain_noise` | `seed=<xx> mask=<xx> len=<appended> total=<plain length>` |
| `flip` | `target=<comp\|raw> pos=<p> xor=<xx>`, or `skip:empty` |
| `oom` | `lane=<c\|d0\|d1> n=<n>` |
| `c_init`, `d_init` on an initialised lane | `lane=c skip:reinit`, `lane=d skip:reinit` |
| an unknown id | `op=unknown skip:unknown-op` |

`<xx>` is two lowercase hex digits; numbers are decimal.

`AFE_VM_TRACE=1` prints every fingerprint to stdout; on a failure the last 48 go to stderr.
libFuzzer may run an input more than once (a file given on the command line runs twice); each
run prints the whole trace again, identically.

### Skip reasons

Printed verbatim by both implementations:

| token | when |
|---|---|
| `skip:reinit` | `c_init` or `d_init` on a lane that is initialised: no call (it would leak the old state, by the API's rules) |
| `skip:empty` | `flip` on an empty buffer |
| `skip:oom-path` | the `d` lanes are no longer in lockstep: an injected allocation failure hit one |
| `skip:after-error` | `d_step` on a lane that returned `BZ_DATA_ERROR`, `BZ_DATA_ERROR_MAGIC` or `BZ_MEM_ERROR`: not called |
| `quirk:unreported-output` | not a skip: the `d` lanes differ because fast mode did not report its last output on corrupt data, or found a cut-off run (`bzlib.c:633-634`) in an earlier call than small mode, which needs room to find it (`bzlib.c:715`, `730-731`, `764`, `779-780`), or never did because `d_end` came first (`bzlib.c:814`, `875`) |
| `skip:unknown-op` | an operation id this version does not have |

## Checks

`stream_vm.c` aborts with `AFE-FUZZ: <reason>` (stable words, no numbers) when:

| check | what must hold |
|---|---|
| lockstep | `d0` and `d1` return the same status, consume the same count and produce the same bytes at every `d_init` and `d_step` until `skip:oom-path`. The exceptions are calls where `d0` returns `BZ_DATA_ERROR`: there `d0` may produce fewer bytes (a prefix of `d1`'s), and `d1` may return `BZ_OK` instead (fast mode finds a run that the end of its block cuts off as soon as it has written the run's last byte, with or without room left; small mode tests the room first and finds it in its next call with room). After such a call, until `d1` returns another status or the next `d_init`, a `skip:after-error` call may show `d0` skipped with `BZ_DATA_ERROR` and `d1` returning `BZ_OK` with nothing consumed or produced (it had no room: `bzlib.c:764`, `838`). If `d_end` comes before `d1` has found the error, then until the next `d_init` that makes its calls, a `skip:after-error` call shows `d0` skipped with `BZ_DATA_ERROR` and `d1`, no longer initialised, answering `BZ_PARAM_ERROR` (`bzlib.c:814`, `875`) with nothing consumed or produced. Any other `skip:after-error` call must agree in status and counts |
| decompress chunking | a `d` lane's output is always a prefix of the reference: `BZ2_bzDecompress` with `small` 1, all of `src` and 2 MiB of room, called until it stops making progress. When the lane first returns `BZ_STREAM_END` or an error, that is the reference's status, with the reference's output (for `d0` after `BZ_DATA_ERROR`, a prefix of it), and on `BZ_STREAM_END` the reference's consumed count. Not checked for a lane an injected failure hit. When the reference filled its 2 MiB, only the prefix is checked |
| compress chunking | on `BZ_STREAM_END` from `c` (no injected failure): `total_in`/`total_out` match what was consumed and produced; the stream `BZ2_bzBuffToBuffDecompress`es to exactly the bytes consumed since `c_init`; and if no `FLUSH` was accepted, it equals the one-shot compression of them with the same level and workFactor. That is `BZ2_bzBuffToBuffCompress` if the last byte `c` consumed came in a `BZ_FINISH` call, else one `BZ_RUN` call with all of them and then `BZ_FINISH`. The two differ when the last byte fills a block exactly: `BZ_RUN` closes the block there (`bzlib.c:390-393`), and the pending run gets a block of its own; `BZ_FINISH` flushes it into the same block (`bzlib.c:384-388`). Elsewhere a full block is closed the same way under both, since more input is pending; the VM has found no other way chunking changes the stream |
| leaks | no live allocation after End, after an Init that failed, or at the end of the program |
| End | `BZ_OK` on an initialised stream, `BZ_PARAM_ERROR` otherwise |
| uninitialised | a call on a stream that is not initialised consumes and produces nothing |

The Lean model computes the same fingerprints from its own state. Comparing the two traces is
`bzip2/fuzz/stream-vm-diff`'s job; the checks above need no model.

## Seeds

`corpus/stream_vm-seed/`, written by `vm/make_seeds.py` (programs built with `vm/vmprog.py`):
byte-at-a-time compression and decompression, two level-1 blocks, a flush with the fallback
sort, protocol errors, uninitialised calls and invalid parameters, every early allocation
failing in turn, calls after a data error and after the end, raw bytes and two streams back to
back, runs of exactly 1-5, 255, 256, 259 and 260 bytes, and 99982 bytes that fill a level-1
block exactly with the last byte pending, finished under `BZ_RUN` and under `BZ_FINISH`.
