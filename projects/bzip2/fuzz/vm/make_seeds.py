#!/usr/bin/env python3
"""Rewrites fuzz/corpus/stream_vm-seed/: stream VM programs (VM_FORMAT.md) that reach the states a
random program rarely does. Run from anywhere; `git status` must show no change afterwards."""

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from vmprog import ALL, Prog, size  # noqa: E402

OUT = Path(__file__).resolve().parent.parent / "corpus" / "stream_vm-seed"
TEXT = b"The quick brown fox jumps over the lazy dog. " * 5


def seeds() -> dict[str, bytes]:
    s = {}
    # one byte at a time in both directions: every suspension point of the state machines
    p = Prog().plain_bytes(TEXT).c_init(9).c_step("run", size(1), size(1))
    for _ in range(40):
        p.c_step("run", size(7), size(1))
    for _ in range(80):
        p.c_step("finish", ALL, size(1))
    p.c_end().d_init()
    for _ in range(120):
        p.d_step(size(1), size(3))
    s["byte-at-a-time"] = p.d_end().bytes()
    # two level-1 blocks from noise, decompressed in uneven chunks
    p = Prog().plain_noise(7, 0x0F, ALL).c_init(1, 30).c_step("finish").c_end().d_init()
    for i in range(60):
        p.d_step(size(5000) if i % 2 else size(17), size(4480))
    s["two-blocks"] = p.bytes()
    # a flush between two blocks' worth of input, then finish; workFactor 1 forces the fallback sort
    p = (Prog().plain_noise(1, 0xFF, size(4480)).plain_run(0x61, 0xE0).c_init(1, 1)
         .c_step("run", ALL, ALL).c_step("flush", 0, ALL).plain_noise(2, 0x03, size(4480))
         .c_step("run", ALL, ALL).c_step("finish", ALL, ALL).c_end().d_init().d_step().d_end())
    s["flush"] = p.bytes()
    # protocol errors: run after finish began, finish with a different avail_in, a bad action
    p = (Prog().plain_bytes(TEXT).c_init(5).c_step("finish", size(10), size(1)).c_step("run", ALL, ALL)
         .c_step("finish", size(11), size(1)).c_step("bad", ALL, ALL).c_step("finish", ALL, ALL).c_end())
    s["sequence-errors"] = p.bytes()
    # calls on streams never initialised, and invalid Init parameters
    p = (Prog().c_step("run").c_end().d_step().d_end().c_init(0).c_init(10).c_init(9, 251)
         .c_init(9, 250).c_end())
    s["not-initialised"] = p.bytes()
    # every early allocation failing in turn, compress and decompress
    p = Prog().plain_bytes(TEXT)
    for n in range(5):
        p.oom("c", n).c_init(9).c_step("finish").c_end()
    for lane in ("d0", "d1"):
        for n in range(4):
            p.oom(lane, n).d_init().d_step().d_step().d_end()
    s["oom"] = p.bytes()
    # corruption, then calls after the error, and calls after the stream end
    p = Prog().plain_bytes(TEXT).compress_all(9).flip("comp", 40, 0x10).d_init()
    for _ in range(6):
        p.d_step(size(16), size(64))
    p.d_end().flip("comp", 40, 0x10).d_init().d_step().d_step().d_step(size(0), size(0)).d_end()
    s["after-error-and-end"] = p.bytes()
    # raw bytes: a header and then nonsense; two streams back to back
    p = (Prog().raw_bytes(b"BZh91AY&SY" + bytes(range(40))).d_init("raw").d_step().d_step().d_end()
         .plain_bytes(b"one").compress_all(1).plain_bytes(b"two").compress_all(2)
         .d_init().d_step().d_step().d_step().d_end())
    s["raw-and-two-streams"] = p.bytes()
    # runs around the RLE1 thresholds: 1-5, and 255 (one group), 256, 259, 260 (two groups). A
    # size byte is exact below 32, for 248 (class 1) and 256 (class 4); others are two runs
    p = Prog()
    for n in (1, 2, 3, 4, 5, 255, 256, 259, 260):
        if n < 32:
            p.plain_run(0x41 + n % 7, size(n))
        elif n == 256:
            p.plain_run(0x41 + n % 7, 0x88)
        else:
            p.plain_run(0x41 + n % 7, size(248)).plain_run(0x41 + n % 7, size(n - 248))
    s["runs"] = p.compress_all(9).d_init().d_step(size(3), size(7)).d_step().d_end().bytes()
    # 99982 noise bytes (seed 0) fill a level-1 block exactly (nblock = nblockMAX = 99981) with
    # the last byte still pending: under BZ_RUN the block closes and the byte gets a block of
    # its own, under BZ_FINISH it joins the block (check_c_stream in stream_vm.c)
    full = 0xA0 | 12  # class 5: 99970 + 12
    s["full-block-run"] = (Prog().plain_noise(0, 0xFF, full).c_init(1).c_step("run", ALL, ALL)
                           .c_step("finish", 0, ALL).c_step("finish", 0, ALL).c_end()
                           .d_init().d_step().d_step().d_end().bytes())
    s["full-block-finish"] = (Prog().plain_noise(0, 0xFF, full).c_init(1).c_step("run", size(4480), ALL)
                              .c_step("finish", ALL, ALL).c_step("finish", ALL, ALL).c_end().bytes())
    return s


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    for old in OUT.iterdir():
        old.unlink()
    for name, data in sorted(seeds().items()):
        (OUT / f"{name}-{hashlib.sha1(data).hexdigest()[:8]}").write_bytes(data)
    print(f"wrote {len(seeds())} seeds to {OUT}")


if __name__ == "__main__":
    main()
