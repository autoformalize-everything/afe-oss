#!/usr/bin/env python3
"""seeds.py OUT: write the harnesses' seed inputs to OUT/decompress_lifted and OUT/compress_lifted.

The decompression seeds are the streams of ../../fuzz/corpus/ (seed/ and bzip2-tests/) behind the
header decompress_lifted.c describes, each once with `small` 0 and a destination of exactly the
size of the output, and once with `small` 1 and a destination one byte short of it. The
compression seeds are what those streams hold, cut to a few lengths, and generated data that
reaches each path of the block sort. Standard library only, and deterministic."""
import bz2
import os
import sys

fuzz = os.path.dirname(os.path.abspath(__file__))
corpus = os.path.join(fuzz, "..", "..", "fuzz", "corpus")
MAX_STREAM, MAX_DEST = 8192, 20000  # MAX_SOURCE and MAX_DEST in decompress_lifted.c


def streams():
    for top in "seed", "bzip2-tests":
        for where, dirs, names in os.walk(os.path.join(corpus, top)):
            dirs.sort()
            for name in sorted(names):
                path = os.path.join(where, name)
                if name.endswith((".bz2", ".bad")) and os.path.getsize(path) <= MAX_STREAM:
                    with open(path, "rb") as f:
                        yield os.path.relpath(path, corpus).replace(os.sep, "-"), f.read()


def first_stream(data):
    """What the first stream of `data` holds, up to MAX_DEST bytes, or b"" if it is damaged."""
    try:
        return bz2.BZ2Decompressor().decompress(data, MAX_DEST)
    except (OSError, ValueError):
        return b""


def noise(n, k):
    """`n` bytes of a linear congruential generator, each modulo `k`."""
    x, out = 12345, bytearray()
    for _ in range(n):
        x = (x * 1103515245 + 12345) % 2**31
        out.append((x >> 16) % k)
    return bytes(out)


def main():
    out, = sys.argv[1:]
    written = {}

    def write(harness, name, data):
        os.makedirs(os.path.join(out, harness), exist_ok=True)
        with open(os.path.join(out, harness, name), "wb") as f:
            f.write(data)
        written[harness] = written.get(harness, 0) + 1

    def compress(name, data, level=1, factor=0, shortfall=0):
        header = bytes([level + 1, factor]) + shortfall.to_bytes(2, "little")
        write("compress_lifted", name, header + data)

    for name, data in streams():
        plain = first_stream(data)
        for small, cap in (0, len(plain)), (1, max(len(plain) - 1, 0)):
            write("decompress_lifted", f"{name}-small{small}",
                  bytes([small]) + cap.to_bytes(3, "little") + data)
        if plain:
            compress(f"{name}-plain", plain[:600], 9)

    compress("empty", b"")
    compress("bad-level", b"abc", 10)
    compress("short", noise(500, 30), 5, shortfall=700)
    # mainSort runs from 10000 bytes on (blocksort.c, BZ2_blockSort): once within its budget, and
    # once past it, where fallbackSort takes over.
    compress("main-text", noise(10100, 60), 1, 100)
    compress("main-few-symbols", noise(10100, 2), 1, 30)
    compress("main-budget", (noise(97, 200) * 120)[:10100], 1, 1)
    compress("fallback-text", noise(9000, 60), 1)
    compress("runs", b"".join(bytes([i % 7]) * (i % 270) for i in range(60)), 2)
    for harness, n in sorted(written.items()):
        print(f"seeds: {harness}: {n}")


if __name__ == "__main__":
    main()
