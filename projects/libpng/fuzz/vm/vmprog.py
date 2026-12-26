#!/usr/bin/env python3
"""Programs for the stateful fuzzer push-vm (docs/PLAN.md, "The VM"), the harness inputs built from
them, and the seed corpus fuzz/seeds/push_vm/ (committed).

    python3 projects/libpng/fuzz/vm/vmprog.py            write the seeds (removes stale .bin files)
    python3 projects/libpng/fuzz/vm/vmprog.py --check    regenerate in memory; fail if a committed
                                                          seed differs, is missing or is extra, if a
                                                          seed is over 2 kB, or if the encoders
                                                          disagree with checks/oracle/vm.lean
    python3 projects/libpng/fuzz/vm/vmcheck.py           run the harness on the programs of
                                                          checks/oracle/vm.lean (vmcheck.py says how)

Python 3 standard library only (`struct`, `zlib` for the CRC-32 and the Adler-32). Deterministic:
the pixels come from a fixed generator, and the zlib streams are made here (stored blocks, or one
block of fixed Huffman codes), so the seeds do not depend on the version of the system's zlib.

A *program* is the byte string of docs/PLAN.md, "The VM": instructions back to back, little-endian
operands, ended by END (fuzz/vm/vm.h has the table). A *harness input* is what
fuzz/unit/push_vm_diff.c reads: one byte `n`, `n` bytes of program, the datastream. The functions
below make instructions (`feed`, `feedall`, ...), put them together (`program`, `chunked`,
`harness_input`) and read a program back (`decode`, as Png.Oracle.Vm.decodeProgram does).

The seeds (`seeds()`, written to `fuzz/seeds/push_vm/NAME.bin`, each at most 2 kB, the smaller of the
two -max_len of plan/fuzz.toml, so that the small campaign keeps them whole) cover what a program
can choose and what libpng does differently for it:

  whole-, bytes-, pieces-   the same image in one piece, a byte at a time, in pieces that split a chunk
                            header, the zlib header, an IDAT; empty pieces, empty IDATs
  adler-                    a wrong Adler-32 in the IDAT that completes the image: whole, the last row
                            is lost; a byte at a time, it is kept and the stream ends with a warning
                            (docs/PLAN.md, section 3, "Chunking")
  extra-                    bytes after the end of the zlib stream: one warning for each call that
                            sees them
  interlaced-               the 3x3 Adam7 image of checks/oracle/vm.lean, rows as stored and, with
                            SETINTERLACE, expanded; a 5x5 image; SETINTERLACE on an image that is
                            not interlaced
  late-idat                 an IDAT after another chunk: the info callback runs again
  crc-                      SETCRC with each action (0 to 5, for both kinds of chunk), on a datastream
                            with a wrong CRC in an ancillary chunk and in the IDAT; SETCRC in the
                            middle of the stream, including a setting warning after tEXt
  limits-, chunkcache-, chunkmalloc-, benign-    one setting each
  error-, resume-           an error ends the run; RESUME goes on feeding libpng after it
  palette-, compressed-, iend-, filters-    the end event with a palette and tRNS; a block of fixed
                            Huffman codes with matches; data after IEND; the five filter types
  skipped-                  the 19 chunks whose content the oracle does not model (docs/PLAN.md,
                            "Normalisation"): warnings the comparison drops, errors at which it
                            ends, and errors and warnings in or next to such a chunk that it compares
"""

from __future__ import annotations

import base64
import re
import struct
import sys
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
FUZZ = HERE.parent
SEED_DIR = FUZZ / "seeds" / "push_vm"
VM_LEAN = FUZZ.parent / "checks" / "oracle" / "vm.lean"
MAX_SIZE = 2048

# ---------------------------------------------------------------------------------------------
# Programs (docs/PLAN.md, "The VM": the table of the program format)

END, FEED, FEEDALL, SETINTERLACE, SETCRC, SETBENIGN, SETLIMITS, SETCHUNKCACHE, SETCHUNKMALLOC, \
    RESUME = range(10)

# libpng's actions for png_set_crc_action (png.h:1501-1506)
CRC_DEFAULT, CRC_ERROR_QUIT, CRC_WARN_DISCARD, CRC_WARN_USE, CRC_QUIET_USE, CRC_NO_CHANGE = range(6)


def feed(n: int) -> bytes:
    """FEED n: png_process_data with the next min(n, left) bytes (n is 16 bits)."""
    assert 0 <= n <= 0xFFFF
    return bytes([FEED]) + struct.pack("<H", n)


def feedall() -> bytes:
    """FEEDALL: png_process_data with all that is left."""
    return bytes([FEEDALL])


def setinterlace(on: bool = True) -> bytes:
    """SETINTERLACE on: the info callback calls png_set_interlace_handling."""
    return bytes([SETINTERLACE, int(on)])


def setcrc(critical: int, ancillary: int) -> bytes:
    """SETCRC critical ancillary: png_set_crc_action."""
    return bytes([SETCRC, critical, ancillary])


def setbenign(on: bool = True) -> bytes:
    """SETBENIGN on: png_set_benign_errors."""
    return bytes([SETBENIGN, int(on)])


def setlimits(width: int, height: int) -> bytes:
    """SETLIMITS width height: png_set_user_limits."""
    return bytes([SETLIMITS]) + struct.pack("<II", width, height)


def setchunkcache(n: int) -> bytes:
    """SETCHUNKCACHE n: png_set_chunk_cache_max."""
    return bytes([SETCHUNKCACHE]) + struct.pack("<I", n)


def setchunkmalloc(n: int) -> bytes:
    """SETCHUNKMALLOC n: png_set_chunk_malloc_max (0 is unlimited)."""
    return bytes([SETCHUNKMALLOC]) + struct.pack("<I", n)


def resume(on: bool = True) -> bytes:
    """RESUME on: after an error, go on with the next instruction."""
    return bytes([RESUME, int(on)])


def program(*instructions: bytes) -> bytes:
    """The instructions back to back, then END (Png.Oracle.Vm.encodeProgram)."""
    return b"".join(instructions) + bytes([END])


def chunked(n: int, total: int) -> list[bytes]:
    """The instructions that feed `total` bytes in pieces of `n` (Png.Oracle.Vm.chunked): n is
    taken in 1 to 65535, and the last piece is what is left."""
    n = min(max(n, 1), 0xFFFF)
    return [feed(n)] * ((total + n - 1) // n)


def bytewise(total: int) -> list[bytes]:
    """The instructions that feed a datastream of `total` bytes a byte at a time, as far as a
    program of 255 bytes goes (80 pieces), and the rest at once."""
    return chunked(1, min(total, 80)) + ([feedall()] if total > 80 else [])


def harness_input(prog: bytes, datastream: bytes) -> bytes:
    """What push_vm_diff reads: the length of the program (a byte), the program, the datastream."""
    assert len(prog) <= 255, "a program is at most 255 bytes"
    return bytes([len(prog)]) + prog + datastream


OPERANDS = {FEED: 2, FEEDALL: 0, SETINTERLACE: 1, SETCRC: 2, SETBENIGN: 1, SETLIMITS: 8,
            SETCHUNKCACHE: 4, SETCHUNKMALLOC: 4, RESUME: 1}


def decode(prog: bytes) -> list[bytes]:
    """The instructions of `prog` as bytes each, as Png.Oracle.Vm.decodeProgram reads them: it stops
    at END, at a byte that is no opcode and at an operand that is cut short."""
    out, pos = [], 0
    while pos < len(prog) and prog[pos] in OPERANDS and pos + 1 + OPERANDS[prog[pos]] <= len(prog):
        out.append(prog[pos:pos + 1 + OPERANDS[prog[pos]]])
        pos += 1 + OPERANDS[prog[pos]]
    return out


# ---------------------------------------------------------------------------------------------
# Datastreams (png-3.md section 5)

SIGNATURE = bytes([0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A])  # png-3.md section 5.2


def be32(*values: int) -> bytes:
    return b"".join(struct.pack(">I", v) for v in values)


def chunk(typ: bytes, data: bytes = b"", crc: int | None = None) -> bytes:
    """length, type, data, CRC over type and data (png-3.md section 5.3); `crc` overrides the CRC."""
    assert len(typ) == 4
    if crc is None:
        crc = zlib.crc32(typ + data) & 0xFFFFFFFF
    return be32(len(data)) + typ + data + be32(crc)


def bad_crc(typ: bytes, data: bytes = b"") -> bytes:
    """A chunk whose CRC is wrong."""
    return chunk(typ, data, (zlib.crc32(typ + data) & 0xFFFFFFFF) ^ 0x5A5A5A5A)


def ihdr(width: int, height: int, depth: int, color: int, interlace: int = 0) -> bytes:
    """An IHDR chunk (png-3.md section 11.2.1)."""
    return chunk(b"IHDR", be32(width, height) + bytes([depth, color, 0, 0, interlace]))


def iend() -> bytes:
    return chunk(b"IEND")


def adler32(data: bytes) -> bytes:
    return be32(zlib.adler32(data) & 0xFFFFFFFF)


def zlib_stored(raw: bytes) -> bytes:
    """A zlib stream of stored blocks (png-3.md section 10.1; RFC 1950, RFC 1951): the header, one
    block of at most 65535 bytes at a time, the Adler-32."""
    out = bytearray(b"\x78\x01")
    blocks = [raw[i:i + 0xFFFF] for i in range(0, len(raw), 0xFFFF)] or [b""]
    for i, block in enumerate(blocks):
        out += bytes([1 if i == len(blocks) - 1 else 0]) + struct.pack("<HH", len(block),
                                                                       len(block) ^ 0xFFFF)
        out += block
    return bytes(out) + adler32(raw)


# RFC 1951 section 3.2.5: the lengths 3 to 258 and the distances 1 to 32768 as a code, base value and
# number of extra bits
LENGTHS = [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 1), (13, 1),
           (15, 1), (17, 1), (19, 2), (23, 2), (27, 2), (31, 2), (35, 3), (43, 3), (51, 3),
           (59, 3), (67, 4), (83, 4), (99, 4), (115, 4), (131, 5), (163, 5), (195, 5), (227, 5),
           (258, 0)]
DISTANCES = [(1, 0), (2, 0), (3, 0), (4, 0), (5, 1), (7, 1), (9, 2), (13, 2), (17, 3), (25, 3),
             (33, 4), (49, 4), (65, 5), (97, 5), (129, 6), (193, 6), (257, 7), (385, 7), (513, 8),
             (769, 8), (1025, 9), (1537, 9), (2049, 10), (3073, 10), (4097, 11), (6145, 11),
             (8193, 12), (12289, 12), (16385, 13), (24577, 13)]


def deflate_fixed(raw: bytes) -> bytes:
    """`raw` as one final block of the fixed Huffman codes (RFC 1951 section 3.2.6), the longest
    earlier match at each position (greedy): a block with literals and matches, which the stored
    blocks of `zlib_stored` do not have."""
    out, acc, nbits = bytearray(), 0, 0

    def bits(value: int, count: int) -> None:  # data is packed starting at the low bit (3.1.1)
        nonlocal acc, nbits
        acc |= value << nbits
        nbits += count
        while nbits >= 8:
            out.append(acc & 0xFF)
            acc >>= 8
            nbits -= 8

    def code(value: int, count: int) -> None:  # a Huffman code goes from its high bit down
        bits(int(format(value, f"0{count}b")[::-1], 2), count)

    def symbol(sym: int) -> None:
        if sym < 144:
            code(0x30 + sym, 8)
        elif sym < 256:
            code(0x190 + sym - 144, 9)
        elif sym < 280:
            code(sym - 256, 7)
        else:
            code(0xC0 + sym - 280, 8)

    def index(table: list[tuple[int, int]], value: int) -> int:
        return max(i for i, (base, _) in enumerate(table) if base <= value)

    bits(1, 1)  # BFINAL
    bits(1, 2)  # BTYPE 01: fixed Huffman codes
    i = 0
    while i < len(raw):
        best, dist = 0, 0
        for j in range(max(0, i - 32768), i):
            n = 0
            while n < 258 and i + n < len(raw) and raw[j + n] == raw[i + n]:
                n += 1
            if n > best:
                best, dist = n, i - j
        if best < 3:
            symbol(raw[i])
            i += 1
            continue
        k = index(LENGTHS, best)
        symbol(257 + k)
        bits(best - LENGTHS[k][0], LENGTHS[k][1])
        k = index(DISTANCES, dist)
        code(k, 5)
        bits(dist - DISTANCES[k][0], DISTANCES[k][1])
        i += best
    symbol(256)
    if nbits:
        out.append(acc & 0xFF)
    return bytes(out)


def zlib_fixed(raw: bytes) -> bytes:
    """A zlib stream (RFC 1950) of one block of `deflate_fixed`."""
    return b"\x78\x9c" + deflate_fixed(raw) + adler32(raw)


def datastream(*chunks: bytes) -> bytes:
    return SIGNATURE + b"".join(chunks)


# Adam7 (png-3.md section 8.1): the pass p holds the pixels x = X0[p] + i * DX[p] of the rows
# y = Y0[p] + j * DY[p].
X0, DX, Y0, DY = (0, 4, 0, 2, 0, 1, 0), (8, 8, 4, 4, 2, 2, 1), (0, 0, 4, 0, 2, 0, 1), \
    (8, 8, 8, 4, 4, 2, 2)


def pixel(x: int, y: int, k: int = 0) -> int:
    """The sample k of the pixel (x, y): a fixed pattern, which gives the 2x2 image of
    checks/oracle/vm.lean its 16, 32, 48 and 64."""
    return (16 * (1 + x + 2 * y) + 37 * k) & 0xFF


def scanlines(width: int, height: int, channels: int, interlace: int = 0,
              filters: tuple[int, ...] = (0,)) -> bytes:
    """The decompressed image data of an 8-bit image: for each scanline of each pass (png-3.md
    section 7.3, section 9), a filter type and the samples. `filters` are used in turn; the samples
    are filtered with type 0 only, so they are not the filter's inverse unless the type is 0:
    a seed that wants to show a filter chooses the data."""
    passes = [(0, 1, 0, 1)] if interlace == 0 else list(zip(X0, DX, Y0, DY))
    out = bytearray()
    row = 0
    for x0, dx, y0, dy in passes:
        xs = range(x0, width, dx)
        for y in range(y0, height, dy):
            if len(xs) == 0:
                continue
            out.append(filters[row % len(filters)])
            row += 1
            for x in xs:
                out += bytes(pixel(x, y, k) for k in range(channels))
    return bytes(out)


def idat_chunks(z: bytes, sizes: tuple[int, ...] = ()) -> list[bytes]:
    """The zlib stream `z` as IDAT chunks of the sizes `sizes`, the rest in the last."""
    parts, rest = [], z
    for size in sizes:
        parts.append(rest[:size])
        rest = rest[size:]
    parts.append(rest)
    return [chunk(b"IDAT", p) for p in parts]


def gray_image(width: int, height: int, interlace: int = 0, *, sizes: tuple[int, ...] = (),
               trailer: bytes = b"", compress: bool = False,
               filters: tuple[int, ...] = (0,)) -> bytes:
    """An 8-bit grey datastream: IHDR, IDAT (in chunks of the sizes `sizes`, the rest in the last;
    one chunk by default), IEND. The zlib stream is stored blocks, or fixed Huffman codes
    (`compress`); `trailer` follows it, inside the IDAT. `filters` are the filter types of the rows."""
    raw = scanlines(width, height, 1, interlace, filters)
    z = (zlib_fixed(raw) if compress else zlib_stored(raw)) + trailer
    return datastream(ihdr(width, height, 8, 0, interlace), *idat_chunks(z, sizes), iend())


# ---------------------------------------------------------------------------------------------
# What checks/oracle/vm.lean has (the encoders and the images are compared with it by `--check`)

def lean_list(name: str) -> list[int]:
    """The numbers of `def NAME : List UInt8 := [...]` in checks/oracle/vm.lean."""
    text = VM_LEAN.read_text(encoding="utf-8")
    m = re.search(r"def\s+" + re.escape(name) + r"\s*:\s*List UInt8\s*:=\s*\[([^\]]*)\]", text)
    if m is None:
        raise SystemExit(f"vmprog: no `def {name} : List UInt8` in {VM_LEAN}")
    return [int(v) for v in re.findall(r"\d+", m.group(1))]


BASE = bytes(lean_list("baseList")) if VM_LEAN.exists() else b""
INTERLACED = bytes(lean_list("interlacedList")) if VM_LEAN.exists() else b""


# ---------------------------------------------------------------------------------------------
# The seeds

def gray_icc_profile() -> bytes:
    """An ICC profile that png_icc_check_length, png_icc_check_header and png_icc_check_tag_table
    accept without a warning in a grayscale image (png.c:1593-1840): the header of 128 bytes and a
    tag count of 0."""
    profile = bytearray(132)
    profile[0:4] = be32(len(profile))
    profile[12:16] = b"mntr"
    profile[16:20] = b"GRAY"
    profile[20:24] = b"XYZ "
    profile[36:40] = b"acsp"
    profile[68:80] = be32(0x0000F6D6, 0x00010000, 0x0000D32D)  # D50
    return bytes(profile)


def seeds() -> dict[str, bytes]:
    """The harness inputs of fuzz/seeds/push_vm/, by name."""
    gray2 = BASE  # the 2x2 image of checks/oracle/vm.lean, which gray_image(2, 2) makes too
    assert gray_image(2, 2) == gray2
    gray3i = INTERLACED  # its 3x3 Adam7 image
    z2 = zlib_stored(scanlines(2, 2, 1))
    out: dict[str, bytes] = {}

    def add(name: str, prog: bytes, stream: bytes) -> None:
        out[name] = harness_input(prog, stream)

    # The same image in different pieces: whole, a byte at a time, the signature and two bytes of
    # the IHDR's header and then pieces that cut the header elsewhere, the zlib header, and five
    # IDAT chunks with payload lengths 0, 5, 0, 4 and 8 (png-3.md §11.2.3).
    add("whole-gray2", program(feedall()), gray2)
    add("bytes-gray2", program(*chunked(1, len(gray2))), gray2)
    add("pieces-header", program(feed(10), feed(3), feed(0), feed(4), feed(1), feedall()), gray2)
    add("pieces-zlib-header", program(feed(8 + 25 + 8 + 1), feed(1), feed(0), feed(5), feed(3),
                                      feedall()), gray2)
    split_idat = gray_image(2, 2, sizes=(0, 5, 0, 4))
    add("bytes-idat-chunks", program(*bytewise(len(split_idat))), split_idat)

    # A wrong Adler-32 in the IDAT that completes the image: whole, and a byte at a time.
    adler = datastream(ihdr(2, 2, 8, 0), chunk(b"IDAT", z2[:-4] + bytes([18, 52, 86, 120])), iend())
    add("adler-whole", program(feedall()), adler)
    add("adler-bytes", program(*bytewise(len(adler))), adler)

    # Bytes after the end of the zlib stream, in the same IDAT: one warning for each call.
    extra = gray_image(2, 2, trailer=bytes([120, 121, 122]))
    add("extra-whole", program(feedall()), extra)
    add("extra-bytes", program(*bytewise(len(extra))), extra)

    # The Adam7 image, as stored and expanded, in one piece and in pieces of 3; one of 5x5; and an
    # image that is not interlaced.
    five = gray_image(5, 5, 1)
    add("interlaced-plain", program(feedall()), gray3i)
    add("interlaced-handled", program(setinterlace(), feedall()), gray3i)
    add("interlaced-handled-pieces", program(setinterlace(), *chunked(3, len(gray3i))), gray3i)
    add("interlaced-5x5", program(setinterlace(), *bytewise(len(five))), five)
    add("interlace-not-needed", program(setinterlace(), feedall()), gray2)

    # An IDAT after another chunk: the info callback runs a second time (an error with benign
    # errors off).
    late = datastream(ihdr(2, 2, 8, 0), chunk(b"IDAT", z2), chunk(b"prVt", b"between"),
                      chunk(b"IDAT", b"xyz"), iend())
    add("late-idat", program(feedall()), late)
    add("late-idat-bytes", program(*bytewise(len(late))), late)
    add("late-idat-strict", program(setbenign(False), feedall()), late)

    # SETCRC with each action, on a wrong CRC in an ancillary chunk and in the IDAT; and SETCRC after
    # the IHDR (the signature and the IHDR are 33 bytes).
    crc = datastream(ihdr(2, 2, 8, 0), bad_crc(b"prVt", b"private data"), bad_crc(b"IDAT", z2),
                     iend())
    for action, name in enumerate(("default", "error-quit", "warn-discard", "warn-use",
                                   "quiet-use", "no-change")):
        add(f"crc-{name}", program(setcrc(action, action), feedall()), crc)
    add("crc-mid-stream", program(feed(33), setcrc(3, 3), feedall()), crc)
    # The first feed ends at the tEXt CRC (png-3.md §5.3, §11.3.3.2). SETCRC then warns without
    # a chunk-name prefix (pngrtran.c:65-67), so the warning stays in the trace.
    through_text = datastream(ihdr(2, 2, 8, 0), chunk(b"tEXt", b"Title\0one"))
    add("crc-warning-after-text",
        program(feed(len(through_text)), setcrc(CRC_WARN_DISCARD, CRC_DEFAULT), feedall()),
        through_text + chunk(b"IDAT", z2) + iend())

    # The image is 2x2. A cache limit of 1 skips both tEXt chunks (pngrutil.c:2394-2408).
    # The 48-byte tEXt payload exceeds the malloc limit. With benign errors off, the bad Adler-32
    # raises an error.
    add("limits-tiny", program(setlimits(1, 1), feedall()), gray2)
    add("limits-height", program(setlimits(2, 1), feedall()), gray2)
    two = datastream(ihdr(2, 2, 8, 0), chunk(b"tEXt", b"Title\0one"), chunk(b"tEXt", b"Author\0two"),
                     chunk(b"IDAT", z2), iend())
    add("chunkcache-1", program(setchunkcache(1), feedall()), two)
    big = datastream(ihdr(2, 2, 8, 0), chunk(b"tEXt", b"Comment\0" + b"x" * 40),
                     chunk(b"IDAT", z2), iend())
    add("chunkmalloc-16", program(setchunkmalloc(16), feedall()), big)
    add("benign-off", program(setbenign(False), feedall()), adler)

    # An error ends the run; with RESUME the program goes on feeding libpng (outside its contract);
    # a stream that is no PNG.
    junk = datastream(ihdr(2, 2, 8, 0), chunk(b"ABCD", b"critical"), chunk(b"IDAT", z2), iend())
    add("error-stops", program(feedall()), junk)
    add("resume-after-error", program(resume(), feed(60), feedall()), junk)
    add("resume-crc", program(resume(), feed(60), feed(30), feedall()), crc)
    add("not-png", program(feedall()), b"hello wo")

    # What the end event holds: a palette and tRNS. A block of fixed Huffman codes. All five filter
    # types, with no CRC errors, so that a mutated IDAT is read. Chunks whose warnings the
    # comparison drops. Data after IEND.
    palette = [bytes(e) for e in ((255, 0, 0), (0, 255, 0), (0, 0, 255), (9, 9, 9))]
    pal = datastream(ihdr(4, 2, 8, 3), chunk(b"PLTE", b"".join(palette)),
                     chunk(b"tRNS", bytes([0, 128, 255])),
                     chunk(b"IDAT", zlib_stored(bytes([0, 0, 1, 2, 3, 0, 3, 2, 1, 0]))), iend())
    add("palette-trns", program(*bytewise(len(pal))), pal)
    packed = gray_image(32, 16, compress=True)
    add("compressed", program(*chunked(16, len(packed))), packed)
    filtered = gray_image(8, 5, filters=(0, 1, 2, 3, 4))
    add("filters-quiet-crc", program(setcrc(4, 4), *chunked(5, len(filtered))), filtered)
    skipped = datastream(ihdr(2, 2, 8, 0), chunk(b"gAMA", be32(45455)), chunk(b"gAMA", be32(45455)),
                         bad_crc(b"tEXt", b"Title\0x"), chunk(b"cHRM", bytes(32)),
                         chunk(b"IDAT", z2), iend())
    add("skipped-chunks", program(feedall()), skipped)
    # What the comparison does with the skipped chunks. First three inputs the fuzzer found when it
    # dropped libpng's warnings by their prefix and compared all errors: an error of zlib's in a zTXt
    # with benign errors off, and two sPLT whose warning has no prefix (pngrutil.c:1635).
    out["skipped-found-ztxt-error"] = base64.b64decode(
        "SQQEBAEFAAEFAAEFAAEFAAENAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAEFAAUABQABAQEF"
        "AQAABQEFAAEFAACJUE5HDQoaCgAAAA1JSERSAAAACAAAAAUIAAAAAF368okAAAA0elRYdElENgAAAAAAAAAB"
        "CwsLCwsLCwsLCwsLCwsLCwsLCwslCwsLCwsLCwsLCwv4AAAAAElEQVQwrwYeAAAABUlEQVR4AQEGAGoKWBMA"
        "AAAASURBVDWvBh4AAAAESURBVPn/ABCyYpqjAAAACElEQVQgADBAAXYAoQKmgMwAAAALCwtbQFBgcICQoAJQ"
        "YHCAkKBQ8gFG")
    out["skipped-found-splt-length"] = base64.b64decode(
        "BQQEBAIAiVBORw0KGgoAAAANSUhEUgAAAL8AAAACCAAAAABX3VL4AAAADHNQTFQ6IAAAQQwMDAwMDAwMCAAA"
        "AABX3XRlIAUEZGF0")
    out["skipped-found-splt-last"] = base64.b64decode(
        "BQQEBAIAiVBORw0KGgoAAAANSUhEUgAAAL8AAAACCAAAAABX3VL4AAAAHHNQTFQAAAC/AAAAAggAAAAAV91S"
        "+AAAABxpVFh0AAAAAAAAAAAAAARnQU1B/96wjwv8AAAw8AT///8=")
    idat = chunk(b"IDAT", z2)
    head = ihdr(2, 2, 8, 0)
    bad_gamma, gamma = chunk(b"gAMA", be32(0x80000000)), chunk(b"gAMA", be32(45455))
    # A warning of a png_set_ function (pngset.c:1170), dropped; and one of SETCRC's in the middle of
    # a tEXt, which is about no chunk and is compared.
    add("skipped-set-warning", program(feedall()),
        datastream(head, chunk(b"tIME", bytes(7)), idat, iend()))
    text = datastream(head, chunk(b"tEXt", b"Title\0one"), idat, iend())
    add("skipped-setcrc-inside", program(feed(8 + 25 + 8 + 3), setcrc(CRC_WARN_DISCARD, CRC_DEFAULT),
                                         feedall()), text)
    # A warning about a tRNS right after a tEXt: the oracle models tRNS, so it is compared.
    add("skipped-then-trns-warning", program(feedall()),
        datastream(head, chunk(b"tEXt", b"Title\0one"), chunk(b"tRNS", bytes(3)), idat, iend()))
    # Unmodelled errors: the handler of gAMA rejects the value (pngrutil.c:1123-1127), with RESUME
    # after it; the handler of iCCP finds 40 bytes `too short` (pngrutil.c:1360-1365); and, with
    # benign errors on for the first gAMA only, the second is a duplicate for the oracle alone.
    add("skipped-error-resume", program(resume(), setbenign(False), feed(60), feedall()),
        datastream(head, bad_gamma, idat, iend()))
    add("skipped-iccp-handler-short", program(setbenign(False), feedall()),
        datastream(head, chunk(b"iCCP", b"name\0\0" + bytes(34)), idat, iend()))
    add("skipped-oracle-duplicate", program(feed(8 + 25 + 16), setbenign(False), feedall()),
        datastream(head, bad_gamma, gamma, idat, iend()))
    # Errors in a skipped chunk that both sides raise: what png_handle_chunk checks
    # (pngrutil.c:3142-3193), and the CRC, after which RESUME goes on.
    add("skipped-iccp-table-short", program(setbenign(False), feedall()),
        datastream(head, chunk(b"iCCP", b"name\0\0"), idat, iend()))
    # A wrong CRC in an iCCP with a good profile only warns, and libpng counts the chunk
    # (pngrutil.c:1466), the oracle does not: the second is a duplicate for libpng alone.
    iccp = b"gray\0\0" + zlib_stored(gray_icc_profile())
    add("skipped-iccp-crc-counted", program(setbenign(False), feedall()),
        datastream(head, bad_crc(b"iCCP", iccp), chunk(b"iCCP", iccp), idat, iend()))
    add("skipped-both-duplicate", program(setbenign(False), feedall()),
        datastream(head, gamma, gamma, idat, iend()))
    add("skipped-out-of-place", program(setbenign(False), feedall()),
        datastream(head, idat, gamma, iend()))
    add("skipped-crc-error", program(resume(), setcrc(CRC_DEFAULT, CRC_ERROR_QUIT), feed(60),
                                     feedall()),
        datastream(head, bad_crc(b"tEXt", b"Title\0one"), idat, iend()))
    # Errors that are not about the skipped chunk whose name libpng holds: the length of the header
    # after a tEXt (pngrutil.c:45-46), and an IDAT that ends too soon before one (pngpread.c:425).
    add("skipped-then-bad-length", program(feedall()),
        datastream(head, chunk(b"tEXt", b"Title\0one"), be32(0x80000000) + b"IDAT"))
    add("skipped-after-short-idat", program(feedall()),
        datastream(head, chunk(b"IDAT", z2[:5]), chunk(b"tEXt", b"Title\0one"), iend()))
    trailing = datastream(ihdr(2, 2, 8, 0), chunk(b"IDAT", z2), iend(), b"trailing garbage",
                          chunk(b"IEND"))
    add("iend-trailing", program(feed(90), feed(5), feedall()), trailing)
    return out


# ---------------------------------------------------------------------------------------------
# Writing and checking

def write_seeds() -> int:
    SEED_DIR.mkdir(parents=True, exist_ok=True)
    wanted = seeds()
    for stale in SEED_DIR.glob("*.bin"):
        if stale.stem not in wanted:
            stale.unlink()
    for name, data in wanted.items():
        (SEED_DIR / f"{name}.bin").write_bytes(data)
    print(f"vmprog: wrote {len(wanted)} seeds to {SEED_DIR}")
    return 0


def check() -> int:
    problems = []
    # The encoders against the #guards of checks/oracle/vm.lean.
    if program(feed(5), feedall()) != bytes([0x01, 5, 0, 0x02, 0x00]):
        problems.append("FEED 5, FEEDALL does not encode as the guard of checks/oracle/vm.lean")
    if program(setinterlace(), feed(258)) != bytes([0x03, 1, 0x01, 2, 1, 0x00]):
        problems.append("SETINTERLACE, FEED 258 does not encode as the guard")
    prog = [setcrc(3, 4), setbenign(False), setlimits(7, 9), resume(), setchunkcache(5),
            setchunkmalloc(99), feed(1)]
    if decode(program(*prog)) != prog:
        problems.append("decode(program(...)) is not the program")
    if decode(bytes([0x01, 5, 0, 0xEE, 0x02])) != [feed(5)]:
        problems.append("decode does not stop at a byte that is no opcode")
    if decode(bytes([0x06, 1, 0, 0, 0, 2, 0, 0])) != []:
        problems.append("decode does not stop at an operand that is cut short")
    if chunked(2, 5) != [feed(2)] * 3 or chunked(1, 0) != []:
        problems.append("chunked 2 5, chunked 1 0 differ from the guard")
    # The zlib streams made here against zlib's own reading of them.
    for raw in (b"", b"a", b"abcabcabcabc", bytes(range(256)) * 3, scanlines(32, 16, 1), bytes(3000)):
        if zlib.decompress(zlib_fixed(raw)) != raw or zlib.decompress(zlib_stored(raw)) != raw:
            problems.append(f"zlib does not read back a stream of {len(raw)} bytes")
    # The committed seeds against the generator.
    wanted = seeds()
    have = {p.stem: p for p in SEED_DIR.glob("*.bin")} if SEED_DIR.is_dir() else {}
    for name in sorted(wanted.keys() - have.keys()):
        problems.append(f"{name}.bin is missing (run vmprog.py)")
    for name in sorted(have.keys() - wanted.keys()):
        problems.append(f"{name}.bin is not a seed vmprog.py writes")
    for name, path in sorted(have.items()):
        if name in wanted and path.read_bytes() != wanted[name]:
            problems.append(f"{name}.bin differs from what vmprog.py writes")
    for name, data in sorted(wanted.items()):
        if len(data) > MAX_SIZE:
            problems.append(f"{name}: {len(data)} bytes, over {MAX_SIZE}")
    for p in problems:
        print(f"vmprog: {p}")
    print(f"vmprog: {'ok' if not problems else f'{len(problems)} problem(s)'} ({len(wanted)} seeds)")
    return 1 if problems else 0


def main() -> int:
    if sys.argv[1:] == ["--check"]:
        return check()
    if sys.argv[1:]:
        print(__doc__)
        return 2
    return write_seeds()


if __name__ == "__main__":
    sys.exit(main())
