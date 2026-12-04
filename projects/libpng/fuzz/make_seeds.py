#!/usr/bin/env python3
"""Generates the seed corpus fuzz/seeds/png/ (committed), and checks that the committed files are
what this script writes.

    python3 projects/libpng/fuzz/make_seeds.py           write the seeds (removes stale .png files)
    python3 projects/libpng/fuzz/make_seeds.py --check   regenerate in memory; fail if a committed
                                                          file differs, is missing or is extra, if a
                                                          file is over 4 kB, or if the table below
                                                          disagrees with the files

Python 3 standard library only (`zlib`, `struct`). Deterministic: the pixels come from a fixed
generator and the compressed bytes from zlib, so the files depend on the zlib build (the project's
image has zlib 1.2.13; `--check` after a zlib upgrade may need a rewrite).

fuzz/corpus/seed/ holds the 191 PNG files of upstream/; these seeds cover what those do not, and
both directories are what the `read` and `decoder` campaigns (plan/fuzz.toml) start from. Each file
is named `kind-detail.png` and is at most 4 kB: libFuzzer mutates seeds, it does not need big ones.

The kinds, with the number of files of each (`--check` compares these counts with the files):

  color-      90  every valid colour type / bit depth pair (png-3.md section 11.2.1, Table 12: 0 with
                  1 2 4 8 16, 2 with 8 16, 3 with 1 2 4 8, 4 and 6 with 8 16; 15 pairs) x plain and
                  Adam7 (section 8) x sizes 1x1, 3x5, 17x9 (some Adam7 passes are empty). Each file
                  uses one of the 15 (level, strategy) pairs below, rotating, and filter type
                  (row + k) mod 5 on its rows (section 9), so files of 5 or more rows have all five
  zlib-       31  one 17x9 RGB8 image at levels 0, 1, 9 x strategies Z_DEFAULT_STRATEGY, Z_FILTERED,
                  Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED, plain and Adam7, and a sync-flushed one
                  (a stream of several deflate blocks)
  palette-    17  PLTE shorter than 2^bitDepth (1, 2, 4, 8 bits), full 8-bit PLTE, tRNS shorter than
                  PLTE, bKGD index, and a PLTE in RGB and RGBA images (section 11.2.2)
  trns-        7  tRNS in grey (5 depths) and RGB (2 depths) images (section 11.3.1.1)
  bkgd-       11  bKGD in grey, grey+alpha, RGB and RGBA images (section 11.3.4.1)
  chunk-      16  each ancillary chunk of section 11.3 once: gAMA cHRM sRGB iCCP sBIT tEXt zTXt iTXt
                  hIST pHYs sPLT tIME eXIf cICP mDCV cLLI
  apng-        2  acTL, fcTL, fdAT (section 11.3.6): the default image is a frame, or is not
  idat-        8  the same image with its IDAT in one chunk, in many, with empty chunks between,
                  with ancillary chunks between (section 11.2.3 says IDATs are consecutive, so
                  that one is out of order), split inside the zlib header and Adler-32, and with
                  unused bytes after the zlib stream: at the end of the final IDAT, in an IDAT that
                  another follows, in an IDAT of their own (section 11.2.3: a decoder should ignore
                  them)
  trailing-    2  bytes after IEND, and a whole chunk after IEND
  witness-    42  the 21 quirk witnesses of checks/spec/quirks.lean (`def w<Name> : List UInt8`),
                  `witness-<field>.png` as is and `witness-<field>-fixed.png` with the rule it
                  breaks obeyed (what the standard says; a valid file, fresh CRCs)
  trunc-      32  every prefix of a small valid file at each chunk boundary and inside the signature,
                  PLTE, IDAT and IEND, and at every byte inside the IHDR
  badsig-      4  wrong signature
  badcrc-      5  wrong CRC in IHDR, PLTE, IDAT, an ancillary chunk and IEND
  ihdr-       49  an IHDR with each field invalid in turn (section 11.2.1), width or height 0,
                  1000001 (libpng's default limit is 1,000,000), 2^31 - 1, 2^31 and 2^32 - 1,
                  and a length other than 13
  order-       8  a first chunk that is not IHDR (IDAT, PLTE, tEXt, IEND), a duplicate IHDR, an IDAT
                  before PLTE, a missing IDAT and a missing PLTE (section 5.6)
  badzlib-    10  a wrong zlib header (check bits, method, window, preset dictionary), a wrong
                  Adler-32, a stored block with a wrong NLEN, a missing stream (section 10.1)
  data-        8  more image data than the image holds, and less, in rows and in bytes; a filter
                  type above 4 (section 9.1)
"""

from __future__ import annotations

import re
import struct
import sys
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEEDS = HERE / "seeds" / "png"
QUIRKS = HERE.parent / "checks" / "spec" / "quirks.lean"
MAX_SIZE = 4096

SIGNATURE = bytes([0x89, 0x50, 0x4E, 0x47, 0x0D, 0x0A, 0x1A, 0x0A])  # png-3.md section 5.2


# ---------------------------------------------------------------------------------------------
# Chunks and datastreams (png-3.md section 5.3)

def crc32(data: bytes) -> int:
    return zlib.crc32(data) & 0xFFFFFFFF


def chunk(typ: bytes, data: bytes = b"", crc: int | None = None) -> bytes:
    """length, type, data, CRC over type and data (png-3.md section 5.3); `crc` overrides it."""
    assert len(typ) == 4
    if crc is None:
        crc = crc32(typ + data)
    return struct.pack(">I", len(data)) + typ + data + struct.pack(">I", crc)


def be32(*values: int) -> bytes:
    return b"".join(struct.pack(">I", v) for v in values)


def be16(*values: int) -> bytes:
    return b"".join(struct.pack(">H", v) for v in values)


def ihdr(w: int, h: int, bd: int, ct: int, comp: int = 0, filt: int = 0, il: int = 0) -> bytes:
    """An IHDR chunk (png-3.md section 11.2.1)."""
    return chunk(b"IHDR", be32(w, h) + bytes([bd, ct, comp, filt, il]))


def iend() -> bytes:
    return chunk(b"IEND")


def datastream(*chunks: bytes) -> bytes:
    return SIGNATURE + b"".join(chunks)


def split(data: bytes, size: int) -> list[bytes]:
    return [data[i:i + size] for i in range(0, len(data), size)]


# ---------------------------------------------------------------------------------------------
# The image model: colour types, pixels, interlacing, filtering

CHANNELS = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
# png-3.md section 11.2.1, Table 12: the allowed bit depths of each colour type
DEPTHS = {0: (1, 2, 4, 8, 16), 2: (8, 16), 3: (1, 2, 4, 8), 4: (8, 16), 6: (8, 16)}
CT_NAME = {0: "gray", 2: "rgb", 3: "palette", 4: "graya", 6: "rgba"}
SIZES = ((1, 1), (3, 5), (17, 9))

# png-3.md section 8.1: (x start, y start, x step, y step) of the seven Adam7 passes
ADAM7 = ((0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2),
         (0, 1, 1, 2))

# the 15 (level, strategy) pairs, rotating over the colour seeds
STRATEGIES = (("default", zlib.Z_DEFAULT_STRATEGY), ("filtered", zlib.Z_FILTERED),
              ("huffman", zlib.Z_HUFFMAN_ONLY), ("rle", zlib.Z_RLE), ("fixed", zlib.Z_FIXED))
LEVELS = (0, 1, 9)
COMPRESSIONS = [(lv, name, st) for lv in LEVELS for (name, st) in STRATEGIES]


def deflate(data: bytes, level: int = 9, strategy: int = zlib.Z_DEFAULT_STRATEGY,
            wbits: int = 15) -> bytes:
    """A zlib datastream (png-3.md section 10.1)."""
    c = zlib.compressobj(level, zlib.DEFLATED, wbits, 8, strategy)
    return c.compress(data) + c.flush()


def palette_size(bd: int) -> int:
    """Entries of the PLTE of the colour seeds: all of 2^bd for bd <= 4, 16 for bd 8."""
    return min(1 << bd, 16)


class Rng:
    """A fixed linear congruential generator: the same pixels on every run."""

    def __init__(self, seed: int) -> None:
        self.s = seed & 0xFFFFFFFF

    def next(self, n: int) -> int:
        self.s = (self.s * 1664525 + 1013904223) & 0xFFFFFFFF
        return (self.s >> 8) % n


def pixels(w: int, h: int, bd: int, ct: int, npal: int = 0) -> list[list[list[int]]]:
    """pixels[y][x] = the samples of that pixel: a gradient with some noise, deterministic."""
    rng = Rng(ct * 31 + bd * 7 + w * 3 + h)
    top = (1 << bd) - 1
    out = []
    for y in range(h):
        row = []
        for x in range(w):
            if ct == 3:
                row.append([(x * 3 + y * 5 + rng.next(2)) % npal])
            else:
                row.append([(x * (top // max(w, 2) + 1) + y * (top // max(h, 2) + 3) + c * 37 * (top // 255 + 1)
                             + rng.next(4)) & top for c in range(CHANNELS[ct])])
        out.append(row)
    return out


def pack_row(samples: list[int], bd: int) -> bytes:
    """The samples of a scanline, most significant bit first, padded to a byte (png-3.md 7.2)."""
    if bd == 16:
        return b"".join(struct.pack(">H", s) for s in samples)
    if bd == 8:
        return bytes(samples)
    out = bytearray()
    acc = nbits = 0
    for s in samples:
        acc = (acc << bd) | s
        nbits += bd
        if nbits == 8:
            out.append(acc)
            acc = nbits = 0
    if nbits:
        out.append(acc << (8 - nbits))
    return bytes(out)


def passes(w: int, h: int, il: int) -> list[tuple[int, int, int, int, int, int]]:
    """The non-empty passes as (width, height, x start, y start, x step, y step)."""
    if il == 0:
        return [(w, h, 0, 0, 1, 1)]
    out = []
    for (x0, y0, dx, dy) in ADAM7:
        pw = (w - x0 + dx - 1) // dx if w > x0 else 0
        ph = (h - y0 + dy - 1) // dy if h > y0 else 0
        if pw > 0 and ph > 0:
            out.append((pw, ph, x0, y0, dx, dy))
    return out


def paeth(a: int, b: int, c: int) -> int:
    """png-3.md section 9.4."""
    p = a + b - c
    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    return b if pb <= pc else c


def filter_row(ft: int, row: bytes, prev: bytes, bpp: int) -> bytes:
    """The filtered scanline of filter type `ft` (png-3.md section 9.2)."""
    out = bytearray()
    for i, x in enumerate(row):
        a = row[i - bpp] if i >= bpp else 0
        b = prev[i]
        c = prev[i - bpp] if i >= bpp else 0
        if ft == 0:
            v = x
        elif ft == 1:
            v = x - a
        elif ft == 2:
            v = x - b
        elif ft == 3:
            v = x - (a + b) // 2
        else:
            v = x - paeth(a, b, c)
        out.append(v & 0xFF)
    return bytes(out)


def raw_data(w: int, h: int, bd: int, ct: int, il: int, k: int = 0, npal: int = 0,
             pix: list[list[list[int]]] | None = None) -> bytes:
    """The filtered image data (before compression): each scanline preceded by its filter type,
    which is (row number + k) mod 5, the row numbers counting over all the passes."""
    pix = pix or pixels(w, h, bd, ct, npal)
    bpp = max(1, bd * CHANNELS[ct] // 8)
    out = bytearray()
    n = 0
    for (pw, ph, x0, y0, dx, dy) in passes(w, h, il):
        prev = bytes(len(pack_row([0] * (pw * CHANNELS[ct]), bd)))
        for j in range(ph):
            samples = [s for i in range(pw) for s in pix[y0 + j * dy][x0 + i * dx]]
            row = pack_row(samples, bd)
            ft = (n + k) % 5
            out.append(ft)
            out += filter_row(ft, row, prev, bpp)
            prev = row
            n += 1
    return bytes(out)


def plte(n: int, seed: int = 1) -> bytes:
    """A PLTE chunk of n entries (png-3.md section 11.2.2)."""
    rng = Rng(seed)
    return chunk(b"PLTE", bytes(rng.next(256) for _ in range(3 * n)))


def idats(stream: bytes, size: int | None = None) -> list[bytes]:
    """IDAT chunks holding `stream`, in one chunk or in chunks of `size` bytes."""
    return [chunk(b"IDAT", p) for p in (split(stream, size) if size else [stream])]


class Spec:
    """One image: dimensions, colour type, depth, interlace, and how it is stored."""

    def __init__(self, w: int, h: int, bd: int, ct: int, il: int = 0, level: int = 9,
                 strategy: int = zlib.Z_DEFAULT_STRATEGY, k: int = 0, npal: int | None = None):
        self.w, self.h, self.bd, self.ct, self.il = w, h, bd, ct, il
        self.level, self.strategy, self.k = level, strategy, k
        self.npal = npal if npal is not None else (palette_size(bd) if ct == 3 else 0)

    def raw(self) -> bytes:
        return raw_data(self.w, self.h, self.bd, self.ct, self.il, self.k, self.npal)

    def stream(self) -> bytes:
        return deflate(self.raw(), self.level, self.strategy)

    def header(self) -> bytes:
        return ihdr(self.w, self.h, self.bd, self.ct, 0, 0, self.il)

    def png(self, before: list[bytes] = (), idat_size: int | None = None,
            after: list[bytes] = (), plte_chunk: bool | None = None) -> bytes:
        """IHDR, [PLTE], `before`, IDATs, `after`, IEND."""
        mid = [plte(self.npal)] if (self.ct == 3 if plte_chunk is None else plte_chunk) else []
        return datastream(self.header(), *mid, *before, *idats(self.stream(), idat_size), *after,
                          iend())


# ---------------------------------------------------------------------------------------------
# The seeds, kind by kind

Seeds = dict[str, bytes]


def add(seeds: Seeds, name: str, data: bytes) -> None:
    assert name.endswith(".png") and name not in seeds, name
    seeds[name] = data


def colour_seeds(seeds: Seeds) -> None:
    i = 0
    for ct in sorted(DEPTHS):
        for bd in DEPTHS[ct]:
            for il in (0, 1):
                for (w, h) in SIZES:
                    level, _, strategy = COMPRESSIONS[i % len(COMPRESSIONS)]
                    s = Spec(w, h, bd, ct, il, level, strategy, k=i)
                    add(seeds, f"color-{CT_NAME[ct]}{bd}-{'adam7' if il else 'plain'}-{w}x{h}.png",
                        s.png())
                    i += 1


def zlib_seeds(seeds: Seeds) -> None:
    for il in (0, 1):
        for level, name, strategy in COMPRESSIONS:
            s = Spec(17, 9, 8, 2, il, level, strategy)
            add(seeds, f"zlib-level{level}-{name}-{'adam7' if il else 'plain'}.png", s.png())
    s = Spec(17, 9, 8, 2)
    c = zlib.compressobj(9)
    stream = b"".join(c.compress(r) + c.flush(zlib.Z_SYNC_FLUSH) for r in split(s.raw(), 52))
    add(seeds, "zlib-syncflush-rows.png", datastream(s.header(), *idats(stream + c.flush()), iend()))


def palette_seeds(seeds: Seeds) -> None:
    for bd in (1, 2, 4, 8):
        n = {1: 1, 2: 3, 4: 15, 8: 200}[bd]  # shorter than 2^bd
        s = Spec(5, 4, bd, 3, 0, npal=n)
        add(seeds, f"palette-short-{bd}.png", s.png())
        full = Spec(5, 4, bd, 3, 0, npal=min(n, 4))
        add(seeds, f"palette-trns-{bd}.png",
            full.png(before=[chunk(b"tRNS", bytes([0x00, 0x80, 0xFF][:min(n, 3)]))]))
        add(seeds, f"palette-bkgd-{bd}.png", full.png(before=[chunk(b"bKGD", bytes([full.npal - 1]))]))
    add(seeds, "palette-full-8.png", Spec(17, 9, 8, 3, 1, npal=256).png())
    # a PLTE in a truecolour image is a suggested palette (png-3.md section 11.2.2)
    for ct in (2, 6):
        for bd in (8, 16):
            s = Spec(3, 5, bd, ct)
            add(seeds, f"palette-in-{CT_NAME[ct]}{bd}.png", s.png(before=[plte(7)], plte_chunk=False))


def sample_value(s: Spec) -> list[int]:
    """The first pixel's samples: a tRNS / bKGD colour that occurs in the image."""
    return pixels(s.w, s.h, s.bd, s.ct, s.npal)[0][0]


def trns_bkgd_seeds(seeds: Seeds) -> None:
    for (ct, bd) in [(0, d) for d in DEPTHS[0]] + [(2, 8), (2, 16)]:
        s = Spec(5, 4, bd, ct)
        v = sample_value(s)[:CHANNELS[ct]]
        add(seeds, f"trns-{CT_NAME[ct]}{bd}.png", s.png(before=[chunk(b"tRNS", be16(*v))]))
    for (ct, bd) in [(0, d) for d in DEPTHS[0]] + [(2, 8), (2, 16), (4, 8), (4, 16), (6, 8), (6, 16)]:
        s = Spec(5, 4, bd, ct)
        v = sample_value(s)[:3 if ct in (2, 6) else 1]
        add(seeds, f"bkgd-{CT_NAME[ct]}{bd}.png", s.png(before=[chunk(b"bKGD", be16(*v))]))


def icc_profile() -> bytes:
    """A 364-byte ICC profile of colour space GRAY (a 128-byte header, a tag table of one entry,
    the 20-byte `wtpt` tag it points to, and 200 bytes of padding), which libpng accepts without
    a warning: the length at 0 (png.c:1626-1628), 'acsp' at 36 (png.c:1669-1671), the D50
    illuminant at 68 (png.c:1680-1682), a tag inside the profile (png.c:1824-1826).
    The iCCP chunk must be longer than 81 bytes plus LZ77Min, or libpng calls it too short
    (pngrutil.c:1359-1364): the padding is noise and the stream is stored."""
    h = bytearray(128)
    h[0:4] = be32(364)
    h[8:12] = bytes([4, 0x20, 0, 0])
    h[12:16] = b"mntr"
    h[16:20] = b"GRAY"
    h[20:24] = b"XYZ "
    h[36:40] = b"acsp"
    h[68:80] = be32(0xF6D6, 0x10000, 0xD32D)
    rng = Rng(5)
    pad = bytes(rng.next(256) for _ in range(200))
    tag = b"XYZ " + be32(0, 0xF6D6, 0x10000, 0xD32D)
    return bytes(h) + be32(1) + b"wtpt" + be32(144, len(tag)) + tag + pad


def chunk_seeds(seeds: Seeds) -> None:
    rgb = Spec(3, 5, 8, 2)
    gray = Spec(3, 5, 8, 0)
    pal = Spec(3, 5, 8, 3, npal=4)
    exif = b"MM\x00*" + be32(8) + be16(0) + be32(0)  # a TIFF header and an empty IFD
    cases = [
        (rgb, b"gAMA", be32(45455)),
        (rgb, b"cHRM", be32(31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000)),
        (rgb, b"sRGB", bytes([0])),
        (gray, b"iCCP", b"gray\x00\x00" + deflate(icc_profile(), 0)),
        (rgb, b"sBIT", bytes([8, 7, 6])),
        (rgb, b"tEXt", b"Comment\x00hello"),
        (rgb, b"zTXt", b"Comment\x00\x00" + deflate(b"hello hello hello")),
        (rgb, b"iTXt", b"Title\x00\x00\x00en\x00titre\x00text"),
        (pal, b"hIST", be16(1, 2, 3, 4)),
        (rgb, b"pHYs", be32(2835, 2835) + bytes([1])),
        (rgb, b"sPLT", b"pal\x00\x08" + bytes([255, 0, 0, 255]) + be16(10)
         + bytes([0, 0, 255, 128]) + be16(5)),
        (rgb, b"tIME", be16(2026) + bytes([12, 4, 10, 30, 0])),
        (rgb, b"eXIf", exif),
        (rgb, b"cICP", bytes([1, 13, 0, 1])),
        (rgb, b"mDCV", be16(34000, 16000, 13250, 34500, 7500, 3000, 15635, 16450)
         + be32(10000000, 1)),
        (rgb, b"cLLI", be32(10000000, 4000000)),
    ]
    for (s, typ, data) in cases:
        # `png` writes the PLTE of the palette image before `before`: hIST follows it
        add(seeds, f"chunk-{typ.decode()}.png", s.png(before=[chunk(typ, data)]))


def apng_seeds(seeds: Seeds) -> None:
    w, h = 4, 4
    base = Spec(w, h, 8, 6)

    def fctl(seq: int, fw: int, fh: int, x: int, y: int) -> bytes:
        return chunk(b"fcTL", be32(seq, fw, fh, x, y) + be16(1, 10) + bytes([0, 0]))

    frame2 = Spec(2, 2, 8, 6, k=2)
    f2 = frame2.stream()
    actl = chunk(b"acTL", be32(2, 0))
    # the default image is the first frame: fcTL 0, IDAT, fcTL 1, fdAT 2
    add(seeds, "apng-2frames.png", datastream(
        base.header(), actl, fctl(0, w, h, 0, 0), *idats(base.stream()),
        fctl(1, 2, 2, 1, 1), chunk(b"fdAT", be32(2) + f2), iend()))
    # the default image is not part of the animation: IDAT, fcTL 0, fdAT 1, fcTL 2, fdAT 3
    add(seeds, "apng-hidden-default.png", datastream(
        base.header(), actl, *idats(base.stream()),
        fctl(0, w, h, 0, 0), chunk(b"fdAT", be32(1) + base.stream()),
        fctl(2, 2, 2, 1, 1), chunk(b"fdAT", be32(3) + f2), iend()))


def idat_seeds(seeds: Seeds) -> None:
    s = Spec(17, 9, 8, 2)
    z = s.stream()
    head = s.header()
    one = lambda parts: datastream(head, *parts, iend())  # noqa: E731
    text = chunk(b"tEXt", b"k\x00v")
    add(seeds, "idat-one.png", one(idats(z)))
    add(seeds, "idat-many.png", one(idats(z, 11)))
    pieces = split(z, 40)
    empty = chunk(b"IDAT")
    mixed = [empty]
    for p in pieces:
        mixed += [chunk(b"IDAT", p), empty, empty]
    add(seeds, "idat-empty-between.png", one(mixed))
    anc = [chunk(b"IDAT", pieces[0])]
    for p in pieces[1:]:
        anc += [text, chunk(b"IDAT", p)]
    add(seeds, "idat-ancillary-between.png", one(anc))
    cut = [chunk(b"IDAT", z[:1]), chunk(b"IDAT", z[1:2]), chunk(b"IDAT", z[2:-4]),
           chunk(b"IDAT", z[-4:-3]), chunk(b"IDAT", z[-3:-2]), chunk(b"IDAT", z[-2:-1]),
           chunk(b"IDAT", z[-1:])]
    add(seeds, "idat-split-header-adler.png", one(cut))
    add(seeds, "idat-trailing-final.png", one([chunk(b"IDAT", z + bytes(4))]))
    add(seeds, "idat-trailing-inner.png",
        one([chunk(b"IDAT", z + b"junk"), chunk(b"IDAT", b"junk")]))
    add(seeds, "idat-trailing-own.png", one([chunk(b"IDAT", z), chunk(b"IDAT", bytes(4))]))


def trailing_seeds(seeds: Seeds) -> None:
    s = Spec(3, 5, 8, 0)
    add(seeds, "trailing-bytes.png", s.png() + b"junk")
    add(seeds, "trailing-chunk.png", s.png() + chunk(b"tEXt", b"k\x00v"))


# png-3.md section 11.2.1: the fields of IHDR and the values the standard allows
def ihdr_seeds(seeds: Seeds) -> None:
    base = Spec(3, 5, 8, 0)
    z = base.stream()

    def put(name: str, header: bytes, with_plte: bool = False) -> None:
        mid = [plte(4)] if with_plte else []
        add(seeds, f"ihdr-{name}.png", datastream(header, *mid, *idats(z), iend()))

    for ct in (1, 5, 7, 255):
        put(f"colortype-{ct}", ihdr(3, 5, 8, ct))
    for bd in (0, 3, 5, 7, 9, 15, 17, 32, 255):
        put(f"bitdepth-{bd}", ihdr(3, 5, bd, 0))
    # a depth that is valid for some colour type but not this one (Table 12)
    for (ct, bd) in [(2, 1), (2, 2), (2, 4), (3, 16), (4, 1), (4, 2), (4, 4), (6, 1), (6, 2),
                     (6, 4)]:
        put(f"combo-{CT_NAME[ct]}{bd}", ihdr(3, 5, bd, ct), with_plte=ct == 3)
    for m in (1, 2, 255):
        put(f"compression-{m}", ihdr(3, 5, 8, 0, comp=m))
    for m in (1, 2, 255):
        put(f"filter-{m}", ihdr(3, 5, 8, 0, filt=m))
    for m in (2, 3, 255):
        put(f"interlace-{m}", ihdr(3, 5, 8, 0, il=m))
    for v in (0, 1000001, 2**31 - 1, 2**31, 2**32 - 1):
        put(f"width-{v}", ihdr(v, 5, 8, 0))
        put(f"height-{v}", ihdr(3, v, 8, 0))
    put("size-0x0", ihdr(0, 0, 8, 0))
    put("size-max", ihdr(2**31 - 1, 2**31 - 1, 8, 0))
    put("size-1000001-1", ihdr(1000001, 1, 1, 0))
    put("size-1-1000001", ihdr(1, 1000001, 1, 0))
    for n in (12, 14):  # IHDR has 13 data bytes; the CRC is right for the length given
        put(f"length-{n}", chunk(b"IHDR", (be32(3, 5) + bytes([8, 0, 0, 0, 0]) + bytes(2))[:n]))
    put("length-0", chunk(b"IHDR"))


def order_seeds(seeds: Seeds) -> None:
    s = Spec(3, 5, 8, 3, npal=4)
    z = s.stream()
    idat = idats(z)
    p = plte(4)
    text = chunk(b"tEXt", b"k\x00v")
    add(seeds, "order-first-IDAT.png", datastream(*idat, s.header(), p, iend()))
    add(seeds, "order-first-PLTE.png", datastream(p, s.header(), *idat, iend()))
    add(seeds, "order-first-tEXt.png", datastream(text, s.header(), p, *idat, iend()))
    add(seeds, "order-first-IEND.png", datastream(iend(), s.header(), p, *idat))
    add(seeds, "order-duplicate-IHDR.png", datastream(s.header(), s.header(), p, *idat, iend()))
    add(seeds, "order-IDAT-before-PLTE.png", datastream(s.header(), *idat, p, iend()))
    add(seeds, "order-missing-IDAT.png", datastream(s.header(), p, iend()))
    add(seeds, "order-missing-PLTE.png", datastream(s.header(), *idat, iend()))


def bad_zlib_seeds(seeds: Seeds) -> None:
    s = Spec(3, 5, 8, 0, level=0)
    raw = s.raw()
    z = s.stream()
    head = s.header()

    def put(name: str, stream: bytes) -> None:
        add(seeds, f"badzlib-{name}.png", datastream(head, *idats(stream), iend()))

    def zheader(cmf: int, flg_high: int, fdict: int = 0) -> bytes:
        """A zlib header with correct check bits (RFC 1950): FLG = level and fdict bits, then
        FCHECK making CMF*256 + FLG a multiple of 31."""
        flg = (flg_high << 6) | (fdict << 5)
        return bytes([cmf, flg + (31 - (cmf * 256 + flg) % 31) % 31])

    body = z[2:]
    put("header-check", bytes([0x78, 0x00]) + body)  # 0x7800 is not a multiple of 31
    put("header-method", zheader(0x79, 0) + body)  # compression method 9, not deflate (8)
    put("header-window", zheader(0x88, 0) + body)  # window of 2^16 bytes, above the 32768 allowed
    put("header-dict", zheader(0x78, 0, 1) + be32(0x12345678) + body)  # preset dictionary
    put("adler-wrong", z[:-1] + bytes([z[-1] ^ 1]))
    put("adler-missing", z[:-4])
    # a stored block is a header byte, LEN, NLEN = ~LEN (RFC 1951); break NLEN
    assert z[2] == 1 and z[3:5] == struct.pack("<H", len(raw))
    put("nlen-wrong", z[:5] + bytes([z[5] ^ 0x10]) + z[6:])
    put("stream-empty", b"")
    put("stream-header-only", z[:2])
    put("block-type-3", bytes([z[0], z[1], 0x07]) + z[3:])  # the reserved block type 3


def data_seeds(seeds: Seeds) -> None:
    s = Spec(3, 5, 8, 0)
    raw = s.raw()
    row = 1 + 3
    head = s.header()

    def put(name: str, data: bytes) -> None:
        add(seeds, f"data-{name}.png", datastream(head, *idats(deflate(data)), iend()))

    put("more-rows", raw + raw[:row * 2])
    put("more-bytes", raw + b"\x00")
    put("less-rows", raw[:-row * 2])
    put("less-bytes", raw[:-1])
    put("less-one-row", raw[:row])
    put("empty", b"")
    put("filter-5", bytes([5]) + raw[1:])
    put("filter-255-last-row", raw[:-row] + bytes([255]) + raw[-row + 1:])


def broken_seeds(seeds: Seeds) -> None:
    small = Spec(2, 2, 2, 3, npal=4)
    head, p, idat = small.header(), plte(4), idats(small.stream())
    valid = datastream(head, p, *idat, iend())
    # every prefix at each chunk boundary, and inside the signature, PLTE, IDAT and IEND
    after_sig, after_ihdr = 8, 8 + len(head)
    after_plte = after_ihdr + len(p)
    after_idat = after_plte + sum(len(c) for c in idat)
    add(seeds, "trunc-in-sig.png", valid[:4])
    add(seeds, "trunc-after-sig.png", valid[:after_sig])
    for n in range(1, len(head)):
        add(seeds, f"trunc-ihdr-{n:02d}.png", valid[:after_sig + n])
    add(seeds, "trunc-after-IHDR.png", valid[:after_ihdr])
    add(seeds, "trunc-in-PLTE.png", valid[:after_ihdr + 10])
    add(seeds, "trunc-after-PLTE.png", valid[:after_plte])
    add(seeds, "trunc-in-IDAT.png", valid[:after_plte + 14])
    add(seeds, "trunc-after-IDAT.png", valid[:after_idat])
    add(seeds, "trunc-in-IEND.png", valid[:after_idat + 6])

    add(seeds, "badsig-byte0.png", bytes([0x88]) + valid[1:])
    add(seeds, "badsig-name.png", valid[:1] + b"png" + valid[4:])
    add(seeds, "badsig-crlf.png", valid[:4] + b"\x0a\x0a" + valid[6:])  # the CR-LF turned into LF-LF
    add(seeds, "badsig-none.png", valid[8:])

    def bad_crc(chunks: list[bytes], i: int) -> bytes:
        c = chunks[i]
        return datastream(*chunks[:i], c[:-1] + bytes([c[-1] ^ 0x55]), *chunks[i + 1:])

    text = chunk(b"tEXt", b"k\x00v")
    chunks = [head, p, text, *idat, iend()]
    for name, i in (("IHDR", 0), ("PLTE", 1), ("tEXt", 2), ("IDAT", 3), ("IEND", len(chunks) - 1)):
        add(seeds, f"badcrc-{name}.png", bad_crc(chunks, i))


# ---------------------------------------------------------------------------------------------
# The quirk witnesses (checks/spec/quirks.lean)

def read_witnesses() -> list[tuple[str, bytes]]:
    """(field, bytes) of every `def w<Name> : List UInt8 := [...]` of quirks.lean: the field is
    the name with its first letter in lower case (`wIgnoreIendCrc` is `ignoreIendCrc`)."""
    text = QUIRKS.read_text()
    out = []
    for m in re.finditer(r"def w([A-Z]\w*) : List UInt8 :=\s*\[(.*?)\]", text, re.S):
        name, body = m.groups()
        data = bytes(int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]{2})", body))
        out.append((name[0].lower() + name[1:], data))
    if len(out) != 21:
        raise SystemExit(f"make_seeds: {len(out)} witnesses in {QUIRKS}, expected 21")
    return out


def parse(data: bytes) -> tuple[list[list], bytes]:
    """The chunks [type, data] of a datastream after its signature, up to and including IEND, and
    the bytes after IEND. Raises if a chunk is cut off."""
    assert data[:8] == SIGNATURE
    pos, chunks = 8, []
    while pos < len(data):
        n = struct.unpack(">I", data[pos:pos + 4])[0]
        typ = data[pos + 4:pos + 8]
        chunks.append([typ, data[pos + 8:pos + 8 + n]])
        pos += 12 + n
        if typ == b"IEND":
            break
    return chunks, data[pos:]


def serialize(chunks: list[list]) -> bytes:
    return datastream(*(chunk(t, d) for t, d in chunks))


def first(chunks: list[list], typ: bytes) -> list:
    return next(c for c in chunks if c[0] == typ)


def fix_witness(field: str, data: bytes) -> bytes:
    """The witness with the rule it breaks obeyed (its flag off: what the standard says): a valid
    file, with fresh CRCs."""
    cs, tail = parse(data)

    def drop(typ: bytes, count: int | None = None) -> None:
        n = 0
        for c in list(cs):
            if c[0] == typ and (count is None or n < count):
                cs.remove(c)
                n += 1

    def inflated(c: list) -> bytes:
        return zlib.decompressobj().decompress(c[1])

    def move_after(typ: bytes, anchor: bytes) -> None:
        c = first(cs, typ)
        cs.remove(c)
        cs.insert(next(i for i, x in enumerate(cs) if x[0] == anchor) + 1, c)

    if field == "rejectReservedBit":
        first(cs, b"tEst")[0] = b"teSt"  # reserved bit clear: an ordinary unknown chunk
    elif field == "skipTypeCheckAfterIdat":
        first(cs, b"te1t")[0] = b"teSt"
    elif field == "allowUnknownBeforeIhdr":
        move_after(b"teSt", b"IHDR")
    elif field == "ignoreTrailingData":
        pass  # the trailing bytes are dropped by `parse`
    elif field == "ignoreIendData":
        first(cs, b"IEND")[1] = b""
    elif field == "ignoreIendCrc":
        pass  # the serialization writes the right CRC
    elif field == "ignoreAncillaryCrc":
        pass
    elif field == "allowMisplacedAncillary":
        c = first(cs, b"gAMA")
        cs.remove(c)
        cs.insert(next(i for i, x in enumerate(cs) if x[0] == b"IDAT"), c)
    elif field == "allowDuplicateAncillary":
        drop(b"gAMA", 1)
    elif field == "ignoreLateIdat":
        idat = [c for c in cs if c[0] == b"IDAT"]
        cs.remove(idat[-1])
    elif field == "truncatePalette":
        first(cs, b"PLTE")[1] = first(cs, b"PLTE")[1][:6]  # 1-bit: two entries
    elif field == "ignorePlteInGrey":
        drop(b"PLTE")
    elif field == "ignoreInvalidPlteInRgb":
        first(cs, b"PLTE")[1] = first(cs, b"PLTE")[1][:3]
    elif field == "useBadCrcPlteInRgb":
        pass
    elif field == "ignoreInvalidTrns":
        first(cs, b"tRNS")[1] = b"\x00" + first(cs, b"tRNS")[1]  # 0x0007, in range
    elif field == "keepUnmaskedTrns":
        first(cs, b"tRNS")[1] = be16(first(cs, b"tRNS")[1][1])  # 0x0105 masked to 0x0005
    elif field == "ignoreUnmaskedBkgd":
        b = first(cs, b"bKGD")
        b[1] = be16(b[1][1], 0, 0)[:6]  # the red sample masked to 0x0005
        move_after(b"bKGD", b"PLTE")  # bKGD follows the PLTE (png-3.md section 11.3.4.1)
    elif field == "allowExtraImageData":
        idat = first(cs, b"IDAT")
        idat[1] = deflate(inflated(idat)[:6], 0)  # 2x2 grey: 2 rows of 1 + 2 bytes
    elif field == "allowTrailingIdatData":
        idat = [c for c in cs if c[0] == b"IDAT"]
        idat[0][1] = idat[0][1][:-1]
        cs.remove(idat[1])
    elif field == "ignoreZlibErrorAfterImage":
        idat = [c for c in cs if c[0] == b"IDAT"]
        idat[1][1] = struct.pack(">I", zlib.adler32(inflated(idat[0])))
    elif field == "allowIndexBeyondPalette":
        idat = first(cs, b"IDAT")
        raw = bytearray(inflated(idat))
        raw[-1] = 1  # inside the two-entry palette
        idat[1] = deflate(bytes(raw), 0)
    else:
        raise SystemExit(f"make_seeds: no fix for witness {field}")
    assert not tail or field == "ignoreTrailingData", field
    return serialize(cs)


def witness_seeds(seeds: Seeds) -> None:
    for field, data in read_witnesses():
        add(seeds, f"witness-{field}.png", data)
        add(seeds, f"witness-{field}-fixed.png", fix_witness(field, data))


# ---------------------------------------------------------------------------------------------

def generate() -> Seeds:
    seeds: Seeds = {}
    for f in (colour_seeds, zlib_seeds, palette_seeds, trns_bkgd_seeds, chunk_seeds, apng_seeds,
              idat_seeds, trailing_seeds, witness_seeds, broken_seeds, ihdr_seeds, order_seeds,
              bad_zlib_seeds, data_seeds):
        f(seeds)
    return seeds


def kind_counts(names: list[str]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for n in names:
        counts[n.split("-")[0]] = counts.get(n.split("-")[0], 0) + 1
    return counts


def table_counts() -> dict[str, int]:
    """The counts of the table in this file's header comment."""
    doc = __doc__ or ""
    return {m.group(1): int(m.group(2)) for m in re.finditer(r"^  (\w+)-\s+(\d+)\s", doc, re.M)}


def check(seeds: Seeds) -> list[str]:
    problems = []
    for name, data in sorted(seeds.items()):
        if len(data) > MAX_SIZE:
            problems.append(f"{name}: {len(data)} bytes, over {MAX_SIZE}")
    have = {p.name for p in SEEDS.iterdir()} if SEEDS.is_dir() else set()
    for name in sorted(set(seeds) - have):
        problems.append(f"{name}: missing from {SEEDS}")
    for name in sorted(have - set(seeds)):
        problems.append(f"{name}: extra file in {SEEDS}")
    for name in sorted(set(seeds) & have):
        if (SEEDS / name).read_bytes() != seeds[name]:
            problems.append(f"{name}: differs from what make_seeds.py writes")
    table, actual = table_counts(), kind_counts(list(seeds))
    if table != actual:
        problems.append(f"the header's table says {table}, the files are {actual}")
    return problems


def write(seeds: Seeds) -> None:
    SEEDS.mkdir(parents=True, exist_ok=True)
    for p in SEEDS.iterdir():
        if p.name not in seeds:
            p.unlink()
    for name, data in seeds.items():
        (SEEDS / name).write_bytes(data)


def main(argv: list[str]) -> int:
    if len(argv) > 1 or (argv and argv[0] not in ("--check", "--write")):
        print(__doc__.split("\n\n")[0], file=sys.stderr)
        return 2
    seeds = generate()
    if argv == ["--check"]:
        problems = check(seeds)
        for p in problems:
            print(f"make_seeds: {p}")
        if problems:
            return 1
        print(f"make_seeds: ok ({len(seeds)} seeds, the largest {max(map(len, seeds.values()))} bytes)")
        return 0
    write(seeds)
    problems = check(seeds)
    for p in problems:
        print(f"make_seeds: {p}")
    print(f"make_seeds: wrote {len(seeds)} seeds to {SEEDS}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
