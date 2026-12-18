#!/usr/bin/env python3
"""Re-encodes a PNG file with stored zlib blocks only, for the golden vectors.

    stored.py IN.png OUT.png

The golden vectors run without zlib: `Png.Oracle.Zlib.stored` and `Png.Decoder.Zlib.stored`
understand stored blocks only (tests/vectors/README.md). So a PNG that is compressed becomes its
re-encoding: the IDAT data of the file (all its IDAT chunks, joined) is decompressed with Python's
`zlib` and written back as stored blocks, with the right Adler-32 (RFC 1950), in one IDAT chunk
with a right CRC, at the place of the first IDAT chunk. Every other chunk is copied as it is,
a wrong CRC included, and so is whatever follows the last whole chunk, since the damage is what
some files are for. A stream that is already stored comes out as a stored stream again, in
blocks of at most 65535 bytes.

Exit status 0 and OUT.png written when the file re-encodes; 1 and nothing written, with the reason
on stderr, when it does not: it has no IDAT chunk, the zlib stream of its IDAT data is damaged or
does not end, or it ends inside an IDAT chunk. Importable: `reencode(data)` returns the new bytes
or raises `NotReencodable`.
"""

import struct
import sys
import zlib

SIGNATURE = b"\x89PNG\r\n\x1a\n"
MAX_STORED = 65535


class NotReencodable(Exception):
    """The file cannot be re-encoded; the message says why."""


def chunk(kind: bytes, data: bytes) -> bytes:
    """A chunk of type `kind` with `data` and its CRC (png-3.md §5.3)."""
    crc = zlib.crc32(kind + data) & 0xFFFFFFFF
    return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", crc)


def stored_stream(data: bytes) -> bytes:
    """`data` as a zlib stream of stored blocks (RFC 1950 header 78 01, RFC 1951 section 3.2.4)."""
    out = bytearray(b"\x78\x01")
    pieces = [data[i:i + MAX_STORED] for i in range(0, len(data), MAX_STORED)] or [b""]
    for i, piece in enumerate(pieces):
        final = 1 if i == len(pieces) - 1 else 0
        out += struct.pack("<BHH", final, len(piece), len(piece) ^ 0xFFFF) + piece
    out += struct.pack(">I", zlib.adler32(data) & 0xFFFFFFFF)
    return bytes(out)


def reencode(data: bytes) -> bytes:
    """`data`, a PNG file, with its IDAT data as stored blocks in one IDAT chunk (module doc)."""
    if not data.startswith(SIGNATURE):
        raise NotReencodable("no PNG signature")
    pos = len(SIGNATURE)
    out = bytearray(SIGNATURE)
    idat = bytearray()
    placeholder = None  # where the new IDAT chunk goes in `out`
    while pos + 8 <= len(data):
        length, kind = struct.unpack(">I4s", data[pos:pos + 8])
        end = pos + 12 + length
        if end > len(data):
            if kind == b"IDAT":
                raise NotReencodable("the file ends inside an IDAT chunk")
            break
        if kind == b"IDAT":
            idat += data[pos + 8:pos + 8 + length]
            if placeholder is None:
                placeholder = len(out)
        else:
            out += data[pos:end]
        pos = end
    out += data[pos:]  # whatever follows the last whole chunk
    if placeholder is None:
        raise NotReencodable("no IDAT chunk")
    inflater = zlib.decompressobj()
    try:
        raw = inflater.decompress(bytes(idat))
    except zlib.error as e:
        raise NotReencodable(f"damaged zlib stream: {e}") from None
    if not inflater.eof:
        raise NotReencodable("the zlib stream does not end")
    out[placeholder:placeholder] = chunk(b"IDAT", stored_stream(raw))
    return bytes(out)


def main(argv: list[str]) -> int:
    if len(argv) != 3:
        print(__doc__.split("\n\n")[0], file=sys.stderr)
        return 2
    with open(argv[1], "rb") as f:
        data = f.read()
    try:
        result = reencode(data)
    except NotReencodable as e:
        print(f"stored.py: {argv[1]}: {e}", file=sys.stderr)
        return 1
    with open(argv[2], "wb") as f:
        f.write(result)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
