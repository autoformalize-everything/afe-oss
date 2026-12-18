#!/usr/bin/env python3
"""Writes the inputs of the golden vectors: tests/vectors/NAME.png and NAME.vm.

    import_vectors.py [DIR]       DIR is tests/vectors of this project by default

It is deterministic (the same repository gives the same files) and writes inputs only: the
recordings NAME.out and NAME.trace come from libpng, with tests/tools/record.sh. What it writes
(tests/vectors/README.md lists the counts and the rule for each):

  witness-NAME.png   the 21 quirk witnesses of checks/spec/decode.lean (plus `unusedInFinalIdat`,
                     the one that is not a departure), copied byte for byte: they already hold
                     stored blocks only;
  image-NAME.png     the 2x2 grey image and the interlaced 3x3 image of checks/spec/decode.lean and
                     checks/oracle/vm.lean, the IDAT cases of checks/oracle/idat.lean, and the 2x2
                     image damaged in one way each (`image-damaged-*`: signature, a CRC, a missing
                     chunk, an invalid IHDR field, a filter type, a short stream);
  vm-NAME.vm         the chunking-dependent cases of checks/oracle/idat.lean and
                     checks/oracle/vm.lean as harness inputs of fuzz/unit/push_vm_diff.c (a length
                     byte, the program of fuzz/vm/vm.h, the datastream), and a few of the
                     settings (CRC action, benign errors, limits, resuming after an error);
  pngsuite-NAME.png, testpngs-NAME.png, testpngs-badpal-NAME.png, testpngs-crashers-NAME.png,
  seed-NAME.png      the files of upstream/contrib/pngsuite, upstream/contrib/testpngs (and its
                     badpal/ and crashers/) and fuzz/corpus/seed that re-encode (stored.py) in at
                     most 2048 bytes, re-encoded. The seeds are 191 files, most of them the files
                     of the other two collections under another name, so a rule picks at most 100
                     (SEED_LIMIT): first those whose re-encoding no other vector has, then the
                     smallest re-encodings, and by name among equals.
"""

import hashlib
import re
import struct
import sys
import zlib
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import stored  # noqa: E402

PROJECT = Path(__file__).resolve().parents[2]
MAX_SIZE = 2048
SEED_LIMIT = 100


def lean_bytes(path: Path) -> dict[str, bytes]:
    """The `def NAME : List UInt8 := [...]` byte lists of a Lean file."""
    text = path.read_text()
    out = {}
    for m in re.finditer(r"^def (\w+) : List UInt8 :=\s*\[(.*?)\]", text, re.S | re.M):
        numbers = [x for x in m.group(2).split(",") if x.strip()]
        out[m.group(1)] = bytes(int(x, 0) for x in numbers)
    return out


# The instructions of fuzz/vm/vm.h, as Png.Oracle.Vm.encodeProgram writes them.
def feed(n: int) -> bytes:
    return bytes([0x01]) + struct.pack("<H", n)


FEEDALL = bytes([0x02])


def set_interlace(on: bool) -> bytes:
    return bytes([0x03, int(on)])


def set_crc(critical: int, ancillary: int) -> bytes:
    return bytes([0x04, critical, ancillary])


def set_benign(on: bool) -> bytes:
    return bytes([0x05, int(on)])


def set_limits(width: int, height: int) -> bytes:
    return bytes([0x06]) + struct.pack("<II", width, height)


def resume(on: bool) -> bytes:
    return bytes([0x09, int(on)])


def chunked(n: int, total: int) -> bytes:
    """`Png.Oracle.Vm.chunked`: `feed n`, as many times as the total needs."""
    return feed(n) * ((total + n - 1) // n)


def vm_input(program: bytes, datastream: bytes) -> bytes:
    """A harness input of push_vm_diff.c: a length byte, the program, the datastream."""
    assert len(program) <= 255
    return bytes([len(program)]) + program + datastream


def png_chunk(kind: bytes, data: bytes) -> bytes:
    return stored.chunk(kind, data)


def datastream(ihdr: bytes, zlib_stream: bytes) -> bytes:
    """The signature, the IHDR chunk with data `ihdr`, one IDAT with `zlib_stream`, IEND."""
    return (stored.SIGNATURE + png_chunk(b"IHDR", ihdr) + png_chunk(b"IDAT", zlib_stream)
            + png_chunk(b"IEND", b""))


def vectors_of_checks() -> tuple[dict[str, bytes], dict[str, bytes]]:
    """The witnesses and images (name -> datastream), and the VM vectors (name -> harness input)."""
    decode = lean_bytes(PROJECT / "checks/spec/decode.lean")
    vm = lean_bytes(PROJECT / "checks/oracle/vm.lean")
    idat = lean_bytes(PROJECT / "checks/oracle/idat.lean")

    pngs: dict[str, bytes] = {}
    for name, data in decode.items():
        if name.startswith("w") and name[1].isupper():
            pngs["witness-" + name[1].lower() + name[2:]] = data
    assert len(pngs) == 21, len(pngs)
    pngs["witness-unusedInFinalIdat"] = decode["unusedInFinalIdat"]

    base = decode["minimal"]
    assert base == vm["baseList"]
    interlaced = vm["interlacedList"]
    ihdr22 = idat["ihdr22"][8:-4]  # the data of the IHDR chunk of the 2x2 grey image
    z_bad = datastream(ihdr22, bytes(idat["zBad"]))
    z_extra = datastream(ihdr22, bytes(idat["zExtra"]))
    z_more = datastream(ihdr22, bytes(idat["zMore"]))
    assert datastream(ihdr22, bytes(idat["z"])) == base
    pngs["image-grey2x2"] = base
    pngs["image-interlaced3x3"] = interlaced
    pngs["image-idat-badadler"] = z_bad
    pngs["image-idat-extra"] = z_extra
    pngs["image-idat-more"] = z_more

    # Damaged files, each in one way (png-3.md §5 for the signature and chunks, §7.1 for IHDR).
    rows = bytes([0, 0x10, 0x20, 0, 0x30, 0x40])  # the two rows of the 2x2 image, filter 0
    damage = {
        "signature": bytes([base[0], base[1] ^ 0x20]) + base[2:],
        "ihdr-crc": base[:29] + bytes([base[29] ^ 1]) + base[30:],
        "idat-crc": base[:-13] + bytes([base[-13] ^ 1]) + base[-12:],
        "no-iend": base[:-12],
        "cut-in-ihdr": base[:20],
        "no-idat": stored.SIGNATURE + png_chunk(b"IHDR", ihdr22) + png_chunk(b"IEND", b""),
        "filter-type": datastream(ihdr22, stored.stored_stream(bytes([5]) + rows[1:])),
        "zero-width": datastream(b"\0\0\0\0" + ihdr22[4:], stored.stored_stream(rows)),
        "bit-depth": datastream(ihdr22[:8] + bytes([4, 2]) + ihdr22[10:],
                                stored.stored_stream(rows)),
        "no-plte": datastream(ihdr22[:8] + bytes([8, 3]) + ihdr22[10:],
                              stored.stored_stream(rows)),
        "short-data": datastream(ihdr22, stored.stored_stream(rows[:-1])),
        "zlib-header": datastream(ihdr22, bytes([0x78, 0x00]) + stored.stored_stream(rows)[2:]),
    }
    for name, data in damage.items():
        pngs["image-damaged-" + name] = data

    vms: dict[str, bytes] = {}

    def add(name: str, program: bytes, data: bytes) -> None:
        vms["vm-" + name] = vm_input(program, data)

    # checks/oracle/vm.lean: the chunking does not change the events here.
    add("grey2x2-feedall", FEEDALL, base)
    add("grey2x2-bytewise", chunked(1, len(base)), base)
    add("grey2x2-signature", feed(10) + feed(1000), base)
    add("grey2x2-prefix", feed(10), base)
    add("grey2x2-empty-feeds", feed(0) + feed(0) + feed(33) + feed(0) + FEEDALL, base)
    # the interlaced 3x3 image, pass by pass, with and without png_set_interlace_handling.
    add("interlaced3x3-plain", FEEDALL, interlaced)
    add("interlaced3x3-plain-bytewise", chunked(1, len(interlaced)), interlaced)
    add("interlaced3x3-handled", set_interlace(True) + FEEDALL, interlaced)
    add("interlaced3x3-handled-by3", set_interlace(True) + chunked(3, len(interlaced)),
        interlaced)
    # checks/oracle/idat.lean: a bad Adler-32 loses the last row when the whole stream arrives
    # in one call and keeps it, with another warning, when it arrives a byte at a time.
    add("idat-badadler-whole", FEEDALL, z_bad)
    add("idat-badadler-bytewise", chunked(1, len(z_bad)), z_bad)
    add("idat-badadler-halves", feed(len(z_bad) // 2) + FEEDALL, z_bad)
    add("idat-badadler-benign-off", set_benign(False) + FEEDALL, z_bad)
    add("idat-badadler-benign-off-bytewise", set_benign(False) + chunked(1, len(z_bad)), z_bad)
    add("idat-extra-whole", FEEDALL, z_extra)
    add("idat-extra-bytewise", chunked(1, len(z_extra)), z_extra)
    add("idat-more-whole", FEEDALL, z_more)
    add("idat-more-bytewise", chunked(1, len(z_more)), z_more)
    # an error ends the run unless the program resumes.
    add("not-a-png", FEEDALL, bytes([104, 101, 108, 108, 111, 32, 119, 111]))
    add("not-a-png-resumed", resume(True) + feed(8) + FEEDALL,
        bytes([104, 101, 108, 108, 111, 32, 119, 111, 1, 2, 3, 4]))
    # settings: CRC actions on a chunk with a wrong CRC, user limits.
    badcrc = pngs["witness-useBadCrcPlteInRgb"]
    for crit in (1, 2, 3, 4):
        add(f"crc-critical-{crit}", set_crc(crit, 3) + FEEDALL, badcrc)
    ancillary = pngs["witness-ignoreAncillaryCrc"]
    for anc in (1, 2, 3, 4):
        add(f"crc-ancillary-{anc}", set_crc(1, anc) + FEEDALL, ancillary)
    add("limits-width", set_limits(1, 1000) + FEEDALL, base)
    add("limits-height", set_limits(1000, 1) + FEEDALL, base)
    add("limits-enough", set_limits(2, 2) + FEEDALL, base)
    return pngs, vms


def collection(pattern_dir: Path) -> list[Path]:
    return sorted(p for p in pattern_dir.glob("*.png") if p.is_file())


def reencoded(path: Path) -> bytes | None:
    """The re-encoding of the file at `path` if it has one of at most MAX_SIZE bytes."""
    try:
        out = stored.reencode(path.read_bytes())
    except stored.NotReencodable:
        return None
    return out if len(out) <= MAX_SIZE else None


def main(argv: list[str]) -> int:
    out_dir = Path(argv[1]) if len(argv) > 1 else PROJECT / "tests/vectors"
    out_dir.mkdir(parents=True, exist_ok=True)
    files: dict[str, bytes] = {}
    pngs, vms = vectors_of_checks()
    for name, data in pngs.items():
        files[name + ".png"] = data
    for name, data in vms.items():
        files[name + ".vm"] = data
    counts: dict[str, int] = {}

    first = [("pngsuite", PROJECT / "upstream/contrib/pngsuite"),
             ("testpngs", PROJECT / "upstream/contrib/testpngs"),
             ("testpngs-badpal", PROJECT / "upstream/contrib/testpngs/badpal"),
             ("testpngs-crashers", PROJECT / "upstream/contrib/testpngs/crashers")]
    for source, directory in first:
        counts[source] = 0
        for path in collection(directory):
            data = reencoded(path)
            if data is not None:
                files[f"{source}-{path.stem}.png"] = data
                counts[source] += 1

    known = {hashlib.sha256(d).digest() for d in files.values()}
    candidates = []
    for path in collection(PROJECT / "fuzz/corpus/seed"):
        data = reencoded(path)
        if data is not None:
            copy = hashlib.sha256(data).digest() in known
            candidates.append((copy, len(data), path.stem, data))
    candidates.sort(key=lambda c: c[:3])
    counts["seed"] = 0
    for _, _, stem, data in candidates[:SEED_LIMIT]:
        files[f"seed-{stem}.png"] = data
        counts["seed"] += 1
    counts["seed (re-encode, at most 2 kB)"] = len(candidates)
    counts["seed (not a copy of another vector)"] = sum(1 for c in candidates if not c[0])

    for name, data in sorted(files.items()):
        (out_dir / name).write_bytes(data)
    for source, n in counts.items():
        print(f"{source}: {n}")
    witnesses = sum(1 for name in pngs if name.startswith("witness-"))
    print(f"witness: {witnesses}, other datastreams: {len(pngs) - witnesses}, vm: {len(vms)}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
