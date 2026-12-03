#!/bin/sh
# test_fix_crcs.sh: checks fix_crcs, the CRC repair of decompress_diff.c's custom mutator
# (README.md, "Differential decompression"). Builds decompress_diff.c with -DFIX_CRCS_TEST,
# a test entry point that needs neither libFuzzer nor the oracle, out of tree with the
# vendored libbz2 (-no-pie: clang 14's ASan crashes at startup in some position-independent
# executables, as build.sh says), and runs the checks below on it. Uses ${CC:-clang}, python3 and the
# vendored bzip2 (tests/vectors/build-bzip2.sh); takes a few seconds. Exits non-zero on any
# failure.
set -eu

fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(dirname -- "$fuzz")
work=$(mktemp -d "${TMPDIR:-/tmp}/test_fix_crcs.XXXXXX")
trap 'rm -rf "$work"' EXIT

cc=${CC:-clang}
# libbz2 is not what is tested, so it is built without sanitizers, which are slow to compile.
for source in blocksort huffman crctable randtable compress decompress bzlib; do
    "$cc" -std=gnu99 -O0 -I"$project/upstream" \
        -c "$project/upstream/$source.c" -o "$work/$source.o"
done
"$cc" -std=c11 -O1 -g -fsanitize=address,undefined -DFIX_CRCS_TEST \
    -I"$project/upstream" -c "$fuzz/decompress_diff.c" -o "$work/decompress_diff.o"
"$cc" -no-pie -fsanitize=address,undefined -o "$work/fix_crcs_test" "$work"/*.o

bzip2_build=$(sh "$project/tests/vectors/build-bzip2.sh")
python3 -I - "$work/fix_crcs_test" "$bzip2_build/bzip2" "$fuzz/corpus/seed" "$work" <<'PYTHON'
import random
import re
import subprocess
import sys
from pathlib import Path

tool, bzip2, seeds, work = sys.argv[1], sys.argv[2], Path(sys.argv[3]), Path(sys.argv[4])
BLOCK_MAGIC = 0x314159265359
END_MAGIC = 0x177245385090
failures = []


def check(ok, what):
    if not ok:
        failures.append(what)
        print(f"test_fix_crcs: FAILED: {what}")


def bits(data):
    return bin(int.from_bytes(data, "big") | (1 << (8 * len(data))))[3:]


def put(data, bit, value):
    """data with the 32 bits at `bit` replaced by value."""
    n = len(data) * 8
    whole = int.from_bytes(data, "big")
    shift = n - bit - 32
    whole = (whole & ~(0xFFFFFFFF << shift)) | (value << shift)
    return whole.to_bytes(len(data), "big")


def fields(data):
    """Bit offsets of the block CRCs and of the combined CRC, from the CRCs `bzip2 -vvvv -t`
    prints (bzip2.c's verbose output of bzlib.c:827-828 and :845-846), found after a magic."""
    text = subprocess.run([bzip2, "-vvvv", "-t"], input=data, capture_output=True, timeout=60).stderr.decode()
    stored = [int(m, 16) for m in re.findall(r"\{0x([0-9a-f]{8}), 0x[0-9a-f]{8}\}", text)]
    combined = int(re.search(r"combined CRCs: stored = 0x([0-9a-f]{8})", text).group(1), 16)
    b = bits(data)
    blocks, start = [], 32
    for crc in stored:
        pattern = format(BLOCK_MAGIC, "048b") + format(crc, "032b")
        at = b.find(pattern, start)
        check(at >= 0, f"a block CRC {crc:08x} follows a block magic")
        blocks.append(at + 48)
        start = at + 80
    pattern = format(END_MAGIC, "048b") + format(combined, "032b")
    at = b.find(pattern, start)
    check(at >= 0, "the combined CRC follows the end magic")
    return blocks, at + 48


def run(*args):
    return subprocess.run([tool, *args], capture_output=True, text=True, timeout=60)


def status(data, name):
    path = work / (name + ".status")
    path.write_bytes(data)
    done = run("status", str(path))
    check(done.returncode == 0, f"{name}: status ran: {done.stderr}")
    return done.stdout.strip()


def fix(data, name):
    path, out = work / (name + ".in"), work / (name + ".out")
    path.write_bytes(data)
    done = run("fix", str(path), str(out))
    check(done.returncode == 0, f"{name}: fix_crcs ran: {done.stderr}")
    return out.read_bytes()


def outside(a, b, ranges):
    """Whether a and b differ outside the bit ranges (each a field's first bit, 32 bits)."""
    diff = int.from_bytes(a, "big") ^ int.from_bytes(b, "big")
    for field in ranges:
        diff &= ~(0xFFFFFFFF << (len(a) * 8 - field - 32))
    return diff != 0


def field_value(data, bit):
    return (int.from_bytes(data, "big") >> (len(data) * 8 - bit - 32)) & 0xFFFFFFFF


def damage(data, fields):
    """data with every CRC field given a wrong value."""
    for k, bit in enumerate(fields):
        data = put(data, bit, field_value(data, bit) ^ (0x9E3779B9 + k))
    return data


def repair_test(name, original):
    blocks, combined = fields(original)
    offsets = [f % 8 for f in blocks]
    print(f"{name}: {len(blocks)} blocks, CRC fields at bits {blocks} and {combined}")
    check(status(original, name + "-original") == "ok", f"{name}: libbz2 decompresses it")
    damaged = damage(original, blocks + [combined])
    check(status(damaged, name + "-damaged") == "crc", f"{name}: the damaged CRCs are an error")
    fixed = fix(damaged, name + "-fix")
    check(fixed == original, f"{name}: fix_crcs restores every CRC, byte for byte")
    check(status(fixed, name + "-fixed") == "ok", f"{name}: libbz2 decompresses the repaired stream")
    return blocks, combined, offsets


# made-two-blocks.bz2 and a stream of three blocks (bzip2 -1 puts 100000 bytes in a block;
# pseudo-random bytes hardly have runs, so three blocks hold about 250000 of them), whose
# blocks start at bit offsets that are not multiples of 8.
two = (seeds / "made-two-blocks.bz2").read_bytes()
blocks, _, _ = repair_test("made-two-blocks", two)
check(len(blocks) == 2, "made-two-blocks.bz2 has two blocks")
plain = random.Random(1).randbytes(250000)
many = subprocess.run([bzip2, "-1", "-c"], input=plain, capture_output=True, check=True,
                      timeout=60).stdout
blocks, combined, offsets = repair_test("three-blocks", many)
check(len(blocks) >= 3, "the stream made for the test has at least three blocks")
check(len({o for o in offsets}) > 1 and any(o != 0 for o in offsets),
      "the blocks start at bit offsets that are not multiples of 8")

# A byte changed inside the second block's data: after the repair libbz2 may accept the
# stream or fail, but not with a CRC error; and only CRC fields differ from the changed stream.
start, end = blocks[1] // 8 + 8, blocks[2] // 8 - 12
accepted = 0
for k in range(12):
    at = start + (end - start) * k // 12
    for flip in (0x01, 0x80):
        changed = bytearray(many)
        changed[at] ^= flip
        changed = bytes(changed)
        name = f"changed-{at}-{flip}"
        fixed = fix(changed, name)
        result = status(fixed, name)
        check(result != "crc", f"{name}: the repaired stream gives {result}, not a CRC error")
        accepted += result == "ok"
        check(not outside(changed, fixed, [blocks[1], combined]),
              f"{name}: only the second block's CRC and the combined CRC differ")
print(f"changed second block: {accepted} of 24 repaired streams are accepted")
check(accepted > 0, "some changed second block still decodes, so that its CRC mattered")

# A stream broken before block 3 (its magic zeroed): the CRCs of blocks 1 and 2 are repaired,
# and the CRC of block 3 and the combined CRC, after the break, stay as they were.
magic = blocks[2] - 48
no_magic = put(put(many, magic, 0), magic + 16, 0)
damaged = damage(no_magic, blocks + [combined])
expected = damaged
for bit in blocks[:2]:
    expected = put(expected, bit, field_value(many, bit))
fixed = fix(damaged, "broken-magic")
check(fixed == expected, "a stream broken before block 3 is repaired up to there, not after")

# Valid streams stay as they are (the seeds that libbz2 decodes to the end of the stream).
for path in sorted(seeds.glob("*.bz2")):
    data = path.read_bytes()
    if status(data, path.name) == "ok":
        check(fix(data, path.name) == data, f"{path.name}: a valid stream is not changed")

if failures:
    print(f"test_fix_crcs: {len(failures)} failure(s)")
    sys.exit(1)
print("test_fix_crcs: ok")
PYTHON
