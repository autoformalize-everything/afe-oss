#!/usr/bin/env python3
"""Check that the C function clightgen reads is upstream's text, unchanged.

    python3 tools/check_source.py

The VST proof is about the Clight that clightgen makes from src/<file>.c; this ties that file to
upstream/: for each entry of SOURCES, the function in src/ must be byte-identical to the given
lines of upstream, and the rest of the file may only hold comments, blank lines and the listed
typedefs (also checked against upstream's own). Exit status 1 on any difference.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
UPSTREAM = HERE.parent / "upstream"
# (file, function, upstream file, first line, last line), lines 1-based inclusive
SOURCES = [("src/hb_assign_codes.c", "BZ2_hbAssignCodes", "huffman.c", 152, 166)]
# typedefs allowed outside the function, and the upstream header that must define them alike
TYPEDEFS = {"Int32": "int", "UChar": "unsigned char"}
TYPEDEF_HEADER = "bzlib_private.h"


def function_span(lines: list[str], name: str) -> tuple[int, int]:
    start = next(i for i, ln in enumerate(lines) if re.match(rf"^\w[\w\s\*]*\b{name}\s*\(", ln))
    end = next(i for i in range(start, len(lines)) if lines[i] == "}")
    return start, end


def check_rest(lines: list[str]) -> list[str]:
    """Outside the function: only comments, blank lines and the allowed typedefs."""
    text = re.sub(r"/\*.*?\*/", "", "\n".join(lines), flags=re.S)
    errors = []
    for ln in text.splitlines():
        ln = ln.strip()
        if not ln:
            continue
        m = re.fullmatch(r"typedef\s+(.+?)\s+(\w+)\s*;", ln)
        if not m or TYPEDEFS.get(m.group(2)) != " ".join(m.group(1).split()):
            errors.append(f"unexpected text outside the function: {ln!r}")
    header = (UPSTREAM / TYPEDEF_HEADER).read_text(encoding="latin-1")
    for name, ty in TYPEDEFS.items():
        pat = r"\s+".join(map(re.escape, ty.split()))
        if not re.search(rf"^typedef\s+{pat}\s+{name}\s*;", header, re.M):
            errors.append(f"upstream/{TYPEDEF_HEADER} does not define {name} as {ty}")
    return errors


def main() -> int:
    bad = 0
    for src, name, up, first, last in SOURCES:
        want = (UPSTREAM / up).read_text(encoding="latin-1").splitlines()[first - 1:last]
        lines = (HERE / src).read_text(encoding="utf-8").splitlines()
        start, end = function_span(lines, name)
        got = lines[start:end + 1]
        errors = check_rest(lines[:start] + lines[end + 1:])
        if got != want:
            errors.append(f"{name} differs from upstream/{up}:{first}-{last}")
            for i, (g, w) in enumerate(zip(got, want)):
                if g != w:
                    errors.append(f"  line {i + 1}: {g!r} != {w!r}")
                    break
            else:
                errors.append(f"  {len(got)} lines against {len(want)}")
        if errors:
            bad += 1
            for e in errors:
                print(f"check_source: {src}: {e}")
        else:
            print(f"check_source: {src}: {name} matches upstream/{up}:{first}-{last}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
