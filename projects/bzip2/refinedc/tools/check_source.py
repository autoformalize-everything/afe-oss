#!/usr/bin/env python3
"""Check that each annotated C function in src/ is upstream's text plus [[rc::...]] lines.

    python3 tools/check_source.py

The RefinedC proof is about src/<file>.c; this ties it to upstream/: for each entry of SOURCES,
the function in src/ with every line that holds only an [[rc::...]] attribute removed must be
byte-identical to the given lines of upstream. Exit status 1 on any difference.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
UPSTREAM = HERE.parent / "upstream"
# (annotated file, function, upstream file, first line, last line), lines 1-based inclusive
SOURCES = [("src/hb_assign_codes.c", "BZ2_hbAssignCodes", "huffman.c", 152, 166)]
ATTR = re.compile(r"^\s*\[\[rc::.*\]\]\s*$")


def function_text(path: Path, name: str) -> list[str]:
    lines = path.read_text(encoding="utf-8").splitlines()
    start = next(i for i, ln in enumerate(lines) if re.match(rf"^\w[\w\s\*]*\b{name}\s*\(", ln))
    end = next(i for i in range(start, len(lines)) if lines[i] == "}")
    return [ln for ln in lines[start:end + 1] if not ATTR.match(ln)]


def main() -> int:
    bad = 0
    for src, name, up, first, last in SOURCES:
        want = (UPSTREAM / up).read_text(encoding="latin-1").splitlines()[first - 1:last]
        got = function_text(HERE / src, name)
        if got != want:
            bad += 1
            print(f"check_source: {src} {name} differs from upstream/{up}:{first}-{last}")
            for i, (g, w) in enumerate(zip(got, want)):
                if g != w:
                    print(f"  line {i + 1}: {g!r} != {w!r}")
                    break
            else:
                print(f"  {len(got)} lines against {len(want)}")
        else:
            print(f"check_source: {name} matches upstream/{up}:{first}-{last}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
