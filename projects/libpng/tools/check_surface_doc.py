#!/usr/bin/env python3
"""Check that docs/surface-area/<part>.md names everything of its part of libpng's surface.

docs/surface-area.json is the generated inventory (tools/ingest_oss_fuzz.py surface); the
surface-area tasks document it in prose, one file per part:

    read    the functions defined in the reader: pngread.c, pngpread.c, pngrtran.c, pngrutil.c,
            pngrio.c
    write   the functions defined in the writer: pngwrite.c, pngwtran.c, pngwutil.c, pngwio.c
    core    the other functions: png.c, pngget.c, pngset.c, pngmem.c, pngerror.c, pngtrans.c
    types   every public type and every public macro (png.h, pngconf.h, pnglibconf.h)
    format  the PNG datastream as libpng reads it; no names required

A part requires its public functions and its exported internals (non-static functions png.h
does not declare); static functions are documented where they matter, not required. A name
counts as documented when it appears in backticks in the part's file, or matches a backticked
prefix pattern there (`PNG_COLOR_TYPE_*`), as macro families are best described together.

    python3 tools/check_surface_doc.py PART [--only-docs [BASE]]

With --only-docs, also fail if the branch changes anything but docs/surface-area/PART.md
(against BASE, default origin/master). Run from projects/libpng. Exit status 1 on any gap.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
SURFACE = PROJECT / "docs/surface-area.json"
FILES = {
    "read": {"pngread.c", "pngpread.c", "pngrtran.c", "pngrutil.c", "pngrio.c"},
    "write": {"pngwrite.c", "pngwtran.c", "pngwutil.c", "pngwio.c"},
}
PARTS = ("read", "write", "core", "types", "format")


def entries(table) -> list[dict]:
    return table if isinstance(table, list) else list(table.values())


def required(part: str, surface: dict) -> list[tuple[str, str]]:
    """(kind, name) the part must document."""
    if part == "format":
        return []
    if part == "types":
        return ([("type", t["name"]) for t in entries(surface["types"]) if t.get("public")]
                + [("macro", m["name"]) for m in entries(surface["macros"]) if m.get("public")])
    out = []
    for f in entries(surface["functions"]):
        where = (f.get("defined") or "").split(":")[0]
        if not where or not (f.get("public") or f.get("exported")):
            continue
        mine = where in FILES[part] if part in FILES else not any(where in fs for fs in FILES.values())
        if mine:
            out.append(("function" if f.get("public") else "exported internal", f["name"]))
    return out


def documented(text: str) -> tuple[set[str], list[str]]:
    names = set(re.findall(r"`([A-Za-z_][A-Za-z0-9_]*)(?:\(\))?`", text))
    prefixes = re.findall(r"`([A-Za-z_][A-Za-z0-9_]*)\*`", text)
    return names, prefixes


def changed_outside(part: str, base: str) -> list[str]:
    root = subprocess.run(["git", "rev-parse", "--show-toplevel"], cwd=PROJECT, capture_output=True,
                          text=True, check=True).stdout.strip()
    rel = PROJECT.relative_to(root).as_posix()
    mb = subprocess.run(["git", "merge-base", base, "HEAD"], cwd=PROJECT, capture_output=True, text=True)
    if mb.returncode != 0:
        return [f"(cannot compare with {base})"]
    files = subprocess.run(["git", "diff", "--name-only", mb.stdout.strip(), "HEAD"], cwd=PROJECT,
                           capture_output=True, text=True, check=True).stdout.split()
    status = subprocess.run(["git", "status", "--porcelain", "--untracked-files=all"], cwd=PROJECT,
                            capture_output=True, text=True, check=True).stdout
    files += [ln[3:].split(" -> ")[-1] for ln in status.splitlines()]
    allowed = f"{rel}/docs/surface-area/{part}.md"
    return sorted({f for f in files if f != allowed})


def main() -> int:
    args = sys.argv[1:]
    if not args or args[0] not in PARTS:
        print(__doc__)
        return 2
    part = args[0]
    doc = PROJECT / "docs/surface-area" / f"{part}.md"
    if not doc.exists():
        print(f"check_surface_doc: no {doc.relative_to(PROJECT)}")
        return 1
    names, prefixes = documented(doc.read_text(encoding="utf-8"))
    need = required(part, json.loads(SURFACE.read_text()))
    gaps = [(k, n) for k, n in need if n not in names and not any(n.startswith(p) for p in prefixes)]
    problems = [f"{doc.relative_to(PROJECT)}: no `{n}` ({k})" for k, n in gaps]
    if "--only-docs" in args:
        i = args.index("--only-docs")
        base = args[i + 1] if i + 1 < len(args) and not args[i + 1].startswith("--") else "origin/master"
        problems += [f"changed outside docs/surface-area/{part}.md: {f}" for f in changed_outside(part, base)]
    for p in problems:
        print(f"check_surface_doc: {p}")
    print(f"check_surface_doc: {part}: {'ok' if not problems else f'{len(problems)} problem(s)'} "
          f"({len(need) - len(gaps)} of {len(need)} names documented)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
