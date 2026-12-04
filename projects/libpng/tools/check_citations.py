#!/usr/bin/env python3
"""Checks references into the vendored C sources, `pngrutil.c:908`, `pngread.c:288-310`, and into
the vendored PNG standard, `png-3.md §11.2.1` (standard/README.md).

A wrong citation was the commonest review finding, and it is mechanical to catch part of it:

1. The cited file must exist in upstream/ and the line or range must lie inside it.
2. A citation that names what it cites must cite where that is. When a C name in backticks is
   followed by citations, as in `png_handle_IHDR` (`pngrutil.c:906-980`), `interlace_type`, in
   `pngrutil.c:930`, or `PNG_UINT_31_MAX` at `png.h:647`, or follows one, as in
   `pngrutil.c:908` (`foo`),
   and the name is defined at file scope somewhere in upstream/ (a function, a macro, a
   global, a typedef), then one of those citations must overlap the name's definition in the
   cited file, or lie within 5 lines of a line of that file that mentions the name. A name
   defined at file scope nowhere in upstream/ (a local variable, a Lean name) is not checked.

3. A section of the standard, `png-3.md §11.2.1` or `png-3.md §D` (an annex), must be the
   number of a heading of standard/png-3.md.

Whether the lines say what is claimed is still for the author to re-read and the reviewer to
spot-check.

Scans the Lean sources and the Markdown (spec, decoder, oracle, proofs, tests, fuzz, docs). A name and
its citations may be on two lines, as wrapped prose puts them. Write citations
as `file.c:LINE` or `file.c:FROM-TO`, optionally with a leading `upstream/`. Prints every bad
one as `file:line: message`; exit status 1 if any. Run from projects/libpng.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

SRC_DIRS = ("spec", "decoder", "oracle", "proofs", "tests", "fuzz", "docs")
STANDARD = Path("standard/png-3.md")
SECTION = re.compile(r"(?<![\w/.-])(?:standard/)?png-3\.md\s*§\s*((?:[A-Z]|\d+)(?:\.\d+)*)")

CITE_BODY = r"(?:upstream/)?([A-Za-z0-9_][A-Za-z0-9_-]*\.[ch]):(\d+)(?:\s*[-–]\s*(\d+))?"
CITE = re.compile(r"(?<![\w/.-])" + CITE_BODY)
NAME = r"`([A-Za-z_][A-Za-z0-9_]*)`"
# `name` (citations...)   `name`, in `cite`   `name` at cite   `name` in cite
# spaces with at most one line break: a citation may wrap, never across a blank line
_S = r"[ \t]*(?:\n[ \t]*)?"
_S1 = r"(?:[ \t]+(?:\n[ \t]*)?|[ \t]*\n[ \t]*)"
NAMED_GROUP = re.compile(NAME + _S + r"\(([^()]*)\)")
NAMED_ONE = re.compile(NAME + r",?" + _S1 + r"(?:at|in)" + _S1 + r"`?" + CITE_BODY)
# cite (`name`)
NAME_AFTER = re.compile(r"(?<![\w/.-])" + CITE_BODY + r"`?" + _S + r"\(" + NAME + r"\)")
MAX_RANGE = 400
SLACK = 5


def standard_sections() -> set[str]:
    """The section numbers png-3.md's headings give: `11.2.1`, `4`, `D`."""
    text = STANDARD.read_text(encoding="utf-8") if STANDARD.exists() else ""
    return set(re.findall(r"^#+ ((?:[A-Z]|\d+)(?:\.\d+)*)\.? ", text, flags=re.M))


def blank_comments_and_strings(text: str) -> str:
    """The C source with comments, string and character literals replaced by spaces, newlines
    kept, so that braces and names in them do not count and line numbers stay right."""
    out = []
    for m in re.finditer(r"/\*.*?\*/|//[^\n]*|\"(?:\\.|[^\"\\\n])*\"|'(?:\\.|[^'\\\n])*'|[^/\"']+|.", text, re.S):
        s = m.group(0)
        out.append(re.sub(r"[^\n]", " ", s) if s[:1] in "/\"'" and len(s) > 1 else s)
    return "".join(out)


def file_scope(text: str) -> dict[str, list[tuple[int, int]]]:
    """The names a C file defines or declares at file scope, each with the line extents of
    those definitions: functions (signature to closing brace), prototypes, macros (with their
    continuation lines), globals and tables (to the end of the initializer), typedefs."""
    src = blank_comments_and_strings(text)
    lines = src.split("\n")
    scopes: dict[str, list[tuple[int, int]]] = {}

    def add(name: str, a: int, b: int) -> None:
        if name not in ("if", "while", "for", "switch", "return", "sizeof"):
            scopes.setdefault(name, []).append((a, b))

    # preprocessor lines with their continuations; macros by name
    pp: set[int] = set()
    i = 0
    while i < len(lines):
        j = i
        if re.match(r"\s*#", lines[i]):
            while lines[j].rstrip().endswith("\\") and j + 1 < len(lines):
                j += 1
            pp.update(range(i + 1, j + 2))
            m = re.match(r"\s*#\s*define\s+([A-Za-z_]\w*)", lines[i])
            if m:
                add(m.group(1), i + 1, j + 1)
        i = j + 1

    # everything else: depth-0 items, each from its first token to `;` or its closing brace
    depth, start, header, header_text, body = 0, None, [], "", []
    linkage = 0  # open `extern "C" {` blocks: transparent, their contents are at file scope
    # #if/#elif/#else branches may each open a brace (`#ifdef X` `void f(int a) {` `#else`
    # `void f(long a) {` `#endif`): every branch starts from the state at its #if, and the
    # first branch's state carries on after #endif
    conds: list[list] = []
    for ln, line in enumerate(lines, 1):
        if ln in pp:
            d = re.match(r"\s*#\s*(if|ifdef|ifndef|elif|else|endif)\b", line)
            state = (depth, start, list(header), header_text, linkage)
            if d and d.group(1).startswith("if"):
                conds.append([state, None])
            elif d and conds and d.group(1) in ("elif", "else"):
                if conds[-1][1] is None:
                    conds[-1][1] = state
                depth, start, header, header_text, linkage = conds[-1][0]
                header = list(header)
            elif d and conds:  # endif
                _, first = conds.pop()
                if first is not None:
                    depth, start, header, header_text, linkage = first
                    header = list(header)
            continue
        for ch in line:
            if depth == 0 and start is None and not ch.isspace():
                start = ln
            if ch == "{":
                if depth == 0:
                    header_text = "".join(header)
                    if header_text.split() == ["extern"]:
                        linkage += 1
                        start, header = None, []
                        continue
                depth += 1
            elif ch == "}":
                if depth == 0:  # a stray `}` (or an `extern "C"` block's end): no item
                    linkage = max(0, linkage - 1)
                    start, header = None, []
                    continue
                depth -= 1
                if depth == 0:
                    names = _item_names(header_text)
                    if re.match(r"\s*(?:typedef\s+)?enum\b", header_text):  # and its constants
                        names = names + re.findall(r"(?:^|,)\s*([A-Za-z_]\w*)\s*(?:=[^,]*)?(?=,|$)",
                                                   "".join(body).strip())
                    body = []
                    for n in names:
                        add(n, start or ln, ln)
                    header = []
                    if names and "(" in header_text:  # a function: no `;` follows
                        start = None
                    continue
            elif ch == ";" and depth == 0:
                text_so_far = "".join(header)
                if start is not None:
                    for n in _item_names(text_so_far, end=True):
                        add(n, start, ln)
                start, header = None, []
                continue
            if depth == 0:
                header.append(ch)
            elif depth == 1 and ch != "{":
                body.append(ch)
        if depth == 0:
            header.append("\n")
    return scopes


def _item_names(header: str, end: bool = False) -> list[str]:
    """The name an item at file scope defines, from its text before `{` (or, with `end`,
    before `;`)."""
    h = " ".join(header.split())
    if not h:
        return []
    m = re.search(r"\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\(", h)  # typedef void (*fn)(int); a pointer
    if m and m.start() < h.find("(") + 1:
        return [m.group(1)]
    if "=" in h.split("(", 1)[0]:  # int x = (1 << 10): a variable, whatever its initializer
        h = h.split("=", 1)[0].strip()
    if "(" in h:  # a function or prototype: the name before the first `(`
        m = re.search(r"\b[A-Za-z_]\w*\s*\(\s*([A-Za-z_]\w*)\s*\)\s*\(", h)  # BZ_API(name) (...)
        if m:
            return [m.group(1)]
        m = re.search(r"([A-Za-z_]\w*)\s*\(", h)
        return [m.group(1)] if m else []
    if end and "}" in h:  # typedef struct { ... } Name, or the tail of an initializer
        m = re.search(r"\}\s*([A-Za-z_]\w*)\s*$", h)
        return [m.group(1)] if m else []
    m = re.search(r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\]\s*)*(?:=.*)?$", h)  # `Int32 BZ2_rNums[512] =`
    if m and not re.fullmatch(r"(?:struct|union|enum|typedef)(?:\s+\w+)?", h):
        return [m.group(1)]
    m = re.match(r"(?:typedef\s+)?(?:struct|union|enum)\s+([A-Za-z_]\w*)", h)
    return [m.group(1)] if m else []


class Upstream:
    def __init__(self, root: Path):
        self.text = {f.name: f.read_text(encoding="latin-1") for f in sorted(root.glob("*.[ch]"))}
        self.lengths = {n: len(t.splitlines()) for n, t in self.text.items()}
        self.scopes = {n: file_scope(t) for n, t in self.text.items()}
        self.names = {name for s in self.scopes.values() for name in s}
        self._mentions: dict[tuple[str, str], list[int]] = {}

    def mentions(self, file: str, name: str) -> list[int]:
        key = (file, name)
        if key not in self._mentions:
            rx = re.compile(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])")
            src = blank_comments_and_strings(self.text[file]).splitlines()
            self._mentions[key] = [i for i, ln in enumerate(src, 1) if rx.search(ln)]
        return self._mentions[key]

    def at(self, name: str, file: str, a: int, b: int) -> bool:
        if any(x <= b + SLACK and a - SLACK <= y for x, y in self.scopes[file].get(name, ())):
            return True
        return any(a - SLACK <= x <= b + SLACK for x in self.mentions(file, name))

    def is_definition(self, file: str, a: int, b: int) -> bool:
        """Whether lines a-b are one whole file-scope definition (give or take SLACK lines)."""
        return any(abs(x - a) <= SLACK and abs(y - b) <= SLACK
                   for ext in self.scopes[file].values() for x, y in ext)

    def where(self, name: str, file: str) -> str:
        defs = self.scopes[file].get(name)
        if defs:
            return "defined at " + ", ".join(f"{file}:{x}" + (f"-{y}" if y != x else "") for x, y in defs[:4])
        lines = self.mentions(file, name)
        if lines:
            more = f" (+{len(lines) - 8} more)" if len(lines) > 8 else ""
            return f"mentioned at {file}:" + ",".join(map(str, lines[:8])) + more
        homes = sorted(f for f, s in self.scopes.items() if name in s)
        return f"not in {file}" + (f"; defined in {', '.join(homes)}" if homes else "")


CONTINUED = re.compile(r"(?<![\w/.:-])`(\d+)(?:\s*[-–]\s*(\d+))?`")


def cites(text: str) -> list[tuple[str, int, int]]:
    """The citations in `text`, a bare `` `633-634` `` after one counting in the file before it."""
    out: list[tuple[str, int, int]] = []
    for m in sorted([*CITE.finditer(text), *CONTINUED.finditer(text)], key=lambda m: m.start()):
        if m.re is CITE:
            out.append((m.group(1), int(m.group(2)), int(m.group(3) or m.group(2))))
        elif out:
            out.append((out[-1][0], int(m.group(1)), int(m.group(2) or m.group(1))))
    return out


def named(text: str) -> list[tuple[int, str, list[tuple[str, int, int]], str]]:
    """(offset, name, the citations it goes with, the matched text) for each citation in `text`
    that names what it cites; a match may span lines."""
    out = []
    for m in NAMED_GROUP.finditer(text):
        if re.search(r"\n[ \t]*\n", m.group(2)):
            continue
        cs = cites(m.group(2))
        if cs:
            out.append((m.start(), m.group(1), cs, m.group(0)))
    for m in NAMED_ONE.finditer(text):
        out.append((m.start(), m.group(1), [(m.group(2), int(m.group(3)), int(m.group(4) or m.group(3)))], m.group(0)))
    for m in NAME_AFTER.finditer(text):
        out.append((m.start(), m.group(4), [(m.group(1), int(m.group(2)), int(m.group(3) or m.group(2)))], m.group(0)))
    return out


def check_named(up: Upstream, text: str) -> tuple[int, list[tuple[int, str]]]:
    """(citations checked against the name they go with, (offset, problem) for each bad one)."""
    problems = []
    against = 0
    for at, name, cs, matched in named(text):
        cs = [c for c in cs if c[0] in up.lengths and 1 <= c[1] <= c[2] <= up.lengths[c[0]]]
        if not cs or name not in up.names:
            continue
        against += len(cs)
        if not any(up.at(name, f, a, b) for f, a, b in cs):
            shown = " ".join(matched.split())
            problems.append((at, f"`{name}` is not at the lines cited for it in `{shown}`: "
                             + "; ".join(up.where(name, f) for f in dict.fromkeys(f for f, _, _ in cs))))
    return against, problems


def check_line(up: Upstream, line: str) -> tuple[int, list[str]]:
    """(citations checked, problems with the files and lines they cite) for one line."""
    problems = []
    total = 0
    for m in CITE.finditer(line):
        total += 1
        name, a, b = m.group(1), int(m.group(2)), int(m.group(3) or m.group(2))
        msg = None
        if name not in up.lengths:
            msg = f"no upstream/{name}"
        elif not 1 <= a <= b <= up.lengths[name]:
            msg = f"{name} has {up.lengths[name]} lines"
        elif b - a > MAX_RANGE and not up.is_definition(name, a, b):
            msg = f"a range of {b - a + 1} lines cites nothing in particular"
        if msg:
            problems.append(f"bad citation `{m.group(0)}`: {msg}")
    return total, problems


def check_continued(up: Upstream, text: str) -> list[tuple[int, str]]:
    """(offset, problem) for each bare `` `633-634` `` in a named group whose lines its file lacks.

    Known quirks: does not skip groups spanning a blank line (unlike `named()`), and formats a
    single-line hit as `f:a-a`, so an out-of-range full single-line citation inside a named group
    bypasses the `not in text` dedup in `main()` and is reported twice.
    """
    out = []
    for m in NAMED_GROUP.finditer(text):
        for f, a, b in cites(m.group(2)):
            if f in up.lengths and not 1 <= a <= b <= up.lengths[f]:
                out.append((m.start(), f"bad citation `{f}:{a}-{b}` (a continued range): {f} has "
                                       f"{up.lengths[f]} lines"))
    return out


def main() -> int:
    up = Upstream(Path("upstream"))
    sections = standard_sections()
    files = [f for d in SRC_DIRS for f in Path(d).rglob("*") if f.suffix in (".lean", ".md") and f.is_file()]
    bad = total = against = 0
    for f in sorted(files):
        text = f.read_text(encoding="utf-8", errors="replace")
        for i, line in enumerate(text.splitlines(), 1):
            n, problems = check_line(up, line)
            total += n
            for p in problems:
                print(f"{f}:{i}: {p}")
                bad += 1
        for at, p in check_continued(up, text):
            if f"`{p.split('`')[1]}`" not in text:  # a full citation is check_line's
                print(f"{f}:{text.count(chr(10), 0, at) + 1}: {p}")
                bad += 1
        for m in SECTION.finditer(text):
            total += 1
            if m.group(1) not in sections:
                print(f"{f}:{text.count(chr(10), 0, m.start()) + 1}: png-3.md has no section {m.group(1)}"
                      f" (cite a number one of its headings gives)")
                bad += 1
        k, problems = check_named(up, text)
        against += k
        for at, p in problems:
            print(f"{f}:{text.count(chr(10), 0, at) + 1}: {p}")
            bad += 1
    print(f"citations: {'ok' if not bad else f'{bad} bad'} ({total} checked, {against} against the name they cite)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
