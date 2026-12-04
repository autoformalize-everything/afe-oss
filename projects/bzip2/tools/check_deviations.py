#!/usr/bin/env python3
"""Checks that the deviation ledger and the `Quirks` structure say the same thing.

  * every field of `Bzip2.Spec.Quirks` (spec/Bzip2/Spec/Quirks.lean) has exactly one entry
    `### \\`field\\`` under "## Ledger" in docs/DEVIATIONS.md, and every entry names a field;
  * every entry has its parts: `**C:**` with at least one citation (`file.c:LINE`), `**Rule:**`,
    `**C behaviour:**`, `**Classification:**` (exactly one of benign_extension, spec_ambiguity,
    suspected_bug) and `**Witness:**` naming a definition `wName`;
  * that witness is defined in checks/spec/quirks.lean, which checks it with the field off
    (`{ Quirks.upstream with field := false }`);
  * `Quirks.strict` sets every field to false and `Quirks.upstream` every field to true.

Prints every problem as `check_deviations: <what>`; exit status 1 if any. Run from
projects/bzip2 (tools/verify.sh runs it in the `sources` stage).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
QUIRKS = PROJECT / "spec/Bzip2/Spec/Quirks.lean"
LEDGER = PROJECT / "docs/DEVIATIONS.md"
CHECK = PROJECT / "checks/spec/quirks.lean"
CLASSES = ("benign_extension", "spec_ambiguity", "suspected_bug")
PARTS = ("C", "Rule", "C behaviour", "Classification", "Witness")
CITATION = re.compile(r"\b[\w-]+\.[ch]:\d+")


def quirk_fields(text: str) -> list[str]:
    m = re.search(r"^structure Quirks where\n(.*?)^\s*deriving", text, re.S | re.M)
    if not m:
        return []
    body = re.sub(r"/--.*?-/", "", m.group(1), flags=re.S)
    return re.findall(r"^\s+(\w+)\s*:\s*Bool\b", body, re.M)


def mode_values(text: str, mode: str) -> dict[str, str]:
    m = re.search(rf"^def {mode} : Quirks where\n((?:\s+\w+ := \w+\n)+)", text, re.M)
    return dict(re.findall(r"^\s+(\w+) := (\w+)", m.group(1), re.M)) if m else {}


def ledger_entries(text: str, problems: list[str]) -> dict[str, str]:
    m = re.search(r"^## Ledger\n(.*?)(?=^## |\Z)", text, re.S | re.M)
    if not m:
        problems.append(f"{LEDGER.name}: no `## Ledger` section")
        return {}
    entries: dict[str, str] = {}
    for head, body in re.findall(r"^### ([^\n]*)\n(.*?)(?=^### |\Z)", m.group(1), re.S | re.M):
        name = re.fullmatch(r"`(\w+)`", head.strip())
        if not name:
            problems.append(f"{LEDGER.name}: entry `### {head}` must be a field name in backticks")
            continue
        if name.group(1) in entries:
            problems.append(f"{LEDGER.name}: two entries for `{name.group(1)}`")
        entries[name.group(1)] = body
    return entries


def part(body: str, label: str) -> str | None:
    """The text of the bullet `- **label:** ...`, with its continuation lines."""
    m = re.search(rf"^- \*\*{re.escape(label)}:\*\*(.*?)(?=^- \*\*|\Z)", body, re.S | re.M)
    return m.group(1).strip() if m else None


def check_entry(field: str, body: str, check_text: str, problems: list[str]) -> None:
    where = f"{LEDGER.name}: `{field}`"
    for label in PARTS:
        if not part(body, label):
            problems.append(f"{where}: no `**{label}:**` part")
    c = part(body, "C") or ""
    if c and not CITATION.search(c):
        problems.append(f"{where}: `**C:**` cites no `file.c:LINE`")
    cls = part(body, "Classification") or ""
    found = [k for k in CLASSES if f"`{k}`" in cls]
    if cls and len(found) != 1:
        problems.append(f"{where}: classification must be exactly one of {', '.join(CLASSES)}")
    witness = part(body, "Witness") or ""
    w = re.match(r"`(w\w+)`", witness)
    if witness and not w:
        problems.append(f"{where}: `**Witness:**` must start with the witness's name, `wName`")
    elif w:
        name = w.group(1)
        if not re.search(rf"^def {name}\b", check_text, re.M):
            problems.append(f"{where}: witness {name} is not defined in {CHECK.relative_to(PROJECT)}")
        elif not re.search(rf"\b{name}\s*\{{\s*Quirks\.upstream with {field} := false\s*\}}", check_text):
            problems.append(f"{where}: {CHECK.relative_to(PROJECT)} never decodes {name} with {field} off")


def main() -> int:
    if not QUIRKS.exists() and not LEDGER.exists():  # a new project, before its spec/quirks task
        print(f"check_deviations: ok (no {QUIRKS.relative_to(PROJECT)} or {LEDGER.relative_to(PROJECT)} yet)")
        return 0
    if not QUIRKS.exists():
        print(f"check_deviations: {LEDGER.relative_to(PROJECT)} exists but {QUIRKS.relative_to(PROJECT)} does not")
        return 1
    problems: list[str] = []
    quirks_text = QUIRKS.read_text()
    fields = quirk_fields(quirks_text)
    if not fields:
        problems.append(f"{QUIRKS.name}: no `structure Quirks` with Bool fields found")
    for mode, want in (("strict", "false"), ("upstream", "true")):
        values = mode_values(quirks_text, mode)
        for f in fields:
            if values.get(f) != want:
                problems.append(f"{QUIRKS.name}: Quirks.{mode} must set {f} := {want}")
    entries = ledger_entries(LEDGER.read_text(), problems)
    check_text = CHECK.read_text() if CHECK.exists() else ""
    for f in fields:
        if f not in entries:
            problems.append(f"{LEDGER.name}: no entry for the Quirks field `{f}`")
    for name, body in entries.items():
        if name not in fields:
            problems.append(f"{LEDGER.name}: entry `{name}` is not a field of Quirks")
        else:
            check_entry(name, body, check_text, problems)
    for p in problems:
        print(f"check_deviations: {p}")
    print(f"check_deviations: {'ok' if not problems else f'{len(problems)} problem(s)'} "
          f"({len(fields)} quirks, {len(entries)} ledger entries)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
