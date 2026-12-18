#!/usr/bin/env python3
"""Tests of the quirk checks of bridge/tools/check_task.py (run by tests/run-checks.sh).

Each case copies bridge/results/ to a scratch directory, changes one record in it, and runs
`check_task.py --results <copy> --no-rebuild <function>`, so the check reads the modified record
and the real, built modules and theorems. A case says whether the check must pass, and for a
failing one the line it must print.

The cases are the ones of the contract of quirks (bridge/README.md, "Quirks"):
* control: the committed record of `BZ2_bzCompressEnd`, which has theorems under `cmpDeadPtr`,
  passes;
* a record whose theorems need a quirk it does not list fails;
* a record listing a quirk that no theorem's statement mentions fails;
* a record listing a name that is not a field of `Quirks` fails;
* a record whose theorems list a theorem under a quirk before a strict one fails;
* a record whose only theorems are under a quirk fails (the level is the strict theorems');
* a `quirks` that is not a list of strings fails.
Usage (from projects/bzip2): python3 bridge/tests/check_quirks.py <scratch directory>
"""

from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
BRIDGE = PROJECT / "bridge"
CE = "Bzip2.Bridge.Fn.BZ2_bzCompressEnd."
STRICT = ["BZ2_bzCompressEnd_param_error", "BZ2_bzCompressEnd_refines", "entry_spec"]
UNDER_QUIRK = ["BZ2_bzCompressEnd_param_error_dead_owner", "BZ2_bzCompressEnd_dead_owner_passes"]


def theorems(names: list[str]) -> str:
    return "theorems = [\n" + "".join(f'  "{CE}{n}",\n' for n in names) + "]\n"


def edit_theorems(names: list[str]):
    def go(text: str) -> str:
        new, n = re.subn(r"theorems = \[.*?\n\]\n", lambda _: theorems(names), text, count=1,
                         flags=re.S)
        assert n == 1, "no theorems list in the record"
        return new
    return go


def edit_quirks(value: str | None):
    """Replace the `quirks = ...` line by `value`, or drop it."""
    def go(text: str) -> str:
        new, n = re.subn(r"^quirks = .*\n", "" if value is None else f"quirks = {value}\n", text,
                         count=1, flags=re.M)
        if n == 0 and value is not None:  # a record without the field: add it after `theorems`
            new = re.sub(r"(theorems = \[.*?\n\]\n)", lambda m: m.group(1) + f"quirks = {value}\n",
                         text, count=1, flags=re.S)
        return new
    return go


# (name, function, how to change its record, whether the check passes, text its output must have)
CASES = [
    ("control", "BZ2_bzCompressEnd", lambda t: t, True, "ok (L3)"),
    ("needs-but-unlisted", "BZ2_bzCompressEnd", edit_quirks(None), False,
     "needs the quirk cmpDeadPtr, which the record does not list"),
    ("listed-but-unneeded", "BZ2_hbAssignCodes", edit_quirks('["cmpDeadPtr"]'), False,
     "the record lists cmpDeadPtr, which no theorem's statement mentions"),
    ("not-a-field", "BZ2_bzCompressEnd", edit_quirks('["cmpDeadPtr", "noSuchQuirk"]'), False,
     "noSuchQuirk is not a field of Quirks"),
    ("quirk-theorems-first", "BZ2_bzCompressEnd",
     edit_theorems(UNDER_QUIRK + STRICT), False, "list the strict theorems first"),
    ("only-quirk-theorems", "BZ2_bzCompressEnd", edit_theorems(UNDER_QUIRK), False,
     "no theorem that holds without a quirk"),
    ("quirks-not-a-list", "BZ2_bzCompressEnd", edit_quirks('"cmpDeadPtr"'), False,
     "`quirks` is not a list"),
]


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: python3 bridge/tests/check_quirks.py <scratch directory>")
        return 2
    out = Path(sys.argv[1]).resolve()
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    bad = 0
    for name, f, edit, passes, text in CASES:
        d = out / name
        shutil.copytree(BRIDGE / "results", d)
        rec = d / f"{f}.toml"
        rec.write_text(edit(rec.read_text()))
        p = subprocess.run(
            ["python3", str(BRIDGE / "tools" / "check_task.py"), "--results", str(d),
             "--no-rebuild", f],
            cwd=PROJECT, capture_output=True, text=True)
        (out / f"{name}.log").write_text(p.stdout + p.stderr)
        good = (p.returncode == 0) == passes and text in p.stdout
        if passes and not good:
            print(f"check-quirks: {name}: the check should pass, and printed:\n{p.stdout}")
        elif not good:
            print(f"check-quirks: {name}: the check should fail with `{text}` (exit "
                  f"{p.returncode}), and printed:\n{p.stdout}")
        else:
            print(f"check-quirks: {name}: {'passes' if passes else 'fails'} as it should")
        bad += not good
    print(f"check-quirks: {len(CASES) - bad}/{len(CASES)} as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
