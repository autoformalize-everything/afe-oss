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
The Lean statement analysis also checks duplicate hypotheses, hypotheses on a different or
constructed environment, and calls with explicit or hidden quirk settings.

And the ones of the stack (bridge/README.md, "The stack"):
* control: the committed records of `BZ2_bzlibVersion` (bound 0, no call) and of
  `BZ2_hbMakeCodeLengths` (bound 5216, a call) pass;
* a record with no `stack`, one whose `stack` is negative or not a number, and one whose `stack`
  differs from the numeral of `<f>_stack` fail;
* a record that does not list `<f>_stack` fails;
* a record that lists a theorem about the lifted function that does not take `StackRoom` fails.
The Lean statement analysis also checks the `StackRoom` hypotheses of a statement: none, one
(with each numeral), two, one that binds only a conjunct, one under a definition that is unfolded
(`Spec`); and the hypotheses of a `<f>_stack` theorem: its `StackRoom`s, `Env.CallsFit` and
others. CallsFit cases check the literal pairs, the exact set of targets, library and
external budgets, and the frame plus the largest callee (including a 5216-byte callee).
Usage (from projects/bzip2): python3 bridge/tests/check_quirks.py <scratch directory>
"""

from __future__ import annotations

import contextlib
import io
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


def statement_cases(out: Path) -> tuple[int, int]:
    """Run the checker's statement analysis on elaborated Lean declarations."""
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(BRIDGE / "tools"))
    from check_task import LEAN_QUIRK_SHAPE, QUIRKS

    path = out / "Statements.lean"
    path.write_text(f"""import Lean
import fn.BZ2_bzCompressEnd.Example
{LEAN_QUIRK_SHAPE}
open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_bzCompressEnd
namespace CheckerTests
theorem explicit (E : Env) (_ : E.quirks.cmpDeadPtr = true) :
    lifted E 0 .null = lifted E 0 .null := rfl
theorem duplicate (E : Env) (_ : E.quirks.cmpDeadPtr = true) (_ : E.quirks.cmpDeadPtr = true) :
    lifted E 0 .null = lifted E 0 .null := rfl
theorem wrongEnv (E other : Env) (_ : other.quirks.cmpDeadPtr = true) :
    lifted E 0 .null = lifted E 0 .null := rfl
theorem updatedHyp (E : Env) (_ : ({{E with quirks := Quirks.strict}}).quirks.cmpDeadPtr = true) :
    lifted E 0 .null = lifted E 0 .null := rfl
theorem updatedCall (E : Env) :
    entry {{E with quirks := Quirks.strict}} 0 [] = entry {{E with quirks := Quirks.strict}} 0 [] := rfl
theorem hiddenEnabled :
    lifted (Example.envQ true) 0 .null = lifted (Example.envQ true) 0 .null := rfl
end CheckerTests

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let fields := getStructureFields env `{QUIRKS}
  let calls := #[`{CE}lifted, `{CE}entry]
  for n in [`explicit, `duplicate, `wrongEnv, `updatedHyp, `updatedCall, `hiddenEnabled] do
    let info ← getConstInfo (`CheckerTests ++ n)
    let (hs, other, quantified) ← liftTermElabM <| quirkShape fields calls info.type
    IO.println s!"statement {{n}} {{hs}} {{other}} {{quantified}}"
""")
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=PROJECT,
                       capture_output=True, text=True)
    (out / "statements.log").write_text(p.stdout + p.stderr)
    cases = {
        "explicit": "[cmpDeadPtr] 0 true",
        "duplicate": "[cmpDeadPtr] 1 true",
        "wrongEnv": "[] 1 true",
        "updatedHyp": "[] 1 true",
        "updatedCall": "[] 1 false",
        "hiddenEnabled": "[] 0 false",
    }
    if p.returncode:
        print(f"check-quirks: statement analysis failed:\n{p.stdout}{p.stderr}")
        return 0, len(cases)
    passed = 0
    lines = p.stdout.splitlines()
    for name, expected in cases.items():
        if f"statement {name} {expected}" in lines:
            print(f"check-quirks: {name}: {'passes' if name == 'explicit' else 'fails'} as it should")
            passed += 1
        else:
            print(f"check-quirks: expected {name} {expected}, got {p.stdout}")
    return passed, len(cases)


STACK_STATEMENTS = {
    # name: (leaves of the conclusions with the numerals of the StackRooms binding each,
    #        (the StackRooms, (the CallsFit lists, the number of other propositions)))
    "noRoom": ("[[]]", "([], ([], 0))"),
    "room0": ("[[0]]", "([0], ([], 0))"),
    "room16": ("[[16]]", "([16], ([], 0))"),
    "twoRooms": ("[[0, 16]]", "([0, 16], ([], 0))"),
    "inConjunct": ("[[], [0]]", "([], ([], 0))"),
    "viaSpec": ("[[0]]", "([], ([], 0))"),
    "fitsHyp": ("[[5216]]", '([5216], ([[["BZ2_hbMakeCodeLengths",5216],["*",0]]], 0))'),
    "variableBudget": ("[[0]]", "([0], ([null], 0))"),
    "wrongBudgetEnv": ("[[0]]", "([0], ([], 1))"),
    "otherHyp": ("[[0]]", "([0], ([], 1))"),
}


def stack_statement_cases(out: Path) -> tuple[int, int]:
    """Run the checker's analysis of `StackRoom` hypotheses on elaborated Lean declarations."""
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(BRIDGE / "tools"))
    from check_task import LEAN_STACK_SHAPE

    path = out / "StackStatements.lean"
    run = "(entry E 0 []).run m = (entry E 0 []).run m"
    path.write_text(f"""import Lean
import fn.BZ2_bzlibVersion.Spec
import fn.BZ2_bzlibVersion.Stack
{LEAN_STACK_SHAPE}
open Bzip2.Bridge Bzip2.Bridge.Fn.BZ2_bzlibVersion
namespace CheckerTests
theorem noRoom (E : Env) (m : Mem) : {run} := rfl
theorem room0 (E : Env) (m : Mem) (_ : StackRoom E m 0) : {run} := rfl
theorem room16 (E : Env) (m : Mem) (_ : StackRoom E m 16) : {run} := rfl
theorem twoRooms (E : Env) (m : Mem) (_ : StackRoom E m 0) (_ : StackRoom E m 16) : {run} := rfl
theorem inConjunct (E : Env) (m : Mem) : {run} ∧ (StackRoom E m 0 → {run}) :=
  ⟨rfl, fun _ => rfl⟩
theorem viaSpec (E : Env) : Spec E (entry E 1) := entry_spec E 1 (by omega)
theorem fitsHyp (E : Env) (_ : E.CallsFit [("BZ2_hbMakeCodeLengths", 5216), ("*", 0)])
    (m : Mem) (_ : StackRoom E m 5216) : {run} := rfl
theorem variableBudget (E : Env) (n : Nat) (_ : E.CallsFit [("f", n)])
    (m : Mem) (_ : StackRoom E m 0) : {run} := rfl
theorem wrongBudgetEnv (E : Env) (_ : ({{E with stack := 99}}).CallsFit [("f", 0)])
    (m : Mem) (_ : StackRoom E m 0) :
    {run} := rfl
theorem otherHyp (E : Env) (m : Mem) (_ : StackRoom E m 0) (_ : 1 = 1) : {run} := rfl
end CheckerTests

open Lean Elab Command in
#eval show CommandElabM Unit from do
  for n in [{", ".join(f"`{k}" for k in STACK_STATEMENTS)}] do
    let info ← getConstInfo (`CheckerTests ++ n)
    let leaves ← liftTermElabM <| stackLeaves [] info.type
    let (rooms, fits, other) ← liftTermElabM <| stackBinders info.type
    let binders := (rooms, (Lean.toJson fits).compress, other)
    IO.println s!"stack-statement {{n}} leaves {{leaves}} binders {{binders}}"
""")
    p = subprocess.run(["lake", "env", "lean", str(path)], cwd=PROJECT,
                       capture_output=True, text=True)
    (out / "stack-statements.log").write_text(p.stdout + p.stderr)
    if p.returncode:
        print(f"check-quirks: stack statement analysis failed:\n{p.stdout}{p.stderr}")
        return 0, len(STACK_STATEMENTS)
    passed = 0
    lines = p.stdout.splitlines()
    for name, (leaves, binders) in STACK_STATEMENTS.items():
        if f"stack-statement {name} leaves {leaves} binders {binders}" in lines:
            print(f"check-quirks: stack statement {name}: {leaves} {binders} as it should")
            passed += 1
        else:
            print(f"check-quirks: expected stack statement {name} leaves {leaves} binders "
                  f"{binders}, got {p.stdout}")
    return passed, len(STACK_STATEMENTS)


def call_cases() -> tuple[int, int]:
    """Feed the checker budgets for real lifted functions without modifying their proofs."""
    import check_task

    send = [("BZ2_hbMakeCodeLengths", 5216), ("BZ2_hbAssignCodes", 0), ("bsW", 0),
            ("BZ2_bz__AssertH__fail", 0), ("fprintf", 0)]
    stdio = [("fgetc", 0), ("ungetc", 0)]
    cases = [
        ("positive-callee", "sendMTFValues", 5312, [send], ""),
        ("wrong-total", "sendMTFValues", 5216, [send], "frame 96 + largest callee bound 5216"),
        ("wrong-library-bound", "sendMTFValues", 96,
         [[("BZ2_hbMakeCodeLengths", 0)] + send[1:]], "its record says 5216"),
        ("missing-name", "myfeof", 0, [stdio[:1]], "exactly once"),
        ("extra-name", "myfeof", 0, [stdio + [("exit", 0)]], "exactly once"),
        ("duplicate-name", "myfeof", 0, [stdio + stdio], "exactly once"),
        ("external-bound", "myfeof", 16, [[("fgetc", 16), ("ungetc", 0)]], "must have bound 0"),
        ("nonliteral", "myfeof", 0, [None], "literal list"),
        ("two-fits", "myfeof", 0, [stdio, stdio], "got 2"),
        ("unneeded-fits", "BZ2_bzlibVersion", 0, [[]], "expected 0"),
        ("missing-indirect", "BZ2_bzCompressEnd", 0, [], "expected 1"),
        ("one-target", "BZ2_bzCompressEnd", 0, [[("bzfree", 0)]], "exactly once"),
    ]
    passed = 0
    for case, name, x, fits, expected in cases:
        with contextlib.redirect_stdout(io.StringIO()) as log:
            check_task.check_calls(name, x, fits)
        actual = log.getvalue()
        if (expected in actual if expected else not actual):
            print(f"check-quirks: {case}: {'fails' if expected else 'passes'} as it should")
            passed += 1
        else:
            print(f"check-quirks: {case}: expected {expected!r}, got {actual!r}")
    return passed, len(cases)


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


def edit_stack(value: str | None):
    """Replace the `stack = ...` line by `value`, or drop it."""
    def go(text: str) -> str:
        new, n = re.subn(r"^stack = .*\n", "" if value is None else f"stack = {value}\n", text,
                         count=1, flags=re.M)
        assert n == 1, "no stack line in the record"
        return new
    return go


def edit_theorem_list(change):
    """Rewrite the record's list of theorems with `change` (a function of the list of names)."""
    def go(text: str) -> str:
        m = re.search(r"theorems = \[(.*?)\n\]\n", text, flags=re.S)
        assert m, "no theorems list in the record"
        names = change(re.findall(r'"([^"]+)"', m.group(1)))
        body = "theorems = [\n" + "".join(f'  "{n}",\n' for n in names) + "]\n"
        return text[:m.start()] + body + text[m.end():]
    return go


BV = "Bzip2.Bridge.Fn.BZ2_bzlibVersion."
HM = "Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths."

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
    ("stack-and-quirk-only", "BZ2_bzCompressEnd",
     edit_theorems(["BZ2_bzCompressEnd_stack"] + UNDER_QUIRK), False,
     "no theorem that holds without a quirk"),
    ("quirks-not-a-list", "BZ2_bzCompressEnd", edit_quirks('"cmpDeadPtr"'), False,
     "`quirks` is not a list"),
    ("stack-control", "BZ2_bzlibVersion", lambda t: t, True, "ok (L1)"),
    ("stack-control-with-calls", "BZ2_hbMakeCodeLengths", lambda t: t, True, "ok (L4)"),
    ("stack-missing", "BZ2_bzlibVersion", edit_stack(None), False, "with no `stack`"),
    ("stack-negative", "BZ2_bzlibVersion", edit_stack("-16"), False,
     "`stack` is not a number of bytes"),
    ("stack-not-a-number", "BZ2_bzlibVersion", edit_stack('"0"'), False, "`stack`"),
    ("stack-differs", "BZ2_bzlibVersion", edit_stack("16"), False,
     f"{BV}BZ2_bzlibVersion_stack: its StackRoom is for 0 bytes, the record's `stack` is 16"),
    ("stack-differs-5216", "BZ2_hbMakeCodeLengths", edit_stack("5200"), False,
     f"{HM}BZ2_hbMakeCodeLengths_stack: its StackRoom is for 5216 bytes, the record's `stack` "
     "is 5200"),
    ("stack-theorems-differ", "BZ2_hbMakeCodeLengths", edit_stack("5200"), False,
     f"{HM}entry_spec: every conclusion it states must take exactly one `StackRoom` for the "
     "record's `stack` = 5200 bytes"),
    ("stack-not-listed", "BZ2_bzlibVersion",
     edit_theorem_list(lambda ts: [t for t in ts if not t.endswith("_stack")]), False,
     f"the record does not list {BV}BZ2_bzlibVersion_stack"),
    ("stack-theorem-without-room", "BZ2_bzlibVersion",
     edit_theorem_list(lambda ts: ts + [f"{BV}Example.no_stop"]), False,
     f"{BV}Example.no_stop: every conclusion it states must take exactly one `StackRoom` for the "
     "record's `stack` = 0 bytes (one takes none)"),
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
    passed, total = statement_cases(out)
    bad += total - passed
    passed2, total2 = stack_statement_cases(out)
    bad += total2 - passed2
    total += total2
    passed3, total3 = call_cases()
    bad += total3 - passed3
    total += total3
    total += len(CASES)
    print(f"check-quirks: {total - bad}/{total} as expected")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
