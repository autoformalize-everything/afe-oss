#!/usr/bin/env python3
"""The bridge's per-function check (trial/CONTRACT.md §5): `bridge/check-task.sh <function>`.

Run in the image, from any directory. Exits 0 only if all of these hold, from a clean build of
the function's directory:
* bridge/results/<f>.toml parses and has every field of the contract, with a known level;
* the C sources are upstream's (bridge/upstream.sha256);
* bridge/fn/<f>/Lifted.lean is what bridge/tools/lift_llvm.py generates now;
* every module under bridge/fn/<f>/ builds (its build outputs are deleted first);
* there is no `sorry`, `admit` or `axiom` under bridge/fn/<f>/;
* each theorem in `theorems` exists, is a theorem, rests only on propext, Classical.choice and
  Quot.sound, and its statement mentions the lifted function (`Bzip2.Bridge.Fn.<f>.lifted` or
  `.entry`);
* from L1 up there is at least one theorem; from L2 up one of them also mentions the `oracle`;
  at L4 one of them also mentions a `Bzip2.Spec` constant; from L3 up each function in `uses` has
  a results record at L2 or above (L1 for a callee that oracle-map.tsv gives no Oracle function).
Each failure is printed on a line starting with `check-task: FAIL`.
"""

from __future__ import annotations

import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
BRIDGE = PROJECT / "bridge"
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
TRIAL_DIR = PROJECT / "trial"


def oracleless(f: str) -> bool:
    """trial/oracle-map.tsv gives f no Oracle function. CONTRACT.md section 8: such a function can
    only reach L1, and L1 is then enough for its callers' L3. The map decides, not f's record,
    whose `oracle` is also empty while f is below L2."""
    for line in (TRIAL_DIR / "oracle-map.tsv").read_text().splitlines()[1:]:
        cols = line.split("\t")
        if cols[0] == f:
            return len(cols) < 2 or not cols[1].strip()
    return False


FIELDS = {"function": str, "level": str, "theorems": list, "oracle": str, "preconditions": list,
          "uses": list, "blocked": str, "notes": str}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

failures: list[str] = []


def fail(msg: str) -> None:
    failures.append(msg)
    print(f"check-task: FAIL {msg}", flush=True)


def run(cmd: list[str], log: Path) -> bool:
    with open(log, "w") as fh:
        p = subprocess.run(cmd, cwd=PROJECT, stdout=fh, stderr=subprocess.STDOUT)
    return p.returncode == 0


def record(f: str) -> dict | None:
    path = BRIDGE / "results" / f"{f}.toml"
    if not path.exists():
        fail(f"no results record {path.relative_to(PROJECT)}")
        return None
    try:
        rec = tomllib.loads(path.read_text())
    except tomllib.TOMLDecodeError as e:
        fail(f"{path.relative_to(PROJECT)} does not parse: {e}")
        return None
    for k, t in FIELDS.items():
        if k not in rec:
            fail(f"{path.name}: no field `{k}`")
        elif not isinstance(rec[k], t):
            fail(f"{path.name}: `{k}` is not a {t.__name__}")
    if "terminates" in rec and not isinstance(rec["terminates"], bool):
        fail(f"{path.name}: `terminates` is not a bool")  # optional, trial/CONTRACT.md section 8
    if rec.get("function") != f:
        fail(f"{path.name}: function = {rec.get('function')!r}, not {f!r}")
    if rec.get("level") not in LEVELS:
        fail(f"{path.name}: level {rec.get('level')!r} is not one of {', '.join(LEVELS)}")
    return rec


def level(rec: dict) -> int:
    return LEVELS.index(rec["level"]) if rec.get("level") in LEVELS else -1


def check(f: str) -> None:
    if not re.fullmatch(r"\w+", f):
        fail(f"bad function name {f!r}")
        return
    rec = record(f)
    build = BRIDGE / "build" / "check" / f
    shutil.rmtree(build, ignore_errors=True)
    build.mkdir(parents=True)

    # The C sources.
    if not run(["sha256sum", "--quiet", "-c", "bridge/upstream.sha256"], build / "sources.log"):
        fail("the C sources differ from upstream's (bridge/upstream.sha256): "
             + (build / "sources.log").read_text().strip().replace("\n", "; "))

    # The lifted form.
    if not run(["python3", "bridge/tools/lift_llvm.py", f, "--check"], build / "lift.log"):
        fail("bridge/fn/%s/Lifted.lean is not what the lifter generates: %s"
             % (f, (build / "lift.log").read_text().strip()))

    fdir = BRIDGE / "fn" / f
    files = sorted(fdir.rglob("*.lean")) if fdir.exists() else []
    if not files:
        fail(f"nothing under bridge/fn/{f}/")
        return

    # No holes.
    holes = subprocess.run(["python3", "tools/lean_holes.py", *map(str, files)], cwd=PROJECT,
                           capture_output=True, text=True).stdout.strip()
    if holes:
        fail("sorry/admit/axiom under bridge/fn/%s/: %s" % (f, holes.replace("\n", "; ")))

    # A clean build of the function's directory.
    for d in (PROJECT / ".lake/build/lib/lean/fn" / f, PROJECT / ".lake/build/ir/fn" / f):
        shutil.rmtree(d, ignore_errors=True)
    mods = [".".join(p.relative_to(BRIDGE).with_suffix("").parts) for p in files]
    if not run(["lake", "build"] + [f"+{m}" for m in mods], build / "build.log"):
        errs = [ln for ln in (build / "build.log").read_text().splitlines() if ln.startswith("error")]
        fail(f"bridge/fn/{f}/ does not build (bridge/build/check/{f}/build.log): "
             + "; ".join(errs[:5]))
        return

    if rec is None:
        return
    lv = level(rec)
    thms = [t for t in rec.get("theorems", []) if isinstance(t, str)]
    if lv >= 1 and not thms:
        fail(f"level {rec['level']} with no theorems")
    if not thms:
        return

    # The theorems: kind, axioms, the constants their statements mention.
    lean = build / "Theorems.lean"
    names = ", ".join(f"`{t}" for t in thms)
    lean.write_text("\n".join(["import Lean"] + [f"import {m}" for m in mods] + [
        "",
        "open Lean Elab Command in",
        "#eval show CommandElabM Unit from do",
        "  let env ← getEnv",
        f"  for n in [{names}] do",
        "    match env.find? n with",
        '    | none => IO.println s!"check-task-thm {n} missing"',
        "    | some ci =>",
        '      let kind := if ci matches .thmInfo _ then "theorem" else "not-a-theorem"',
        "      let axs ← liftCoreM (Lean.collectAxioms n)",
        '      IO.println s!"check-task-thm {n} {kind} axioms {axs.toList} uses {ci.type.getUsedConstants.toList}"',
        "",
    ]))
    if not run(["lake", "env", "lean", str(lean)], build / "theorems.log"):
        fail(f"checking the theorems failed: {(build / 'theorems.log').read_text().strip()[:500]}")
        return
    info: dict[str, tuple[str, set[str], set[str]]] = {}

    def user_name(n: str) -> str:
        """A private constant's user-facing name: `_private.<Module>.<k>.<name>` gives `<name>`, so
        a record can name a `private def` oracle as it is written (or by its full name)."""
        m = re.match(r"_private\.(?:[^.]+\.)*?\d+\.(.+)$", n)
        return m.group(1) if m else n

    for ln in (build / "theorems.log").read_text().splitlines():
        m = re.match(r"check-task-thm (\S+) (missing|theorem|not-a-theorem)"
                     r"(?: axioms \[(.*?)\] uses \[(.*)\])?$", ln)
        if m:
            # a private constant counts under both its name and its user-facing one
            split = lambda s: {n for x in (s or "").split(",") if x.strip()
                               for n in (x.strip(), user_name(x.strip()))}
            info[m.group(1)] = (m.group(2), split(m.group(3)), split(m.group(4)))
    lifted = {f"Bzip2.Bridge.Fn.{f}.lifted", f"Bzip2.Bridge.Fn.{f}.entry"}
    oracle = rec.get("oracle", "")
    full = []
    for t in thms:
        kind, axs, used = info.get(t, ("missing", set(), set()))
        if kind != "theorem":
            fail(f"{t}: {kind}")
            continue
        if axs - AXIOMS:
            fail(f"{t} rests on {', '.join(sorted(axs - AXIOMS))}")
        if not used & lifted:
            fail(f"{t}: its statement is not about the lifted {f} (Bzip2.Bridge.Fn.{f}.lifted)")
            continue
        full.append((t, used))
    if lv >= 2:
        if not oracle:
            fail(f"level {rec['level']} with no `oracle`")
        elif not any(oracle in used for _, used in full):
            fail(f"level {rec['level']}: no theorem's statement mentions the oracle {oracle}")
    if lv >= 4 and not any(any(c.startswith("Bzip2.Spec.") for c in used) for _, used in full):
        fail("level L4: no theorem's statement mentions a Bzip2.Spec constant")
    if lv >= 3:
        for u in rec.get("uses", []):
            path = BRIDGE / "results" / f"{u}.toml"
            try:
                ur = tomllib.loads(path.read_text())
            except (OSError, tomllib.TOMLDecodeError):
                fail(f"uses {u}, which has no readable results record")
                continue
            # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
            need = 1 if oracleless(u) else 2
            if level(ur) < need:
                fail(f"uses {u}, whose results record is at {ur.get('level')}, below L{need}")


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: bridge/check-task.sh <function>")
        return 2
    f = sys.argv[1]
    check(f)
    if failures:
        print(f"check-task: {f}: FAILED ({len(failures)} failure(s))")
        return 1
    rec = tomllib.loads((BRIDGE / "results" / f"{f}.toml").read_text())
    print(f"check-task: {f}: ok ({rec['level']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
