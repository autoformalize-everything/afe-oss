#!/usr/bin/env python3
"""The leanmlir track's check of one function (CONTRACT.md §5); `check-task.sh <f>` runs it.

Exit 0 only if all of these hold for function `f`, starting from a clean build of fn/<f>/:
1. results/<f>.toml parses and has every field, with `function = f` and a level L0..L4;
2. the C sources (upstream/, the library's .c and .h) have the hashes in upstream.sha256;
3. fn/<f>/Program.lean and fn/<f>/ir.ll regenerate identically (tools/import_c.py --check);
4. there is no `sorry`, `admit` or `axiom` under fn/<f>/ (comments and strings ignored);
5. (no longer used: the Oracle copies of the nightly toolchain; see 8)
6. every module under fn/<f>/ builds;
7. each theorem in `theorems` exists and rests only on propext, Classical.choice, Quot.sound;
8. from L1 up, each theorem is about the imported program: its statement reaches
   `Bzip2LeanMLIR.Fn.<f>.fn` (directly or through the track's definitions);
   from L2 up, it also reaches the `oracle` named, which must be defined in the bzip2 project's
   Oracle (a module `Bzip2.Oracle.*`, imported, not a copy); from L3 up, each entry of `uses` has
   its own record at L2 or above (L1 for a callee that oracle-map.tsv gives no Oracle function).
Each failure is printed on a line starting with `check-task: FAIL`.
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

try:
    import tomllib
except ImportError:                  # Python < 3.11
    tomllib = None

TRACK = Path(__file__).resolve().parents[1]
PROJECT = TRACK.parent
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
TRIAL_DIR = TRACK.parent / "trial"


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
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FN_NS = "Bzip2LeanMLIR.Fn"

fails: list[str] = []


def fail(f: str, msg: str):
    print(f"check-task: FAIL {f}: {msg}")
    fails.append(msg)


def run(cmd: list[str], log: Path | None = None, cwd: Path = TRACK) -> subprocess.CompletedProcess:
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if log:
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(p.stdout + p.stderr)
    return p


def load_record(f: str):
    path = TRACK / "results" / f"{f}.toml"
    if not path.exists():
        fail(f, f"no results/{f}.toml")
        return None
    if tomllib is None:
        fail(f, "python3 has no tomllib (needs 3.11+)")
        return None
    try:
        rec = tomllib.loads(path.read_text())
    except Exception as e:  # noqa: BLE001
        fail(f, f"results/{f}.toml does not parse: {e}")
        return None
    for k, t in FIELDS.items():
        if k not in rec:
            fail(f, f"results/{f}.toml has no `{k}`")
        elif not isinstance(rec[k], t):
            fail(f, f"results/{f}.toml: `{k}` is not a {t.__name__}")
    if "terminates" in rec and not isinstance(rec["terminates"], bool):
        fail(f, f"results/{f}.toml: `terminates` is not a bool")  # optional, trial/CONTRACT.md section 8
    if rec.get("function") != f:
        fail(f, f"results/{f}.toml: function = {rec.get('function')!r}, not {f!r}")
    if rec.get("level") not in LEVELS:
        fail(f, f"results/{f}.toml: level {rec.get('level')!r} is not one of {LEVELS}")
    return rec


def check_sources(f: str):
    for line in (TRACK / "upstream.sha256").read_text().splitlines():
        h, name = line.split()
        p = PROJECT / name
        if not p.exists() or hashlib.sha256(p.read_bytes()).hexdigest() != h:
            fail(f, f"{name} is not upstream's (SHA-256 differs from upstream.sha256)")


def module_name(p: Path) -> str:
    return ".".join(p.relative_to(TRACK / "fn").with_suffix("").parts)


CHECK_LEAN = r"""
open Lean Elab Command in
/-- Constants that `start` reaches through the track's own definitions. -/
def afeReach (env : Environment) : Nat → List Name → NameSet → NameSet
  | 0, _, seen => seen
  | _, [], seen => seen
  | k + 1, n :: rest, seen =>
    if seen.contains n then afeReach env k rest seen else
    let seen := seen.insert n
    let next := match env.find? n with
      | some (.defnInfo d) =>
        if (`Bzip2LeanMLIR).isPrefixOf n then d.value.getUsedConstants.toList else []
      | _ => []
    afeReach env k (next ++ rest) seen

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  for (thm, targets) in AFE_THEOREMS do
    match env.find? thm with
    | none => logInfo m!"AFE-MISSING {thm}"
    | some ci =>
      let axs ← Lean.collectAxioms thm
      logInfo m!"AFE-AXIOMS {thm} {axs.toList}"
      let reach := afeReach env 100000 ci.type.getUsedConstants.toList {}
      for t in targets do
        -- a private oracle (`private def`) is matched by its user-facing name
        let t' := (reach.toList.find? fun n => n == t || Lean.privateToUserName? n == some t).getD t
        logInfo m!"AFE-REACH {thm} {t} {reach.contains t'}"
        let mod := (env.getModuleIdxFor? t').map fun i => env.header.moduleNames[i.toNat]!
        logInfo m!"AFE-MODULE {t} {mod.getD `none}"
"""


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: check-task.sh FUNCTION", file=sys.stderr)
        return 2
    f = sys.argv[1]
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", f):
        print(f"check-task: bad function name {f!r}", file=sys.stderr)
        return 2
    logs = TRACK / "build" / "check" / f
    shutil.rmtree(logs, ignore_errors=True)
    logs.mkdir(parents=True, exist_ok=True)

    p = run(["sh", "tools/prepare.sh"])
    if p.returncode != 0:
        fail(f, f"tools/prepare.sh: {p.stderr.strip()}")
        return 1

    rec = load_record(f)
    check_sources(f)

    d = TRACK / "fn" / f
    if not (d / "Program.lean").exists():
        fail(f, f"no fn/{f}/Program.lean (run tools/import_c.py {f})")
        return 1
    if shutil.which("clang-19") is None:
        fail(f, "clang-19 is not on the PATH: run in the image afe-bzip2-leanmlir:dev")
    else:
        p = run([sys.executable, "tools/import_c.py", "--check", f], logs / "import.log")
        if p.returncode != 0:
            fail(f, "fn/<f>/Program.lean or ir.ll does not regenerate identically "
                    f"(build/check/{f}/import.log):\n{(p.stdout + p.stderr).strip()[:2000]}")

    files = sorted(d.rglob("*.lean"))
    p = run([sys.executable, str(PROJECT / "tools" / "lean_holes.py"), *map(str, files)])
    if p.stdout.strip():
        fail(f, "sorry/admit/axiom under fn/:\n" + p.stdout.strip())

    # a clean build of the function's modules
    for sub in ("lib/lean", "ir"):
        shutil.rmtree(TRACK / ".lake" / "build" / sub / f, ignore_errors=True)
    mods = [module_name(x) for x in files]
    p = run(["lake", "build", *mods], logs / "build.log")
    if p.returncode != 0:
        errs = [l for l in (p.stdout + p.stderr).splitlines() if "error" in l][:20]
        fail(f, f"lake build of fn/{f}/ failed (build/check/{f}/build.log):\n" + "\n".join(errs))
        return 1

    if rec is None:
        return 1
    level = LEVELS.index(rec["level"]) if rec.get("level") in LEVELS else 0
    thms = rec.get("theorems", [])
    if level >= 1 and not thms:
        fail(f, f"level {rec['level']} with no theorems")
    if level >= 2 and not rec.get("oracle"):
        fail(f, f"level {rec['level']} with no oracle")
    if level >= 1 and not rec.get("preconditions"):
        fail(f, f"level {rec['level']} with no preconditions listed (write \"none\" if there are none)")
    if thms:
        targets = []
        if level >= 1:
            targets.append(f"{FN_NS}.{f}.fn")
        if level >= 2 and rec.get("oracle"):
            targets.append(rec["oracle"])
        tl = ", ".join(f"(`{t}, [{', '.join('`' + x for x in targets)}])" for t in thms)
        src = "import Lean\n" + "".join(f"import {m}\n" for m in mods) + \
            CHECK_LEAN.replace("AFE_THEOREMS", f"([{tl}] : List (Lean.Name × List Lean.Name))")
        chk = logs / "theorems.lean"
        chk.write_text(src)
        p = run(["lake", "env", "lean", str(chk)], logs / "theorems.log")
        out = p.stdout + p.stderr
        if p.returncode != 0 and "AFE-" not in out:
            fail(f, f"the theorem check did not run (build/check/{f}/theorems.log):\n{out[:2000]}")
        for t in thms:
            if f"AFE-MISSING {t}" in out:
                fail(f, f"theorem {t} does not exist")
                continue
            m = re.search(rf"AFE-AXIOMS {re.escape(t)} \[(.*?)\]", out, re.S)
            if not m:
                fail(f, f"no axioms reported for {t}")
            else:
                axs = {a.strip() for a in m.group(1).split(",") if a.strip()}
                bad = axs - ALLOWED_AXIOMS
                if bad:
                    fail(f, f"{t} rests on {sorted(bad)}")
            for tg in targets:
                if f"AFE-REACH {t} {tg} false" in out:
                    what = "the imported program" if tg.endswith(".fn") else "the oracle"
                    fail(f, f"{t} is not about {what} `{tg}`")
                elif f"AFE-REACH {t} {tg} true" not in out:
                    fail(f, f"could not check that {t} mentions {tg}")
        if level >= 2 and rec.get("oracle"):
            o = rec["oracle"]
            m = re.search(rf"AFE-MODULE {re.escape(o)} (\S+)", out)
            if not m or not m.group(1).startswith("Bzip2.Oracle."):
                fail(f, f"the oracle `{o}` is not defined in the Oracle (a module Bzip2.Oracle.*), "
                        f"but in {m.group(1) if m else 'no module found'}")
    if level >= 3:
        for u in rec.get("uses", []):
            q = TRACK / "results" / f"{u}.toml"
            try:
                ul = tomllib.loads(q.read_text()).get("level")
            except Exception:  # noqa: BLE001
                ul = None
            # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
            need = 1 if oracleless(u) else 2
            if ul not in LEVELS or LEVELS.index(ul) < need:
                fail(f, f"uses {u}, whose record is not at L{need} or above")
    if not fails:
        print(f"check-task: OK {f} ({rec['level']})")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
