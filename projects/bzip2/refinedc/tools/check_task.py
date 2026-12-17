#!/usr/bin/env python3
"""The check of one function of the RefinedC track (CONTRACT.md §5). Run it through
check-task.sh, which starts the toolchain image when `refinedc` is not on the PATH.

    python3 tools/check_task.py <f>

Checks, in order (each failure is printed on a line starting with `check-task: FAIL`):
1. results/<f>.toml parses and has every field of CONTRACT.md §4, with the right types;
2. fn/<f>/<f>.c is its skeleton plus annotation lines, and include/*.h are upstream's plus
   annotation lines (tools/fnskel.py);
3. no `Admitted`, `admit`, `sorry`, `Axiom`, `Parameter` or `Conjecture` under fn/<f>/, and every
   Rocq file is in fn/<f>/proofs/<f>/;
4. from a clean state (the generated files and _build_check/<f> deleted), `refinedc check`
   regenerates the Caesium code, spec and proof files and builds everything in fn/<f>/proofs/<f>/;
   for level "none" (not ingested) it must fail, with the error that `blocked` quotes;
5. from L1: `type_<f>`, the lemma RefinedC generates, is among `theorems`; each theorem exists and
   `Print Assumptions` shows only allowed axioms (ALLOWED_AXIOMS);
6. from L2: `oracle` is a Rocq constant that exists, and <f>'s own annotations mention it;
7. from L3: `uses` is <f>'s callees (targets.tsv), each with a record at L2 or above (L1 if
   oracle-map.tsv gives it no Oracle function), and the spec
   of each in fn/<f>/<f>.c is a copy of the one it was proved with (fnskel.py spec);
8. L4 is not defined for this track yet: it fails.
"""

from __future__ import annotations

import contextlib
import fcntl
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fnskel  # noqa: E402

HERE = fnskel.HERE
LEVELS = ["none", "L0", "L1", "L2", "L3", "L4"]
TRIAL_DIR = HERE.parent / "trial"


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
COQ_ROOT = "bzip2rc"
# Print Assumptions may show these; anything else fails. RefinedC's own typing library declares
# eq_rect_eq (theories/typing/axioms.v); the others are the usual consistent extensions of Rocq.
ALLOWED_AXIOMS = {
    "eq_rect_eq",                         # refinedc.typing.axioms.Ax.eq_rect_eq (UIP)
    "functional_extensionality_dep",      # Stdlib.Logic.FunctionalExtensionality
    "propositional_extensionality",       # Stdlib.Logic.PropExtensionality
    "proof_irrelevance",                  # Stdlib.Logic.ProofIrrelevance
    "classic",                            # Stdlib.Logic.Classical_Prop
}
FORBIDDEN_ANY = re.compile(r"\b(Admitted|admit|sorry)\b")
FORBIDDEN_V = re.compile(r"^\s*(Axiom|Axioms|Parameter|Parameters|Conjecture)\b", re.M)

failures = 0


def fail(msg: str) -> None:
    global failures
    failures += 1
    print(f"check-task: FAIL {msg}", flush=True)


def info(msg: str) -> None:
    print(f"check-task: {msg}", flush=True)


def theory(f: str) -> str:
    return f"{COQ_ROOT}.fn.{f}.{f}"


def type_lemma(f: str) -> str:
    return f"{theory(f)}.generated_proof_{f}.type_{f}"


def read_record(f: str) -> dict | None:
    p = HERE / "results" / f"{f}.toml"
    if not p.exists():
        fail(f"results/{f}.toml does not exist")
        return None
    try:
        rec = tomllib.loads(p.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as e:
        fail(f"results/{f}.toml does not parse: {e}")
        return None
    ok = True
    for k, ty in FIELDS.items():
        if k not in rec:
            fail(f"results/{f}.toml has no field `{k}`")
            ok = False
        elif not isinstance(rec[k], ty) or (ty is list and not all(isinstance(x, str) for x in rec[k])):
            fail(f"results/{f}.toml: `{k}` should be a {'list of strings' if ty is list else 'string'}")
            ok = False
    if "terminates" in rec and not isinstance(rec["terminates"], bool):
        fail(f"results/{f}.toml: `terminates` should be a boolean")  # optional, trial/CONTRACT.md section 8
        ok = False
    if not ok:
        return None
    if rec["function"] != f:
        fail(f"results/{f}.toml: function = {rec['function']!r}, expected {f!r}")
    if rec["level"] not in LEVELS:
        fail(f"results/{f}.toml: level = {rec['level']!r}, expected one of {', '.join(LEVELS)}")
        return None
    if rec["level"] == "none" and not rec["blocked"]:
        fail(f"results/{f}.toml: level \"none\" needs `blocked` to say why")
    return rec


def scan_files(f: str) -> None:
    d = HERE / "fn" / f
    proofs = d / "proofs" / f
    for p in sorted(d.rglob("*")):
        if not p.is_file() or p.name.startswith("generated_"):
            continue
        rel = p.relative_to(HERE)
        if p.suffix == ".v" and p.parent != proofs:
            fail(f"{rel}: Rocq files go in fn/{f}/proofs/{f}/ (only that directory is built)")
        if p.suffix not in (".v", ".c", ".h"):
            continue
        text = p.read_text(encoding="latin-1")
        for m in FORBIDDEN_ANY.finditer(text):
            fail(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: `{m.group(1)}`")
        if p.suffix == ".v":
            for m in FORBIDDEN_V.finditer(text):
                fail(f"{rel}:{text.count(chr(10), 0, m.start()) + 1}: `{m.group(1)}` (state it as a hypothesis)")


@contextlib.contextmanager
def locked(f: str):
    """Hold <f>'s lock while its generated files are deleted, rewritten and read: a check of a
    caller regenerates its callees' files, and verify.sh runs checks in parallel."""
    d = HERE / "_build_check" / "locks"
    d.mkdir(parents=True, exist_ok=True)
    with open(d / f"{f}.lock", "w") as fd:
        fcntl.flock(fd, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(fd, fcntl.LOCK_UN)


def clean(f: str) -> None:
    out = HERE / "fn" / f / "proofs" / f
    if out.exists():
        for p in out.iterdir():
            if p.name.startswith("generated_") or p.name in ("dune", "proof_files"):
                p.unlink()


def run_refinedc(f: str, build: Path, log_name: str) -> tuple[int, str]:
    """refinedc check fn/<f>/<f>.c, building in `build`; its output, also in _build_check/<log_name>."""
    env = dict(os.environ, DUNE_BUILD_DIR=str(build))
    p = subprocess.run(["refinedc", "check", f"fn/{f}/{f}.c"], cwd=HERE, env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log = HERE / "_build_check" / log_name
    log.parent.mkdir(exist_ok=True)
    log.write_text(p.stdout)
    return p.returncode, p.stdout


REQUIRE = re.compile(rf"^//@rc::require\s+{COQ_ROOT}\.fn\.(\w+)\.\1\s*$", re.M)


def generate_required(f: str, seen: set[str]) -> None:
    """Write the generated files of every function whose theory fn/<f>/<f>.c requires
    (`//@rc::require bzip2rc.fn.<g>.<g>`), transitively: dune builds those theories from them, and
    they are not committed."""
    text = fnskel.fn_file(f).read_text(encoding="latin-1")
    for g in REQUIRE.findall(text):
        if g in seen or g not in fnskel.targets():
            continue
        seen.add(g)
        with locked(g):
            p = subprocess.run(["refinedc", "check", "--no-build", f"fn/{g}/{g}.c"], cwd=HERE,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if p.returncode != 0:
            fail(f"fn/{f}/{f}.c requires {g}'s theory, but refinedc cannot generate it: {refinedc_error(p.stdout)}")
        generate_required(g, seen)


ANSI = re.compile(r"\x1b\[[0-9;]*m")


def refinedc_error(out: str) -> str:
    """The frontend's error message: the last `[file:l:c] message` line (earlier ones are
    warnings), with the next line for a "Frontend error."; else the first `Error:` line."""
    lines = [ln.strip() for ln in ANSI.sub("", out).splitlines() if ln.strip()]
    located = [i for i, ln in enumerate(lines) if re.match(r"^\[[^\]]*\] ", ln)]
    if located:
        i = located[-1]
        msg = re.sub(r"^\[[^\]]*\] ", "", lines[i])
        if msg.startswith("Frontend error") and i + 1 < len(lines):
            msg += " " + lines[i + 1]
        return msg
    err = [ln for ln in lines if ln.startswith("Error")]
    return err[0] if err else (lines[-1] if lines else "")


def rocq_query(f: str, build: Path, lines: list[str]) -> str:
    """Run Rocq commands with the function's theory on the load path; their output."""
    loadpath: list[str] = []
    # <f>'s theory, and those of callees it requires (//@rc::require), as built in its build dir
    for d in sorted((build / "default" / "fn").glob("*/proofs/*")):
        loadpath += ["-Q", str(d), theory(d.name)]
    # the shared Rocq copies of Oracle functions (rocqspec/theories, through the Bzip2Spec symlink)
    spec = build / "default" / "Bzip2Spec"
    if spec.is_dir():
        loadpath += ["-Q", str(spec), "Bzip2Spec"]
    with tempfile.TemporaryDirectory() as td:
        v = Path(td) / "check_task_query.v"
        v.write_text("\n".join(lines) + "\n")
        p = subprocess.run(["rocq", "c", "-w", "-all", *loadpath, str(v)],
                           cwd=td, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        return "ROCQ-ERROR\n" + p.stdout
    return p.stdout


def check_theorems(f: str, rec: dict, build: Path) -> None:
    thms = rec["theorems"]
    if type_lemma(f) not in thms:
        fail(f"theorems must include {type_lemma(f)}, the lemma RefinedC generates for {f}'s spec")
    for thm in thms:
        mod, _, _ = thm.rpartition(".")
        out = rocq_query(f, build, [f"Require {mod}.", f"Print Assumptions {thm}."])
        if out.startswith("ROCQ-ERROR"):
            fail(f"theorem {thm} not found:\n{out}")
            continue
        if "Closed under the global context" in out:
            info(f"{thm}: closed under the global context")
            continue
        axioms = re.findall(r"^(\S+) :", out, re.M)
        bad = [a for a in axioms if a.rsplit(".", 1)[-1] not in ALLOWED_AXIOMS]
        if bad or not axioms:
            fail(f"{thm} rests on axioms outside the allow-list: {', '.join(bad) or out.strip()}")
        else:
            info(f"{thm}: axioms {', '.join(axioms)} (allowed)")


def check_oracle(f: str, rec: dict, build: Path) -> None:
    oracle = rec["oracle"]
    if not oracle:
        fail("from L2, `oracle` must name the Rocq copy of the Oracle function")
        return
    mod, _, short = oracle.rpartition(".")
    out = rocq_query(f, build, [f"Require {mod}.", f"Check @{oracle}."])
    if out.startswith("ROCQ-ERROR"):
        fail(f"oracle {oracle} not found:\n{out}")
    block = fnskel.spec_blocks(f).get(f, [])
    if not any(re.search(rf"\b{re.escape(short)}\b", ln) for ln in block
               if re.search(r"rc::(ensures|returns|exists)", ln)):
        fail(f"{f}'s spec (its rc::returns/rc::ensures lines) does not mention the oracle {short}")


def check_uses(f: str, rec: dict, build: Path) -> None:
    calls = fnskel.targets()[f].calls
    if sorted(rec["uses"]) != sorted(calls):
        fail(f"from L3, uses must be {f}'s callees {sorted(calls)}, not {sorted(rec['uses'])}")
    for g in rec["uses"]:
        if g not in fnskel.targets():
            continue
        p = HERE / "results" / f"{g}.toml"
        try:
            lvl = tomllib.loads(p.read_text())["level"]
        except (OSError, tomllib.TOMLDecodeError, KeyError):
            lvl = "none"
        # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
        need = "L1" if oracleless(g) else "L2"
        if lvl not in LEVELS or LEVELS.index(lvl) < LEVELS.index(need):
            fail(f"callee {g} is at {lvl}, below {need}")
        if fnskel.spec(f, g) != 0:
            fail(f"the spec of {g} in fn/{f}/{f}.c is not the one fn/{g}/{g}.c proves")
            continue
        # The same text could still mean something else (a Rocq name defined differently in
        # the caller): build <g> here and check that the two specs are the same Rocq term.
        generate_required(g, {f, g})
        with locked(g):
            code, out = run_refinedc(g, build, f"{f}.uses.{g}.log")
            if code != 0:
                fail(f"callee {g} does not check (log: _build_check/{f}.uses.{g}.log)")
                continue
            mine, theirs = f"{theory(f)}.generated_spec", f"{theory(g)}.generated_spec"
            q = rocq_query(f, build, [f"Require {mine} {theirs}.",
                                      f"Goal @{mine}.type_of_{g} = @{theirs}.type_of_{g}.",
                                      "Proof. reflexivity. Qed."])
        if q.startswith("ROCQ-ERROR"):
            fail(f"the spec of {g} assumed in fn/{f}/{f}.c is not the Rocq term {g} is proved with:\n{q}")
        else:
            info(f"the spec of {g} in fn/{f}/{f}.c is the one fn/{g}/{g}.c proves (same Rocq term)")


def main(f: str) -> int:
    if f not in fnskel.targets():
        fail(f"{f} is not a function of trial/targets.tsv")
        return 1
    rec = read_record(f)
    if fnskel.check(f) != 0:
        fail(f"fn/{f}/{f}.c is not upstream's text plus annotations")
    if fnskel.headers() != 0:
        fail("include/*.h are not upstream's headers plus annotations")
    scan_files(f)
    if rec is None:
        return 1
    level = rec["level"]
    build = HERE / "_build_check" / f
    shutil.rmtree(build, ignore_errors=True)
    generate_required(f, {f})
    with locked(f):
        clean(f)
        code, out = run_refinedc(f, build, f"{f}.log")
    if level == "none":
        err = refinedc_error(out)
        if code == 0:
            fail(f"{f} is recorded as not ingested, but refinedc check succeeds now: record L0")
        elif not err or err not in rec["blocked"]:
            fail(f"{f}: refinedc check fails with {err!r}, which `blocked` does not quote")
        else:
            info(f"{f} is not ingested, as recorded: {err}")
    else:
        if code != 0 or "successfully checked" not in out:
            fail(f"refinedc check fn/{f}/{f}.c failed ({refinedc_error(out)}); "
                 f"log: _build_check/{f}.log")
        else:
            info(f"refinedc check fn/{f}/{f}.c: ingested and built (log: _build_check/{f}.log)")
            n = LEVELS.index(level)
            if n >= LEVELS.index("L1"):
                check_theorems(f, rec, build)
            if n >= LEVELS.index("L2"):
                check_oracle(f, rec, build)
            if n >= LEVELS.index("L3"):
                check_uses(f, rec, build)
            if n >= LEVELS.index("L4"):
                fail("L4 is not defined for the RefinedC track yet (AGENTS.md)")
    if failures:
        print(f"check-task: {f}: {failures} failure(s)")
        return 1
    print(f"check-task: {f}: ok at {level}")
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__)
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
