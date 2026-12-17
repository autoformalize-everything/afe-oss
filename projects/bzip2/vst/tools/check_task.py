#!/usr/bin/env python3
"""The VST track's check for one function (trial/CONTRACT.md section 5).

    tools/check_task.py <function>          (run by check-task.sh, inside the toolchain image)

Exits 0 only if every check passes; prints each failure on a line starting with
`check-task: FAIL`. In order:
 1. results/<f>.toml parses and has every field of CONTRACT.md, with the right types;
 2. the nine upstream files clightgen reads (seven sources, two headers) have the pinned hashes
    (tools/upstream.sha256);
 3. clightgen (tools/clightgen.sh) regenerates clight/<source>.v byte for byte;
 4. fn/<f>/ has no Admitted, admit, Axiom, Parameter, Conjecture, no guard/positivity/universe
    switch and no plugin loading (comments and strings ignored);
 5. fn/<f>/'s build outputs are deleted, and every .v under fn/<f>/ builds, with what it imports
    and clight/<source>_env.v (VST's CompSpecs and Vprog of the file), rebuilt only where out of
    date;
 6. each theorem exists, lives under Bzip2VST.Fn.<f>, and Print Assumptions lists only the
    allowed axioms (ALLOWED below; AGENTS.md lists them);
 7. by level:
    L0  a theorem is about the function's Clight: its statement contains a term convertible with
        Bzip2VST.Clight.<source>.f_<f> (L0.v's `ingested` does this);
    L1  a theorem has the form  semax_body Vprog Gprog f_<f> spec  with f_<f>, Vprog and the
        compspecs those of clight/<source>.v and clight/<source>_env.v;
    L2  and `oracle` names a Rocq constant that occurs in that spec's definition;
    L3  and each entry of `uses` has a results record at L2 or higher (L1 if oracle-map.tsv
        gives it no Oracle function), whose semax_body spec
        occurs in this theorem's Gprog (the callee's proved spec, not a restatement);
    L4  not defined for this track yet (AGENTS.md): fails.

    tools/check_task.py --build FILE.v...   build files and what they import (build.sh)
    tools/check_task.py --coqargs           the -Q/-w arguments, for coqc or coqtop by hand
"""

from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent          # projects/bzip2/vst
PROJ = HERE.parent                                     # projects/bzip2
UPSTREAM = PROJ / "upstream"
ROCQSPEC = PROJ / "rocqspec" / "theories"
TARGETS = PROJ / "trial" / "targets.tsv"
BUILD = HERE / "_build"
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
TRIAL_DIR = PROJ / "trial"


def oracleless(f: str) -> bool:
    """trial/oracle-map.tsv gives f no Oracle function. CONTRACT.md section 8: such a function can
    only reach L1, and L1 is then enough for its callers' L3. The map decides, not f's record,
    whose `oracle` is also empty while f is below L2."""
    for line in (TRIAL_DIR / "oracle-map.tsv").read_text().splitlines()[1:]:
        cols = line.split("\t")
        if cols[0] == f:
            return len(cols) < 2 or not cols[1].strip()
    return False


FIELDS = {"function": str, "level": str, "theorems": list, "oracle": str,
          "preconditions": list, "uses": list, "blocked": str, "notes": str}
# The axioms every VST 2.17 / CompCert 3.18 proof rests on (README.md, "What is trusted").
ALLOWED = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "Axioms.prop_ext",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
    "Ensembles.Extensionality_Ensembles",
}
FORBIDDEN = re.compile(
    r"\b(Admitted|admit|give_up|Axiom|Axioms|Parameter|Parameters|Conjecture|"
    r"Declare\s+ML\s+Module|Unset\s+(Guard|Positivity|Universe)\s+Checking|bypass_check)\b")
FN_LOGICAL = "Bzip2VST.Fn"
CLIGHT_LOGICAL = "Bzip2VST.Clight"

failures: list[str] = []


def fail(f: str, msg: str) -> None:
    failures.append(msg)
    print(f"check-task: FAIL {f}: {msg}", flush=True)


def load_targets() -> dict[str, dict[str, str]]:
    rows = TARGETS.read_text().splitlines()
    head = rows[0].split("\t")
    return {r.split("\t")[1]: dict(zip(head, r.split("\t"))) for r in rows[1:] if r.strip()}


def source_of(row: dict[str, str]) -> str:
    return row["source"].split(".c:")[0]


def coq_args() -> list[str]:
    args = ["-Q", "clight", CLIGHT_LOGICAL, "-Q", "fn", FN_LOGICAL]
    if ROCQSPEC.is_dir():
        args += ["-Q", str(ROCQSPEC), "Bzip2Spec"]
    return args + ["-w", "-deprecated-from-Coq,-deprecated-since-9.0,-notation-overridden"]


def strip_comments(text: str) -> str:
    """Rocq comments (nested) and strings removed."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("*)", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if text[i] == '"':
            j = i + 1
            while j < n and not (text[j] == '"' and not text.startswith('""', j)):
                j += 2 if text.startswith('""', j) else 1
            i = j + 1; out.append('""'); continue
        out.append(text[i]); i += 1
    return "".join(out)


def check_record(f: str, rec_path: Path) -> dict | None:
    if not rec_path.is_file():
        fail(f, f"no {rec_path.relative_to(HERE)}")
        return None
    try:
        rec = tomllib.loads(rec_path.read_text())
    except tomllib.TOMLDecodeError as e:
        fail(f, f"{rec_path.name} does not parse: {e}")
        return None
    for k, ty in FIELDS.items():
        if k not in rec:
            fail(f, f"{rec_path.name}: missing field {k}")
        elif not isinstance(rec[k], ty):
            fail(f, f"{rec_path.name}: {k} is not a {ty.__name__}")
        elif ty is list and not all(isinstance(x, str) for x in rec[k]):
            fail(f, f"{rec_path.name}: {k} must be a list of strings")
    if "terminates" in rec and not isinstance(rec["terminates"], bool):
        fail(f, f"{rec_path.name}: terminates is not a bool")  # optional, trial/CONTRACT.md section 8
    if rec.get("function") != f:
        fail(f, f"{rec_path.name}: function = {rec.get('function')!r}, expected {f!r}")
    if rec.get("level") not in LEVELS:
        fail(f, f"{rec_path.name}: level must be one of {LEVELS}")
    return rec


def check_upstream(f: str) -> None:
    for line in (HERE / "tools" / "upstream.sha256").read_text().splitlines():
        digest, name = line.split()
        got = hashlib.sha256((UPSTREAM / name).read_bytes()).hexdigest()
        if got != digest:
            fail(f, f"upstream/{name} is not upstream's: sha256 {got}, pinned {digest}")


def check_clight(f: str, src: str) -> None:
    regen = BUILD / "regen"
    regen.mkdir(parents=True, exist_ok=True)
    r = subprocess.run(["sh", str(HERE / "tools" / "clightgen.sh"), "-o", str(regen), src],
                       capture_output=True, text=True)
    if r.returncode != 0:
        fail(f, f"clightgen failed on {src}.c: {r.stderr.strip()}")
        return
    committed = HERE / "clight" / f"{src}.v"
    if not committed.is_file() or committed.read_bytes() != (regen / f"{src}.v").read_bytes():
        fail(f, f"clight/{src}.v differs from what clightgen makes of upstream/{src}.c "
                f"(tools/clightgen.sh {src})")


def check_holes(f: str, fndir: Path) -> None:
    for p in sorted(fndir.rglob("*.v")):
        text = strip_comments(p.read_text())
        for m in FORBIDDEN.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            fail(f, f"{p.relative_to(HERE)}:{line}: forbidden `{m.group(0)}`")


def clean(fndir: Path) -> None:
    for p in fndir.rglob("*"):
        if p.suffix in {".vo", ".vos", ".vok", ".glob"} or p.name.endswith(".aux"):
            p.unlink()


def logical_name(p: Path) -> str:
    rel = p.relative_to(HERE)
    if rel.parts[0] == "clight":
        return CLIGHT_LOGICAL + "." + ".".join(rel.with_suffix("").parts[1:])
    if rel.parts[0] == "fn":
        return FN_LOGICAL + "." + ".".join(rel.with_suffix("").parts[1:])
    raise ValueError(p)


def build(f: str, targets: list[Path]) -> bool:
    """coqdep over everything a target can import, then coqc in dependency order, skipping
    files whose .vo is newer than the .v and the .vo of everything it imports."""
    files = sorted((HERE / "clight").glob("*.v")) + sorted((HERE / "fn").rglob("*.v"))
    if ROCQSPEC.is_dir():
        files += sorted(ROCQSPEC.rglob("*.v"))
    rel = [os.path.relpath(p, HERE) for p in files]
    r = subprocess.run(["coqdep", *coq_args(), *rel], cwd=HERE, capture_output=True, text=True)
    if r.returncode != 0:
        fail(f, f"coqdep failed: {r.stderr.strip()[:2000]}")
        return False
    deps: dict[str, list[str]] = {}
    for line in r.stdout.splitlines():
        if ":" not in line:
            continue
        lhs, rhs = line.split(":", 1)
        outs = lhs.split()
        vo = next((o for o in outs if o.endswith(".vo")), None)
        if not vo:
            continue
        deps[vo[:-1]] = [d[:-1] for d in rhs.split() if d.endswith(".vo")]
    known = set(rel)   # only our files: VST, CompCert, std++ come compiled with the image
    deps = {v: [d for d in ds if d in known] for v, ds in deps.items()}
    order: list[str] = []
    seen: set[str] = set()

    def visit(v: str) -> None:
        if v in seen:
            return
        seen.add(v)
        for d in deps.get(v, []):
            visit(d)
        order.append(v)

    for t in targets:
        visit(os.path.relpath(t, HERE))
    for v in order:
        src, vo = HERE / v, HERE / (v + "o")
        dep_vos = [HERE / (d + "o") for d in deps.get(v, [])]
        if vo.exists() and all(vo.stat().st_mtime >= x.stat().st_mtime
                               for x in [src, *[d for d in dep_vos if d.exists()]]):
            continue
        print(f"check-task: coqc {v}", flush=True)
        r = subprocess.run(["coqc", *coq_args(), v], cwd=HERE, capture_output=True, text=True)
        if r.returncode != 0:
            fail(f, f"{v} does not build:\n{(r.stdout + r.stderr).strip()[-4000:]}")
            return False
    return True


def ltac_header(src: str) -> str:
    return f"""Require Import VST.floyd.proofauto.
Require {CLIGHT_LOGICAL}.{src} {CLIGHT_LOGICAL}.{src}_env.
Ltac about_fn T F :=
  lazymatch T with
  | context [ Gfun (Ctypes.Internal ?g) ] => unify g F
  | @semax_body _ _ _ ?g _ => unify g F
  | _ => fail "the statement names no Clight function"
  end.
Ltac semax_of T F CS V :=
  lazymatch T with
  | @semax_body ?V' _ ?CS' ?g _ =>
      first [ unify g F | fail 100 "the semax_body is not about" F ];
      first [ unify CS' CS | fail 100 "the compspecs are not those of the source file's _env" ];
      first [ unify V' V | fail 100 "the varspecs are not those of the source file's _env" ]
  | _ => fail 100 "not of the form semax_body Vprog Gprog f spec"
  end.
"""


def run_check_file(f: str, name: str, body: str) -> tuple[bool, str]:
    d = BUILD / "check"
    d.mkdir(parents=True, exist_ok=True)
    p = d / f"{name}.v"
    p.write_text(body)
    r = subprocess.run(["coqc", *coq_args(), os.path.relpath(p, HERE)], cwd=HERE,
                       capture_output=True, text=True)
    return r.returncode == 0, (r.stdout + r.stderr)


def module_of(thm: str) -> str:
    return thm.rsplit(".", 1)[0]


def check_theorems(f: str, src: str, rec: dict, records: dict[str, dict]) -> None:
    level = LEVELS.index(rec["level"])
    thms = rec["theorems"]
    if not thms:
        fail(f, "theorems is empty")
        return
    F = f"{CLIGHT_LOGICAL}.{src}.f_{f}"
    CS = f"{CLIGHT_LOGICAL}.{src}_env.CompSpecs"
    V = f"{CLIGHT_LOGICAL}.{src}_env.Vprog"
    # Only Require here (no Import), so that Print Assumptions names each axiom the same way
    # whatever the proof imports.
    body = ""
    for i, t in enumerate(thms):
        if not t.startswith(f"{FN_LOGICAL}.{f}."):
            fail(f, f"theorem {t} is not under {FN_LOGICAL}.{f}")
            return
        body += f"Require {module_of(t)}.\n"
        body += f'Redirect "_build/check/{f}.axioms.{i}" Print Assumptions {t}.\n'
    ok, out = run_check_file(f, f"{f}_exists", body)
    if not ok:
        fail(f, f"a theorem is missing or does not check:\n{out.strip()[-3000:]}")
        return
    for i, t in enumerate(thms):
        text = (BUILD / "check" / f"{f}.axioms.{i}.out").read_text()
        if "Closed under the global context" in text:
            continue
        # "Axioms:" then one "name : type" per axiom (types continue on indented lines). Any other
        # heading (definitions assumed guarded or positive, type-in-type) fails the check.
        headings = re.findall(r"^\S[^\n]*\S:$", text, re.M)
        found = re.findall(r"^([A-Za-z_][\w.']*) :", text, re.M)
        extra = [a for a in found if a not in ALLOWED]
        if headings != ["Axioms:"] or not found or extra:
            fail(f, f"{t} rests on {', '.join(extra) or 'something unexpected'}: {text[:800]}")
    # L0: some theorem is about f_<f>
    tries = " | ".join(f"(let T := type of @{t} in about_fn T @{F})" for t in thms)
    ok, out = run_check_file(f, f"{f}_l0", ltac_header(src) + "\n".join(
        f"Require {module_of(t)}." for t in thms) +
        f"\nGoal True. first [ {tries} | fail 100 \"no theorem is about {F}\" ]. exact I. Qed.\n")
    if not ok:
        fail(f, f"no theorem is about {F}:\n{out.strip()[-2000:]}")
        return
    if level < 1:
        return
    if level >= 4:
        fail(f, "L4 is not defined for the VST track (AGENTS.md, Levels); record L3 and say so in notes")
    # L1: the first semax_body theorem about f_<f>
    reqs = ltac_header(src) + "\n".join(f"Require {module_of(t)}." for t in thms) + "\n"
    main = None
    for t in thms:
        ok, _ = run_check_file(f, f"{f}_l1", reqs +
                               f"Goal True. let T := type of @{t} in semax_of T @{F} @{CS} @{V}. exact I. Qed.\n")
        if ok:
            main = t
            break
    if main is None:
        ok, out = run_check_file(f, f"{f}_l1", reqs + f"Goal True. let T := type of @{thms[0]} in "
                                 f"semax_of T @{F} @{CS} @{V}. exact I. Qed.\n")
        fail(f, f"L1 needs a theorem `semax_body Vprog Gprog f_{f} spec` with {src}_env's Vprog and "
                f"CompSpecs:\n{out.strip()[-2000:]}")
        return
    if level < 2:
        return
    oracle = rec["oracle"].strip()
    if not oracle:
        fail(f, "L2 needs `oracle`: the Rocq copy of the Oracle function the spec uses")
        return
    ok, out = run_check_file(f, f"{f}_l2", reqs + f"Require {module_of(oracle)}.\n" +
        f"Goal True. let T := type of @{main} in lazymatch T with @semax_body _ _ _ _ ?s => "
        f"let s' := eval red in s in lazymatch s' with context [@{oracle}] => idtac "
        f"| _ => fail 100 \"the spec does not mention {oracle}\" end end. exact I. Qed.\n")
    if not ok:
        fail(f, f"L2: the funspec of {main} does not mention the oracle {oracle}:\n{out.strip()[-2000:]}")
    if level < 3:
        return
    checks = ""
    for u in rec["uses"]:
        ur = records.get(u)
        # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
        need = 1 if oracleless(u) else 2
        if ur is None or ur.get("level") not in LEVELS or LEVELS.index(ur["level"]) < need:
            fail(f, f"L3: callee {u} has no results record at L{need} or above")
            continue
        uthms = ur.get("theorems", [])
        if not uthms:
            fail(f, f"L3: callee {u}'s record lists no theorem")
            continue
        reqs += "".join(f"Require {module_of(t)}.\n" for t in uthms)
        alts = " | ".join(
            f"(let U := type of @{ut} in lazymatch U with @semax_body _ _ _ _ ?su => "
            f"lazymatch G with context [su] => idtac end end)" for ut in uthms)
        checks += (f"Goal True. let T := type of @{main} in lazymatch T with "
                   f"@semax_body _ ?G0 _ _ _ => let G := eval red in G0 in "
                   f"first [ {alts} | fail 100 \"Gprog does not contain the proved spec of {u}\" ] end. "
                   f"exact I. Qed.\n")
    if checks:
        ok, out = run_check_file(f, f"{f}_l3", reqs + checks)
        if not ok:
            fail(f, f"L3: {out.strip()[-2000:]}")


def all_records() -> dict[str, dict]:
    out = {}
    for p in (HERE / "results").glob("*.toml"):
        try:
            out[p.stem] = tomllib.loads(p.read_text())
        except tomllib.TOMLDecodeError:
            pass
    return out


def main() -> int:
    if len(sys.argv) >= 2 and sys.argv[1] == "--coqargs":
        print(" ".join(coq_args()))
        return 0
    if len(sys.argv) >= 3 and sys.argv[1] == "--build":
        ok = build("build", [Path(a).resolve() for a in sys.argv[2:]])
        return 0 if ok else 1
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    f = sys.argv[1]
    targets = load_targets()
    if f not in targets:
        fail(f, "not a function of trial/targets.tsv")
        return 1
    src = source_of(targets[f])
    rec = check_record(f, HERE / "results" / f"{f}.toml")
    check_upstream(f)
    check_clight(f, src)
    fndir = HERE / "fn" / f
    if not fndir.is_dir() or not list(fndir.rglob("*.v")):
        fail(f, f"no .v files under fn/{f}/")
        return 1
    check_holes(f, fndir)
    clean(fndir)
    shutil.rmtree(BUILD / "check", ignore_errors=True)
    # The source's _env too: VST's CompSpecs and Vprog for the file, which every proof needs
    # and the checks below use. Building it is part of L0 (VST can take the file).
    if build(f, [HERE / "clight" / f"{src}_env.v", *sorted(fndir.rglob("*.v"))]) \
            and rec is not None and not failures:
        check_theorems(f, src, rec, all_records())
    if failures:
        print(f"check-task: {f}: {len(failures)} failure(s)")
        return 1
    print(f"check-task: {f}: ok ({rec['level']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
