#!/usr/bin/env python3
"""Check the libpng task plan (projects/libpng/plan/) before a person reviews it.

The `libpng/plan` task proposes the task tree the fleet will run: plan/tasks/<id>/TASK.md and
task.toml for each task (ids relative to `libpng/`, e.g. `spec/filter`), plan/fuzz.toml for the
standing fuzz campaigns, docs/PLAN.md for the reasons, and checks/<id>.lean for what each Lean
task must provide. Once merged, a person copies plan/tasks/ to afe-tasks tasks/libpng/ (beside
the surface-area tasks that already exist) and plan/fuzz.toml to tasks/libpng/fuzz.toml.

Checks:
  * each task: TASK.md (with `## Done when` and `## Files`) and a task.toml that parses, with a
    non-empty `paths` and a `verify` command;
  * deps name plan tasks or `libpng/surface-area/*`, and have no cycle;
  * paths lie under projects/libpng/, outside upstream/, standard/, tools/, checks/ and the root
    modules, and no two tasks' paths can match the same file (`*` crosses directories);
  * every task with paths in spec/, decoder/, oracle/ or proofs/ has checks/<id>.lean;
  * the plan has all three layers (spec/, decoder/, oracle/ tasks), proofs/, fuzz/ and tests/
    tasks, the quirks task (paths with spec/Png/Spec/Quirks.lean, docs/DEVIATIONS.md and
    checks/spec/quirks.lean's witnesses), a decoder-vs-oracle comparison (a fuzz/ task whose
    TASK.md names both Png.Decoder and Png.Oracle) and a decoder-meets-spec proof (a proofs/
    task naming Png.Decoder and Png.Spec);
  * plan/fuzz.toml parses, and each campaign has name, build, target and paths.

    python3 tools/check_plan.py [--only-plan [BASE]]

With --only-plan, also fail on a change outside plan/, checks/ and docs/PLAN.md (against BASE,
default origin/master). Exit status 1 on any problem.
"""

from __future__ import annotations

import fnmatch
import re
import subprocess
import sys
import tomllib
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
PLAN = PROJECT / "plan"
TASKS = PLAN / "tasks"
PREFIX = "projects/libpng/"
FORBIDDEN = ("upstream/", "standard/", "tools/", "checks/")
ROOTS = ("spec/Png/Spec.lean", "decoder/Png/Decoder.lean", "oracle/Png/Oracle.lean",
         "proofs/Png/Proofs.lean")
LEAN_DIRS = ("spec/", "decoder/", "oracle/", "proofs/")
EXISTING = re.compile(r"^libpng/surface-area/(read|write|core|types|format)$")


def load_tasks(problems: list[str]) -> dict[str, dict]:
    tasks: dict[str, dict] = {}
    if not TASKS.is_dir():
        problems.append("no plan/tasks/")
        return tasks
    for md in sorted(TASKS.rglob("TASK.md")):
        tid = md.parent.relative_to(TASKS).as_posix()
        if any(p.name == "TASK.md" and p.parent != md.parent for p in md.parent.rglob("TASK.md")):
            problems.append(f"{tid}: has a task below it (a task is a leaf directory)")
        text = md.read_text(encoding="utf-8")
        for head in ("## Done when", "## Files"):
            if head not in text:
                problems.append(f"{tid}: TASK.md has no `{head}` section")
        toml = md.parent / "task.toml"
        meta: dict = {}
        if not toml.exists():
            problems.append(f"{tid}: no task.toml")
        else:
            try:
                meta = tomllib.loads(toml.read_text(encoding="utf-8"))
            except tomllib.TOMLDecodeError as e:
                problems.append(f"{tid}: task.toml: {e}")
        if not meta.get("paths"):
            problems.append(f"{tid}: task.toml has no paths")
        if not meta.get("verify"):
            problems.append(f"{tid}: task.toml has no verify")
        tasks[tid] = {"text": text, "meta": meta}
    if not tasks:
        problems.append("plan/tasks/ has no TASK.md")
    return tasks


def check_deps(tasks: dict[str, dict], problems: list[str]) -> None:
    graph: dict[str, list[str]] = {}
    for tid, t in tasks.items():
        graph[tid] = []
        for d in t["meta"].get("deps", []):
            if EXISTING.match(d):
                continue
            local = d.removeprefix("libpng/")
            if not d.startswith("libpng/") or local not in tasks:
                problems.append(f"{tid}: dep {d!r} is neither a plan task (libpng/<id>) nor libpng/surface-area/*")
            else:
                graph[tid].append(local)
    state: dict[str, int] = {}

    def visit(n: str) -> None:
        state[n] = 1
        for m in graph[n]:
            if state.get(m) == 1:
                problems.append(f"dependency cycle through {n} -> {m}")
            elif m not in state:
                visit(m)
        state[n] = 2

    for n in graph:
        if n not in state:
            visit(n)


def literal_prefix(pattern: str) -> str:
    return re.split(r"[*?\[]", pattern, maxsplit=1)[0]


def overlap(p: str, q: str) -> bool:
    gp, gq = p != literal_prefix(p), q != literal_prefix(q)
    if not gp and not gq:
        return p == q
    if not gp:
        return fnmatch.fnmatchcase(p, q)
    if not gq:
        return fnmatch.fnmatchcase(q, p)
    a, b = literal_prefix(p), literal_prefix(q)
    return a.startswith(b) or b.startswith(a)


def check_paths(tasks: dict[str, dict], problems: list[str]) -> None:
    owned: list[tuple[str, str]] = []
    for tid, t in tasks.items():
        for p in t["meta"].get("paths", []):
            if not p.startswith(PREFIX):
                problems.append(f"{tid}: path {p} is not under {PREFIX}")
                continue
            rel = p.removeprefix(PREFIX)
            if rel.startswith(FORBIDDEN) or rel in ROOTS or any(fnmatch.fnmatchcase(r, rel) for r in ROOTS):
                problems.append(f"{tid}: path {p} is in upstream/, standard/, tools/, checks/ or a root module")
            owned.append((tid, p))
        if any(p.removeprefix(PREFIX).startswith(LEAN_DIRS) for p in t["meta"].get("paths", [])):
            if not (PROJECT / "checks" / f"{tid}.lean").exists():
                problems.append(f"{tid}: has Lean paths but no checks/{tid}.lean")
    for i, (t1, p1) in enumerate(owned):
        for t2, p2 in owned[i + 1:]:
            if t1 != t2 and overlap(p1, p2):
                problems.append(f"paths overlap: {t1} {p1} and {t2} {p2}")


def check_shape(tasks: dict[str, dict], problems: list[str]) -> None:
    def has(dirname: str) -> bool:
        return any(p.removeprefix(PREFIX).startswith(dirname) for t in tasks.values() for p in t["meta"].get("paths", []))

    for d in ("spec/", "decoder/", "oracle/", "proofs/", "fuzz/", "tests/"):
        if not has(d):
            problems.append(f"no task writes {d} (the plan must cover the spec, the decoder, the oracle, "
                            "proofs, fuzzing and tests)")
    quirks = [tid for tid, t in tasks.items()
              if any(p.endswith(("spec/Png/Spec/Quirks.lean", "docs/DEVIATIONS.md")) for p in t["meta"].get("paths", []))]
    if not quirks:
        problems.append("no task owns spec/Png/Spec/Quirks.lean and docs/DEVIATIONS.md (the quirks task)")
    elif not (PROJECT / "checks/spec/quirks.lean").exists():
        problems.append("no checks/spec/quirks.lean (where the quirk witnesses are checked: tools/check_deviations.py)")
    if not any(tid.startswith("fuzz/") and "Png.Decoder" in t["text"] and "Png.Oracle" in t["text"]
               for tid, t in tasks.items()):
        problems.append("no fuzz/ task compares Png.Decoder with Png.Oracle (the decoder-vs-mirror comparison)")
    if not any(tid.startswith("proofs/") and "Png.Decoder" in t["text"] and "Png.Spec" in t["text"]
               for tid, t in tasks.items()):
        problems.append("no proofs/ task proves Png.Decoder meets Png.Spec")


def check_fuzz_toml(problems: list[str]) -> None:
    f = PLAN / "fuzz.toml"
    if not f.exists():
        problems.append("no plan/fuzz.toml")
        return
    try:
        camps = tomllib.loads(f.read_text(encoding="utf-8")).get("campaign", [])
    except tomllib.TOMLDecodeError as e:
        problems.append(f"plan/fuzz.toml: {e}")
        return
    if not camps:
        problems.append("plan/fuzz.toml has no [[campaign]]")
    for c in camps:
        for k in ("name", "build", "target", "paths"):
            if not c.get(k):
                problems.append(f"plan/fuzz.toml: campaign {c.get('name', '?')} has no {k}")


def changed_outside(base: str) -> list[str]:
    def git(*a: str) -> subprocess.CompletedProcess:
        return subprocess.run(["git", *a], cwd=PROJECT, capture_output=True, text=True)
    mb = git("merge-base", base, "HEAD")
    if mb.returncode != 0:
        return [f"(cannot compare with {base})"]
    files = git("diff", "--name-only", mb.stdout.strip(), "HEAD").stdout.split()
    files += [ln[3:].split(" -> ")[-1] for ln in git("status", "--porcelain", "--untracked-files=all").stdout.splitlines()]
    ok = (f"{PREFIX}plan/", f"{PREFIX}checks/", f"{PREFIX}docs/PLAN.md")
    return sorted({f for f in files if not f.startswith(ok)})


def main() -> int:
    args = sys.argv[1:]
    problems: list[str] = []
    tasks = load_tasks(problems)
    check_deps(tasks, problems)
    check_paths(tasks, problems)
    check_shape(tasks, problems)
    check_fuzz_toml(problems)
    if not (PROJECT / "docs/PLAN.md").exists():
        problems.append("no docs/PLAN.md")
    if "--only-plan" in args:
        i = args.index("--only-plan")
        base = args[i + 1] if i + 1 < len(args) and not args[i + 1].startswith("--") else "origin/master"
        problems += [f"changed outside plan/, checks/ and docs/PLAN.md: {f}" for f in changed_outside(base)]
    for p in problems:
        print(f"check_plan: {p}")
    print(f"check_plan: {'ok' if not problems else f'{len(problems)} problem(s)'} ({len(tasks)} tasks)")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
