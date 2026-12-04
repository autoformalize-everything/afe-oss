#!/usr/bin/env python3
"""Checks that the fuzzing setup says what it does: fuzz/build.sh, the harnesses, fuzz/README.md
and (with --fuzz-toml) the standing campaigns in afe-tasks' tasks/bzip2/fuzz.toml.

Without options (cheap, part of tools/verify.sh's `sources` stage):

  * every harness `fuzz/*.c` is compiled and linked by build.sh, and every harness build.sh
    names has its source; build.sh builds every unit harness `fuzz/unit/NAME_diff.c` by glob,
    each has its Lean module `fuzz/ffi/Bzip2/Ffi/Unit/NAME.lean` (capitalised), whose
    initializer it calls, and no other C file in fuzz/unit/ looks like a harness;
  * every program fuzz/README.md runs (`build/<name>`, `run.sh <target>`) is one build.sh
    links, and every file it names under fuzz/ exists.

  --fuzz-toml PATH   also check a fuzz.toml: each campaign's build script exists, its target is
                     a program build.sh links, its seed directories exist, and each of its
                     `paths` globs matches a file in the repository (a stale glob makes every
                     filed task fail its scope check)
  --build            also run build.sh and each linked harness on the committed seeds
                     (`-runs=0`): the targets compile, link and start

Prints every problem as `check_fuzz: <what>`; exit status 1 if any. Run from projects/bzip2.
"""

from __future__ import annotations

import fnmatch
import re
import subprocess
import sys
import tomllib
from pathlib import Path

PROJECT = Path(__file__).resolve().parent.parent
FUZZ = PROJECT / "fuzz"
REPO = PROJECT.parent.parent
PREFIX = PROJECT.relative_to(REPO).as_posix()  # projects/bzip2


UNIT_GLOB = "fuzz/unit/*_diff.c"


def unit_harnesses() -> set[str]:
    """The unit harnesses' names, `huffman_diff` for fuzz/unit/huffman_diff.c."""
    return {p.stem for p in (FUZZ / "unit").glob("*_diff.c")}


def build_script() -> tuple[set[str], set[str]]:
    """(harnesses build.sh compiles from fuzz/<name>.c, programs it links into build/)."""
    text = (FUZZ / "build.sh").read_text()
    compiled = set(re.findall(r"\bfuzz/([A-Za-z0-9_]+)\.c\b", text))
    for m in re.finditer(r"for\s+harness\s+in\s+([^;\n]+?)\s*;\s*do", text):
        compiled |= set(m.group(1).split())
    linked = set(re.findall(r'^\s*link\s+"\$build/([A-Za-z0-9_]+)"', text, flags=re.M))
    linked |= set(re.findall(r'-o\s+"\$build/([A-Za-z0-9_]+)"(?=\s|$)', text))  # compiled and linked at once
    if re.search(rf"for\s+source\s+in\s+{re.escape(UNIT_GLOB)}\s*;\s*do", text):
        linked |= unit_harnesses()
    return compiled, linked


def check_units(problems: list[str], linked: set[str]) -> None:
    units = unit_harnesses()
    if units and not units <= linked:
        problems.append(f"build.sh does not build the unit harnesses ({UNIT_GLOB})")
    for c in sorted((FUZZ / "unit").glob("*.c")):
        if not c.stem.endswith("_diff"):
            problems.append(f"fuzz/unit/{c.name}: build.sh builds only fuzz/unit/NAME_diff.c")
    for name in sorted(units):
        if name in {p.stem for p in FUZZ.glob("*.c")}:
            problems.append(f"fuzz/unit/{name}.c and fuzz/{name}.c would both build build/{name}")
        module = name.removesuffix("_diff").title().replace("_", "")
        lean = FUZZ / "ffi" / "Bzip2" / "Ffi" / "Unit" / f"{module}.lean"
        if not lean.is_file():
            problems.append(f"fuzz/unit/{name}.c: no Lean module {lean.relative_to(PROJECT)}")
        init = f"initialize_bzip2_Bzip2_Ffi_Unit_{module}"
        if init not in (FUZZ / "unit" / f"{name}.c").read_text():
            problems.append(f"fuzz/unit/{name}.c never calls unit_init({init})")


def check_sources(problems: list[str]) -> set[str]:
    compiled, linked = build_script()
    harnesses = {p.stem for p in FUZZ.glob("*.c")}
    for h in sorted(harnesses - compiled):
        problems.append(f"fuzz/{h}.c: build.sh never compiles it")
    for h in sorted(compiled - harnesses):
        problems.append(f"build.sh compiles fuzz/{h}.c, which does not exist")
    for h in sorted(compiled - linked):
        problems.append(f"build.sh compiles fuzz/{h}.c but links no program from it")
    return linked


def check_readme(problems: list[str], linked: set[str]) -> None:
    text = (FUZZ / "README.md").read_text()
    for name in sorted(set(re.findall(r"\bfuzz/build/([A-Za-z0-9_]+)\b", text))
                       | set(re.findall(r"(?<![\w/])build/([A-Za-z0-9_]+)\b", text))):
        if name not in linked and name not in ("artifacts", "upstream") and "NAME" not in name:
            problems.append(f"fuzz/README.md runs build/{name}, which build.sh does not link")
    for target in sorted(set(re.findall(r"run\.sh\s+([a-z0-9_]+)\s+\d", text))):
        if f"{target}_diff" not in linked and target not in linked:
            problems.append(f"fuzz/README.md runs `run.sh {target}`, but build.sh links no {target}_diff or {target}")
    # files named in the layout block and in prose: `ffi/bzip2_oracle.h`, `decompress_diff.c`
    # (`NAME` is a placeholder, and `*` makes a glob)
    for name in sorted(set(re.findall(r"(?<![\w/.*-])((?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.(?:c|h|py|sh))\b", text))):
        if "NAME" in name:
            continue
        if not (FUZZ / name).exists() and not (PROJECT / name).exists() and not (REPO / name).exists() \
                and not name.startswith("bzip2_oracle_"):
            if (FUZZ / "ffi" / name).exists() or (PROJECT / "upstream" / name).exists():
                continue
            problems.append(f"fuzz/README.md names {name}, which is not in fuzz/")


def check_fuzz_toml(problems: list[str], path: Path, linked: set[str]) -> None:
    try:
        campaigns = tomllib.loads(path.read_text()).get("campaign", [])
    except (OSError, tomllib.TOMLDecodeError) as e:
        problems.append(f"{path}: {e}")
        return
    tracked = subprocess.run(["git", "-C", str(REPO), "ls-files"], capture_output=True, text=True,
                             check=True).stdout.splitlines()
    for c in campaigns:
        name = c.get("name", "?")
        build = c.get("build", [])
        script = next((a for a in build if a.endswith(".sh")), None)
        if script and not (REPO / script).is_file():
            problems.append(f"{path.name}: campaign {name}: build script {script} does not exist")
        target = c.get("target", "")
        prog = target.rsplit("/", 1)[-1]
        if not target.startswith(f"{PREFIX}/fuzz/build/") or prog not in linked:
            problems.append(f"{path.name}: campaign {name}: target {target} is not a program build.sh links "
                            f"({', '.join(sorted(linked))})")
        for s in c.get("seeds", []):
            if not (REPO / s).is_dir():
                problems.append(f"{path.name}: campaign {name}: seed directory {s} does not exist")
        for glob in c.get("paths", []):
            if not any(fnmatch.fnmatchcase(f, glob) for f in tracked):
                problems.append(f"{path.name}: campaign {name}: paths glob {glob} matches no file")
        ub = c.get("upstream_bugs")
        if ub and not (REPO / ub).parent.is_dir():
            problems.append(f"{path.name}: campaign {name}: upstream_bugs {ub}: its parent directory does not exist")


def check_build(problems: list[str], linked: set[str]) -> None:
    p = subprocess.run(["sh", str(FUZZ / "build.sh")], capture_output=True, text=True)
    if p.returncode != 0:
        problems.append(f"build.sh failed ({p.returncode}):\n{(p.stdout + p.stderr)[-3000:]}")
        return
    for prog in sorted(linked):
        exe = FUZZ / "build" / prog
        if not exe.is_file():
            problems.append(f"build.sh did not produce build/{prog}")
            continue
        if not prog.endswith("_diff") and not (FUZZ / "corpus" / f"{prog}-seed").is_dir():
            continue
        seeds = FUZZ / "corpus" / (f"{prog}-seed" if (FUZZ / "corpus" / f"{prog}-seed").is_dir() else "seed")
        r = subprocess.run([str(exe), "-runs=0", str(seeds)], capture_output=True, text=True, timeout=1800)
        if r.returncode != 0:
            problems.append(f"build/{prog} fails on the committed seeds:\n{(r.stdout + r.stderr)[-2000:]}")


def main() -> int:
    args = sys.argv[1:]
    setup = [p for p in ("build.sh", "README.md", "unit") if (FUZZ / p).exists()] + [p.name for p in FUZZ.glob("*.c")]
    if not setup:  # a new project, before its fuzz/ task: nothing to check, unless asked to build or run it
        if "--build" in args or "--fuzz-toml" in args:
            print("check_fuzz: no fuzz/build.sh, harnesses or README.md: nothing to build or run")
            return 1
        print("check_fuzz: ok (no fuzz setup yet)")
        return 0
    if not (FUZZ / "build.sh").exists():
        print(f"check_fuzz: fuzz/ has {', '.join(sorted(setup))} but no build.sh")
        return 1
    problems: list[str] = []
    linked = check_sources(problems)
    check_units(problems, linked)
    check_readme(problems, linked)
    if "--fuzz-toml" in args:
        i = args.index("--fuzz-toml") + 1
        if i >= len(args) or args[i].startswith("--"):
            print("usage: check_fuzz.py [--fuzz-toml PATH] [--build]", file=sys.stderr)
            return 2
        check_fuzz_toml(problems, Path(args[i]), linked)
    if "--build" in args and not problems:
        check_build(problems, linked)
    for p in problems:
        print(f"check_fuzz: {p}")
    print(f"check_fuzz: {'ok' if not problems else f'{len(problems)} problem(s)'} "
          f"({len(linked)} programs: {', '.join(sorted(linked))})")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
