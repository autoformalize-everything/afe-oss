#!/usr/bin/env python3
"""Onboard an OSS-Fuzz C library as projects/<name>, from its OSS-Fuzz project and a template.

    tools/ingest_oss_fuzz.py vendor NAME --ref REF [--namespace NS] [--template bzip2]
        [--oss-fuzz DIR] [--cache DIR]
    tools/ingest_oss_fuzz.py surface NAME --header H [--header H...] [--private-header H...]
        [--cmake-flag F...]

`vendor` (on the host; needs git and network) creates projects/NAME:

    upstream/        `git archive` of the project's main_repo at REF, unmodified
    README.md        the pin (repo, commit, date, release), license, OSS-Fuzz's build and its
                     dependencies, how to move the pin
    tools/, STYLE.md, AGENTS.md, lean-toolchain, lake-manifest.json
                     copied from projects/TEMPLATE with its names replaced (`Bzip2` → NS,
                     `bzip2` → NAME), except what only fits the template (TEMPLATE_ONLY)
    lakefile.toml    the four libraries (NS.Spec, NS.Oracle, NS.Proofs, NS.Test) and a `lake test`
                     driver, empty: tools/verify.sh passes before any task has run
    spec/, oracle/, proofs/, tests/, checks/, docs/
                     root modules saying what goes where; no parts yet
    fuzz/corpus/seed/  the files OSS-Fuzz's build.sh zips into the seed corpus (its `find
                     ... -name PATTERN`), named after their path in upstream/
    fuzz/oss-fuzz.md what OSS-Fuzz builds: harnesses, configuration edits, flags
and images/NAME-lean/Dockerfile (the template's, plus the packages OSS-Fuzz's Dockerfile
installs), and .gitignore lines for the project. It refuses to overwrite an existing project.

`surface` (in the project's image: needs clang, cmake, nm) configures upstream/ with CMake into
build/surface (compile_commands.json) and runs tools/extract_surface.py over it, writing
docs/surface-area.json: the mechanical half of the surface; the surface-area task writes the
prose (docs/surface-area.md) against it.

Deliberately no shared kit: the template's tools are copied, and each project owns its copy
(PLAN.md, "No premature shared abstraction").
"""

from __future__ import annotations

import argparse
import hashlib
import io
import os
import re
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent  # afe-oss
DEFAULT_OSS_FUZZ = REPO.parent / "oss-fuzz"
# Template files that encode the template library itself, not the method: not copied.
TEMPLATE_ONLY = {"tools/check_surface.py"}  # bzlib.h's BZ_API declarations; use extract_surface.py --compare
COPIED = ["tools", "STYLE.md", "AGENTS.md", "lean-toolchain", "lake-manifest.json"]
SEED_MAX = 100_000  # bytes: bigger seeds slow every fuzzing round for little coverage


def git(*args: str, cwd: Path | None = None, binary: bool = False):
    p = subprocess.run(["git", *args], cwd=cwd, capture_output=True, check=True, text=not binary)
    return p.stdout if binary else p.stdout.strip()


# -- OSS-Fuzz's project ---------------------------------------------------------------------

def yaml_scalars(text: str) -> dict[str, str]:
    """The top-level `key: value` scalars of project.yaml (all this tool reads; no YAML lib)."""
    out = {}
    for m in re.finditer(r"^([A-Za-z_]+):[ \t]*(\S[^\n]*)$", text, re.M):
        out[m.group(1)] = m.group(2).strip().strip("'\"")
    return out


def dockerfile_facts(text: str) -> tuple[list[str], list[tuple[str, str]], str | None]:
    """(apt packages, [(repo url, directory)] cloned besides main_repo, build.sh copied from
    a path inside a clone, as `<dir>/<path>`)."""
    text = re.sub(r"\\\n", " ", text)
    pkgs: list[str] = []
    for m in re.finditer(r"apt-get install\s+(?:-\S+\s+)*([^&;\n]+)", text):
        pkgs += [w for w in m.group(1).split() if not w.startswith("-")]
    clones = []
    for m in re.finditer(r"git clone([^\n&;]*)", text):
        words = m.group(1).split()
        i, rest = 0, []
        while i < len(words):  # options, with the value of those that take one
            if words[i] in ("-b", "--branch", "--depth", "-o", "--origin"):
                i += 2
            elif words[i].startswith("-"):
                i += 1
            else:
                rest.append(words[i])
                i += 1
        if rest:
            url = rest[0]
            clones.append((url, rest[1] if len(rest) > 1 else url.rstrip("/").removesuffix(".git").rsplit("/", 1)[-1]))
    build = re.search(r"cp\s+(\S+/build\.sh)\s+\$SRC", text)
    return pkgs, clones, build.group(1) if build else None


def seed_patterns(build_sh: str) -> list[str]:
    """The name patterns OSS-Fuzz's build.sh collects seeds with (`find ... -name "*.png"`)."""
    return re.findall(r"find\s[^|\n]*-name\s+[\"']?([^\"'\s]+)", build_sh)


# -- vendor -----------------------------------------------------------------------------------

def fetch(url: str, ref: str, cache: Path) -> tuple[str, str, str]:
    """(commit, date, subject) of REF in a cached bare, blobless clone of URL."""
    if not cache.exists():
        git("clone", "-q", "--bare", "--filter=blob:none", url, str(cache))
    else:
        git("fetch", "-q", "--tags", "--force", url, "+refs/heads/*:refs/heads/*", cwd=cache)
    commit = git("rev-parse", f"{ref}^{{commit}}", cwd=cache)
    date, subject = git("log", "-1", "--format=%cs%x00%s", commit, cwd=cache).split("\0")
    return commit, date, subject


def archive(cache: Path, commit: str, dest: Path) -> None:
    data = git("archive", "--format=tar", commit, cwd=cache, binary=True)
    with tarfile.open(fileobj=io.BytesIO(data)) as tar:
        tar.extractall(dest, filter="data")


def substitute(text: str, template: str, ns_from: str, name: str, ns: str) -> str:
    return text.replace(ns_from, ns).replace(template, name).replace(template.upper(), name.upper())


def docker_substitute(text: str, template: str, name: str, ns: str) -> str:
    """The template's names in its Dockerfile, but not where the name is a package (`apt-get
    install bzip2`): comment lines whole, elsewhere only paths and image names."""
    out = []
    for line in text.splitlines(keepends=True):
        if line.lstrip().startswith("#"):
            out.append(substitute(line, template, template[:1].upper() + template[1:], name, ns))
        else:
            out.append(re.sub(rf"(?<=[/-]){re.escape(template)}|{re.escape(template)}(?=-lake|-lean)", name, line))
    return "".join(out)


def copy_template(src: Path, dst: Path, template: str, name: str, ns: str) -> list[str]:
    ns_from = template[:1].upper() + template[1:]
    copied = []
    for item in COPIED:
        paths = sorted(p for p in (src / item).rglob("*") if p.is_file()) if (src / item).is_dir() else [src / item]
        for p in paths:
            rel = p.relative_to(src).as_posix()
            if rel in TEMPLATE_ONLY or "__pycache__" in p.parts:
                continue
            out = dst / rel
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(substitute(p.read_text(), template, ns_from, name, ns))
            out.chmod(p.stat().st_mode & 0o777)
            copied.append(rel)
    # lint_style.py's namespace exceptions: the template's oracle API modules are its own; the
    # Quirks module's (`NS.Spec.Quirks` declares the structure `Quirks` in `NS.Spec`) is the method's
    lint = dst / "tools/lint_style.py"
    if lint.exists():
        text = lint.read_text()
        keep = f'NAMESPACE_OF = {{"spec/{ns}/Spec/Quirks.lean": "{ns}.Spec"}}\n'
        text = re.sub(r"^NAMESPACE_OF = \{.*?\}\n", lambda m: keep, text, count=1, flags=re.M | re.S)
        lint.write_text(text)
    return copied


LAKEFILE = '''name = "{name}"
version = "0.1.0"
defaultTargets = ["{NS}Spec", "{NS}Oracle", "{NS}Proofs", "{NS}UnitTests"]
testDriver = "{name}_tests"

[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
{lint_options}
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "{mathlib_rev}"

# Every library builds all the modules under its root by glob: a part is added by adding its
# file, and no shared file lists the parts (lists like that conflict between parallel changes).

# The specification. Imports Mathlib only.
[[lean_lib]]
name = "{NS}Spec"
srcDir = "spec"
roots = ["{NS}.Spec"]
globs = ["{NS}.Spec.*"]

# The oracle: the executable Lean implementation. Must not import {NS}.Spec or {NS}.Proofs.
[[lean_lib]]
name = "{NS}Oracle"
srcDir = "oracle"
roots = ["{NS}.Oracle"]
globs = ["{NS}.Oracle.*"]

# Proofs that the oracle meets the specification.
[[lean_lib]]
name = "{NS}Proofs"
srcDir = "proofs"
roots = ["{NS}.Proofs"]
globs = ["{NS}.Proofs.*"]

# Unit tests: one module per part, tests/{NS}/Test/<Part>.lean, made of `#guard` and `example`,
# so building them runs them.
[[lean_lib]]
name = "{NS}UnitTests"
srcDir = "tests"
roots = ["{NS}.Test"]
globs = ["{NS}.Test.+"]

# `lake test`: the golden vectors (task {name}/tests/golden replaces tests/{NS}/Tests.lean).
[[lean_exe]]
name = "{name}_tests"
srcDir = "tests"
root = "{NS}.Tests"
'''

ROOTS = {
    "spec/{NS}/Spec.lean": '''/-!
# {name}: the specification

What {name}'s inputs and outputs are, stated declaratively, as the vendored {name} behaves:
`projects/{name}/upstream`, {pin}. Its C sources are the reference, and
`docs/surface-area.md` documents them. The oracle must agree with this specification, and
`{NS}.Proofs` shows that it does.

Each part is its own module under `{NS}.Spec`; Lake builds them all (see `lakefile.toml`), and a
module imports the parts it needs directly. This file lists none of them and is not edited by
tasks (`tools/check-sources.sh` rejects it). Definitions here favour clarity over speed; they
need not be executable. They import Mathlib and other `{NS}.Spec` modules only, never
`{NS}.Oracle`.
-/
''',
    "oracle/{NS}/Oracle.lean": '''/-!
# {name}: the oracle

The executable Lean implementation of {name}, accepting and rejecting exactly what the vendored
{name} (`projects/{name}/upstream`) does. The diff fuzzer compares it with the C library, and
`{NS}.Proofs` proves it meets `{NS}.Spec`.

The oracle imports Lean core and `Std` only: no Mathlib, no `{NS}.Spec`. Each part is its own
module under `{NS}.Oracle`; Lake builds them all. This file is not edited by tasks
(`tools/check-sources.sh` rejects it); the task that defines the oracle's public API says where
it lives.
-/
''',
    "proofs/{NS}/Proofs.lean": '''/-!
# {name}: proofs that the oracle meets the specification

Each result is its own module under `{NS}.Proofs`, importing the spec and oracle modules it is
about; Lake builds them all. This file lists none of them and is not edited by tasks
(`tools/check-sources.sh` rejects it). No `sorry`, `admit` or new `axiom` anywhere
(`tools/check-sources.sh`).
-/
''',
    "tests/{NS}/Tests.lean": '''/-!
`lake test`: the golden vectors. None yet: the `{name}/tests/golden` task replaces this file
with a driver for `tests/vectors`.
-/

/-- Exits 0: no golden vectors yet. -/
def main : IO UInt32 := do
  IO.println "{name}_tests: no golden vectors yet"
  return 0
''',
    # the parts' directories, which Lake's globs need to exist before the first part does
    "spec/{NS}/Spec/.gitkeep": "",
    "oracle/{NS}/Oracle/.gitkeep": "",
    "proofs/{NS}/Proofs/.gitkeep": "",
    "tests/{NS}/Test/.gitkeep": "",
    "checks/README.md": '''# Acceptance checks

`checks/<task>.lean`: what a task must provide, under the names other tasks will use
(`tools/check-task.sh <task>`). Written with the task, by whoever writes the task; not edited by
the task itself.
''',
    "docs/README.md": '''# {name} documentation

Written by afe-fleet tasks; see `../README.md`. Each document names the task that maintains it.
`surface-area.json` is generated (`tools/ingest_oss_fuzz.py surface {name}`, at the repository
root) and is the skeleton the surface-area task documents in `surface-area.md`.
''',
}


LEAN_SECTION = """## The Lean formalization

A specification, an executable Lean implementation (the oracle) proven to meet it, and
differential fuzzers that hold the C library and the oracle to the same behaviour. It is a Lake
package rooted here (`lakefile.toml`; {lean}).

| Directory | What | Lean library |
|---|---|---|
| `spec/` | What {name}'s inputs are and what they mean, stated declaratively | `{NS}Spec` (`{NS}.Spec.*`) |
| `oracle/` | The executable implementation | `{NS}Oracle` (`{NS}.Oracle.*`) |
| `proofs/` | Proofs that the oracle meets the spec | `{NS}Proofs` (`{NS}.Proofs.*`) |
| `tests/` | Unit tests (`#guard`) and golden vectors, run by `lake test` | `{NS}UnitTests` (`{NS}.Test.*`) |
| `fuzz/` | libFuzzer harnesses comparing the C library and the oracle | |

Behaviour is the vendored source's (`upstream/`), and where any description disagrees with it,
the source wins. `docs/surface-area.md` is the cited inventory of that source.

The rules are in [STYLE.md](STYLE.md): one module per part in the namespace named after it, no
shared files between tasks (Lake builds every module by glob, and the root modules are never
edited), citations of the C source as `file.c:LINE`, no `sorry`, `native_decide`, heartbeat
overrides or silenced linters. `checks/<task>.lean` states what each task must provide, under
the names other tasks import.

Build and check, from the repository root:

```sh
docker build -t afe-{name}-lean:dev -f images/{name}-lean/Dockerfile projects/{name}   # once per host
projects/{name}/tools/verify.sh                 # every stage
projects/{name}/tools/verify.sh build style     # only these, after fixing what they reported
projects/{name}/tools/check-task.sh <task>      # what that task must provide
```

`verify.sh` runs named stages and ends each with `verify: STAGE: ok` or `FAILED`: `packages`
(the image's prebuilt Lake packages), `sources` (no `sorry`/`admit`/`axiom`, import rules,
untouched root modules, citations, the fuzz setup, the deviation ledger), `build`, `style`,
`axioms` (`propext`, `Classical.choice`, `Quot.sound` only), `lint` (doc strings, unused
arguments) and `test` (`lake test`).

The image carries the Lake dependencies of `lake-manifest.json`, Mathlib's build included,
read-only in `/opt/{name}-lake/.lake/packages`; `tools/use-image-packages.sh` links them into a
checkout. Changing `lake-manifest.json` means rebuilding the image.

The tasks are in afe-tasks under `tasks/{name}/`.
"""


def lean_version(proj: Path) -> str:
    tc = (proj / "lean-toolchain").read_text().strip().rsplit(":", 1)[-1]
    m = re.search(r'"name":\s*"mathlib".*?"inputRev":\s*"([^"]+)"', (proj / "lake-manifest.json").read_text(), re.S)
    return f"Lean {tc.removeprefix('v')}, Mathlib {m.group(1) if m else '?'}"


def license_line(up: Path) -> str:
    for n in ("LICENSE", "LICENSE.txt", "LICENSE.md", "COPYING", "COPYRIGHT"):
        if (up / n).is_file():
            first = next((ln.strip() for ln in (up / n).read_text(errors="replace").splitlines() if ln.strip()), "")
            return f"`upstream/{n}` ({first[:80]})"
    return "not found: read upstream/ and state it here"


def import_seeds(up: Path, patterns: list[str], dest: Path) -> list[tuple[str, str, int]]:
    """Copy upstream files matching OSS-Fuzz's seed patterns (at most SEED_MAX bytes, one per
    content) to dest as `<path with / as __>`. Returns (seed name, upstream path, size)."""
    dest.mkdir(parents=True, exist_ok=True)
    seen: set[str] = set()
    out = []
    for p in sorted(f for pat in patterns for f in up.rglob(pat) if f.is_file()):
        data = p.read_bytes()
        digest = hashlib.sha1(data).hexdigest()
        if len(data) > SEED_MAX or digest in seen:
            continue
        seen.add(digest)
        rel = p.relative_to(up).as_posix()
        name = rel.replace("/", "__")
        (dest / name).write_bytes(data)
        out.append((name, rel, len(data)))
    return out


def vendor(args) -> int:
    name, ns = args.name, args.namespace or args.name[:1].upper() + args.name[1:]
    proj = REPO / "projects" / name
    if proj.exists():
        print(f"ingest: {proj} exists; move it away first", file=sys.stderr)
        return 1
    ofz = Path(args.oss_fuzz) / "projects" / name
    meta = yaml_scalars((ofz / "project.yaml").read_text())
    url = meta.get("main_repo")
    if not url:
        print(f"ingest: no main_repo in {ofz}/project.yaml", file=sys.stderr)
        return 1
    pkgs, clones, build_from = dockerfile_facts((ofz / "Dockerfile").read_text())
    cache = Path(args.cache) / f"{name}.git"
    commit, date, subject = fetch(url, args.ref, cache)
    print(f"ingest: {name} {args.ref} = {commit} ({date}, {subject})")

    up = proj / "upstream"
    up.mkdir(parents=True)
    archive(cache, commit, up)
    # OSS-Fuzz's build.sh: in its project directory, or copied from the upstream tree
    if (ofz / "build.sh").exists():
        build_sh, build_where = (ofz / "build.sh").read_text(), f"oss-fuzz `projects/{name}/build.sh`"
    elif build_from and build_from.split("/", 1)[0] == url.rstrip("/").removesuffix(".git").rsplit("/", 1)[-1]:
        inner = build_from.split("/", 1)[1]
        build_sh, build_where = (up / inner).read_text(), f"`upstream/{inner}`"
    else:
        build_sh, build_where = "", "not found"
    ofz_rev = git("log", "-1", "--format=%h %cs", "--", f"projects/{name}", cwd=Path(args.oss_fuzz))

    tpl = REPO / "projects" / args.template
    copied = copy_template(tpl, proj, args.template, name, ns)
    manifest = (proj / "lake-manifest.json").read_text()
    mathlib_rev = re.search(r'"name":\s*"mathlib".*?"inputRev":\s*"([^"]+)"', manifest, re.S) or \
        re.search(r'"inputRev":\s*"([^"]+)"', manifest)
    tpl_lake = (tpl / "lakefile.toml").read_text()
    lint_options = "\n".join(ln for ln in tpl_lake.splitlines()
                             if ln.startswith(("weak.linter", "# Mathlib's style", "# tools/verify.sh")))
    fill = {"name": name, "NS": ns, "pin": f"commit {commit[:7]}, {args.ref}",
            "mathlib_rev": mathlib_rev.group(1), "lint_options": lint_options + "\n"}
    (proj / "lakefile.toml").write_text(LAKEFILE.format(**fill))
    for rel, text in ROOTS.items():
        out = proj / rel.format(**fill)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text.format(**fill))

    seeds = import_seeds(up, seed_patterns(build_sh), proj / "fuzz/corpus/seed")
    fuzzers = sorted(set(re.findall(r"\b(\w+_fuzzer)\b", build_sh)))
    config_edits = re.findall(r'-e\s+"(s/[^"]+)"', build_sh)
    (proj / "fuzz/oss-fuzz.md").write_text(
        f"# What OSS-Fuzz builds for {name}\n\n"
        f"From {build_where} (oss-fuzz {ofz_rev}). Starting points for this project's own harnesses;"
        f" nothing here is built by `fuzz/` yet.\n\n"
        f"- Fuzzers: {', '.join(f'`{f}`' for f in fuzzers) or 'none found'}"
        f" (sources under `upstream/`; `grep -rl LLVMFuzzerTestOneInput upstream`).\n"
        f"- Configuration edits before building: {', '.join(f'`{e}`' for e in config_edits) or 'none'}.\n"
        f"- Seed corpus: every upstream file matching {', '.join(f'`{p}`' for p in seed_patterns(build_sh)) or 'nothing'};"
        f" {len(seeds)} of them (one per content, at most {SEED_MAX} bytes) are in `corpus/seed/`,"
        f" named after their path in `upstream/` (`/` as `__`).\n"
        + (f"\n```sh\n{build_sh.strip()}\n```\n" if build_sh else ""))

    deps = [(u, d) for u, d in clones if u.rstrip("/").removesuffix(".git") != url.rstrip("/").removesuffix(".git")]
    # the image's packages beyond the template's: OSS-Fuzz's, less its autotools (`surface` uses CMake)
    extra = sorted(set(pkgs) - {"make", "autoconf", "automake", "libtool"} | {"cmake"})
    (proj / "README.md").write_text(
        f"# {name}\n\n"
        f"| | |\n|---|---|\n"
        f"| Upstream | {url} (homepage {meta.get('homepage', '?')}) |\n"
        f"| Commit | `{commit}` ({date}, \"{subject}\") |\n"
        f"| Release | `{args.ref}` |\n"
        f"| License | {license_line(up)} |\n"
        f"| OSS-Fuzz | `projects/{name}` at oss-fuzz {ofz_rev}; build script {build_where} |\n"
        f"| Dependencies | {', '.join(f'{d} ({u})' for u, d in deps) or 'none'}: outside the formalization;"
        f" the image adds {', '.join(f'`{p}`' for p in extra)} to the template's packages"
        f" (OSS-Fuzz's Dockerfile installs {', '.join(f'`{p}`' for p in pkgs) or 'none'}) |\n\n"
        f"`upstream/` is `git archive` of that commit, unmodified. Do not edit it: changes to {name}"
        f" itself go upstream. To move the pin, replace the directory with a newer `git archive` and"
        f" update this file in the same commit.\n\n"
        f"Created by `tools/ingest_oss_fuzz.py vendor {name} --ref {args.ref}"
        f"{f' --namespace {ns}' if args.namespace else ''}` from the `{args.template}` project:"
        f" `tools/`, `STYLE.md` and `AGENTS.md` are its copies with the names replaced, and this"
        f" project owns them. Lean namespace: `{ns}` (`{ns}.Spec`, `{ns}.Oracle`, `{ns}.Proofs`,"
        f" `{ns}.Test`).\n\n"
        f"## Layout\n\n"
        f"- `upstream/`: the vendored source.\n"
        f"- `spec/`, `oracle/`, `proofs/`, `tests/`: the Lean formalization; `tools/verify.sh` checks it.\n"
        f"- `checks/`: each task's acceptance check (`tools/check-task.sh <task>`).\n"
        f"- `docs/`: `surface-area.json` (generated: `tools/ingest_oss_fuzz.py surface {name}`) and"
        f" what the tasks write.\n"
        f"- `fuzz/`: `oss-fuzz.md` (what OSS-Fuzz fuzzes) and `corpus/seed/`; the harnesses come with"
        f" the fuzz tasks.\n\n" + LEAN_SECTION.format(name=name, NS=ns, lean=lean_version(proj)))

    gi = REPO / ".gitignore"
    lines = [f"/projects/{name}/.lake/", f"/projects/{name}/build/", f"/projects/{name}/fuzz/build/",
             f"/projects/{name}/fuzz/corpus/*/", f"!/projects/{name}/fuzz/corpus/seed/"]
    text = gi.read_text() if gi.exists() else ""
    new = [ln for ln in lines if ln not in text.splitlines()]
    if new:
        gi.write_text(text.rstrip("\n") + f"\n# {name}: Lake's build, the surface build, fuzzer builds and corpora\n"
                      + "\n".join(new) + "\n")

    img = REPO / "images" / f"{name}-lean"
    img.mkdir(parents=True, exist_ok=True)
    docker = (REPO / "images" / f"{args.template}-lean" / "Dockerfile").read_text()
    docker = docker_substitute(docker, args.template, name, ns)
    apt_tail = "python3 xz-utils zstd"  # the end of the template's package list
    if docker.count(apt_tail) != 1:
        print(f"ingest: the template's Dockerfile no longer lists `{apt_tail}` once: add {' '.join(extra)} by hand",
              file=sys.stderr)
        return 1
    docker = docker.replace(apt_tail, f"{apt_tail} {' '.join(extra)}")
    (img / "Dockerfile").write_text(docker)

    print(f"ingest: projects/{name}: {len(copied)} template files, {len(seeds)} seeds; "
          f"images/{name}-lean/Dockerfile (+ {' '.join(extra)})")
    print(f"ingest: next: docker build -t afe-{name}-lean:dev -f images/{name}-lean/Dockerfile projects/{name};"
          f" then, in it, tools/ingest_oss_fuzz.py surface {name} --header <public header>")
    return 0


# -- surface ----------------------------------------------------------------------------------

def surface(args) -> int:
    proj = REPO / "projects" / args.name
    build = proj / "build" / "surface"
    build.mkdir(parents=True, exist_ok=True)
    subprocess.run(["cmake", "-S", str(proj / "upstream"), "-B", str(build), "-DCMAKE_C_COMPILER=clang",
                    "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON", *args.cmake_flag], check=True, stdout=subprocess.DEVNULL)
    # generated headers (configuration) before the AST dump reads them
    subprocess.run(["cmake", "--build", str(build), f"-j{os.cpu_count() or 1}"], check=True, stdout=subprocess.DEVNULL)
    cmd = [sys.executable, str(proj / "tools/extract_surface.py"), "--root", "upstream",
           "--compile-commands", str(build / "compile_commands.json"), "--out", "docs/surface-area.json"]
    for h in args.header:
        cmd += ["--header", h]
    for h in args.private_header:
        cmd += ["--private-header", h]
    subprocess.run(cmd, check=True, cwd=proj)
    print(f"ingest: projects/{args.name}/docs/surface-area.json written")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    v = sub.add_parser("vendor", help="create projects/NAME from OSS-Fuzz and the template")
    v.add_argument("name")
    v.add_argument("--ref", required=True, help="the upstream tag, branch or commit to pin")
    v.add_argument("--namespace", help="the Lean namespace (default: NAME capitalised)")
    v.add_argument("--template", default="bzip2", help="the project to copy tools/ and the rules from")
    v.add_argument("--oss-fuzz", default=str(DEFAULT_OSS_FUZZ), help="a checkout of google/oss-fuzz")
    v.add_argument("--cache", default=str(Path.home() / ".cache/afe-oss/ingest"), help="where upstream clones are kept")
    s = sub.add_parser("surface", help="(in the image) docs/surface-area.json from a CMake build")
    s.add_argument("name")
    s.add_argument("--header", action="append", required=True, help="a public header, relative to upstream/")
    s.add_argument("--private-header", action="append", default=[], help="an internal header, relative to upstream/")
    s.add_argument("--cmake-flag", action="append", default=[], help="passed to cmake's configure step")
    args = ap.parse_args()
    return vendor(args) if args.cmd == "vendor" else surface(args)


if __name__ == "__main__":
    sys.exit(main())
