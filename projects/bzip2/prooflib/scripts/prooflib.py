#!/usr/bin/env python3
"""The prooflib track's generators and record checks (stdlib only; runs in the image).

    scripts/prooflib.py atoms [--out DIR] [OBJ...]   regenerate Bzip2ProofLib/Atoms/<Obj>.lean
    scripts/prooflib.py decomp [--out DIR] F...      regenerate fn/<F>/Decomp.lean
    scripts/prooflib.py regen-check [--blocks-only] F  regenerate F's atoms and blocks in a
                                                     temporary directory and compare with what is
                                                     committed (--blocks-only: only the blocks)
    scripts/prooflib.py record F                     check results/<F>.toml; print shell variables
    scripts/prooflib.py modules F                    the Lean modules under fn/<F>/
    scripts/prooflib.py init F...                    (setup) write fn/<F>/decompile.toml from
                                                     `arm64-decompile --inspect`
    scripts/prooflib.py facts F...                   (setup) per-function facts: instructions,
                                                     blocks, relocations, callees

Objects come from objects/build.sh (objects/build/<obj>.o). F is a function name as in
../trial/targets.tsv. Paths are relative to projects/bzip2/prooflib. With PROOFLIB_ENGINE set to
a checkout of code-verification (scripts/engine-check.sh), the tools it has built are used.
"""

import argparse
import difflib
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
TARGETS = HERE.parent / "trial" / "targets.tsv"
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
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
# optional (trial/CONTRACT.md section 8): true when the proof also shows the function returns
OPTIONAL = {"terminates": bool}


def tool(name: str) -> str:
    """A code-verification tool: the build of the checkout in PROOFLIB_ENGINE if it has one
    (scripts/engine-check.sh), else on the PATH (the image), else the vendored checkout's build."""
    engine = os.environ.get("PROOFLIB_ENGINE")
    if engine:
        built = Path(engine) / "arm64-semantics/tools/target/release" / name
        if built.exists():
            return str(built)
    found = shutil.which(name)
    if found:
        return found
    vendored = HERE / "vendor/code-verification/arm64-semantics/tools/target/release" / name
    if vendored.exists():
        return str(vendored)
    sys.exit(f"prooflib.py: `{name}` is neither on the PATH nor in vendor/ (use the image)")


def targets() -> dict[str, dict]:
    """targets.tsv: function -> {milestone, object, source, lines, calls}."""
    out = {}
    lines = TARGETS.read_text().splitlines()
    for line in lines[1:]:
        milestone, fn, source, nlines, calls = (line.split("\t") + [""])[:5]
        out[fn] = {"milestone": milestone, "object": source.split(".c:")[0], "source": source,
                   "lines": int(nlines), "calls": [c for c in calls.split(",") if c]}
    return out


def module_name(obj: str) -> str:
    return obj[0].upper() + obj[1:]


def atoms_path(obj: str, base: Path = HERE) -> Path:
    return base / "Bzip2ProofLib" / "Atoms" / f"{module_name(obj)}.lean"


ATOM_RE = re.compile(r'@\[expose\] def (\w+)Atom : AtomSep\.ObjLink\.(CodeAtom|ObjDataAtom) :=\n'
                     r'  \{ id := \w+\n    debugName := "([^"]*)"')


def atom_of(fn: str, obj: str) -> str | None:
    """The atom identifier of function `fn` in its object's atoms file, or None (no code)."""
    text = atoms_path(obj).read_text()
    for ident, kind, debug in ATOM_RE.findall(text):
        if kind == "CodeAtom" and debug in (f".text.{fn}", f".text.unlikely.{fn}"):
            return ident
    return None


def run(cmd: list[str], **kw) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, check=True, text=True, **kw)


CONFIG_LINE_RE = re.compile(r"^(- \*\*Translation config\*\*: `)[^`]*(`)", re.M)


def gen_atoms(objs: list[str], out: Path) -> None:
    for obj in objs:
        run([tool("elf2lean"), "--config", str(HERE / "objects" / f"{obj}.toml"),
             "--module-prefix", "Bzip2ProofLib.Atoms", "--out-dir", str(out)],
            cwd=HERE, stdout=subprocess.DEVNULL)
        # The module doc gives the configuration's path relative to the engine's checkout, which
        # is absolute when they share no directory but `/` (the image: /opt/code-verification).
        # Give it from the repository root instead, the same on every machine. (The module doc is
        # provenance only: regen-check compares the files without it.)
        p = atoms_path(obj, out)
        text = p.read_text()
        fixed = CONFIG_LINE_RE.sub(
            lambda m: m.group(1) + f"projects/bzip2/prooflib/objects/{obj}.toml" + m.group(2), text)
        if fixed != text:
            p.write_text(fixed)


SHARD_IMPORT_RE = re.compile(r"^((?:public )?import )\S*?(Decomp\.(?:Meta|Shard\d+)|\b(?:Meta|Shard\d+))$", re.M)


def gen_decomp(fns: list[str], base: Path | None) -> None:
    for fn in fns:
        cmd = [tool("arm64-decompile"), "--config", str(HERE / "fn" / fn / "decompile.toml"), "-q"]
        if base is not None:
            cmd += ["--base-dir", str(base)]
        run(cmd, cwd=HERE, stdout=subprocess.DEVNULL)
        # With `shards`, the decompiler names the shard modules after the path from the nearest
        # directory with a lakefile and an `Arm64/` or `.git` (here the repository root:
        # `projects.bzip2.prooflib.fn.<f>.Decomp.Meta`; in a temporary directory, `Meta`).
        # Name them as this package does: `fn.<f>.Decomp.Meta`.
        out = (base or HERE) / "fn" / fn
        for p in out.rglob("*.lean"):
            text = p.read_text()
            fixed = SHARD_IMPORT_RE.sub(
                lambda m: m.group(1) + f"fn.{fn}.Decomp." + m.group(2).removeprefix("Decomp."), text)
            if fixed != text:
                p.write_text(fixed)


def body(path: Path) -> list[str]:
    """A generated Lean file without its module doc (`/-! ... -/`), which records local paths
    and tool versions."""
    out, skip = [], False
    for line in path.read_text().splitlines():
        if line == "/-!":
            skip = True
        elif skip and line == "-/":
            skip = False
        elif not skip:
            out.append(line)
    return out


def compare_trees(new: Path, old: Path, rel: str) -> list[str]:
    """Differences between generated files under new/rel and old/rel (both directions)."""
    fails = []
    a, b = new / rel, old / rel
    if a.is_file() or b.is_file():
        pairs = [(a, b)]
    else:
        names = {p.relative_to(a) for p in a.rglob("*") if p.is_file()} if a.exists() else set()
        names |= {p.relative_to(b) for p in b.rglob("*") if p.is_file()
                  and (p.suffix in (".lean", ".bin"))} if b.exists() else set()
        pairs = [(a / n, b / n) for n in sorted(names)]
    for x, y in pairs:
        shown = y.relative_to(HERE) if y.is_relative_to(HERE) else y
        if not y.exists():
            fails.append(f"{shown}: generated but not committed")
        elif not x.exists():
            fails.append(f"{shown}: committed but not generated")
        elif x.suffix == ".bin":
            if x.read_bytes() != y.read_bytes():
                fails.append(f"{shown}: differs from the regenerated bytes")
        elif body(x) != body(y):
            diff = list(difflib.unified_diff(body(y), body(x), "committed", "regenerated",
                                             lineterm="", n=1))
            fails.append(f"{shown}: differs from the regenerated file:\n" + "\n".join(diff[:20]))
    return fails


def regen_check(fn: str, blocks_only: bool = False) -> int:
    """Regenerate fn's atoms and blocks in a temporary directory and compare them with what is
    committed; with blocks_only, only the blocks, from the committed atoms (no objects needed)."""
    t = targets()[fn]
    obj = t["object"]
    fails = []
    with tempfile.TemporaryDirectory() as tmp:
        tmpdir = Path(tmp)
        if blocks_only:
            shutil.copytree(HERE / "Bzip2ProofLib" / "Atoms", tmpdir / "Bzip2ProofLib" / "Atoms")
        else:
            gen_atoms([obj], tmpdir)
            fails += compare_trees(tmpdir, HERE, f"Bzip2ProofLib/Atoms/{module_name(obj)}.lean")
            binf = f"Bzip2ProofLib/Atoms/{module_name(obj)}.bin"
            if (tmpdir / binf).exists() or (HERE / binf).exists():
                fails += compare_trees(tmpdir, HERE, binf)
        if (HERE / "fn" / fn / "decompile.toml").exists():
            gen_decomp([fn], tmpdir)
            out = tmpdir / "fn" / fn
            for p in sorted(out.rglob("*.lean")) if out.exists() else []:
                fails += compare_trees(tmpdir, HERE, str(p.relative_to(tmpdir)))
            committed = HERE / "fn" / fn
            for p in sorted(committed.rglob("Decomp*.lean")) + sorted(committed.glob("Decomp/**/*.lean")):
                if not (tmpdir / p.relative_to(HERE)).exists():
                    fails.append(f"{p.relative_to(HERE)}: committed but not generated")
    for f in dict.fromkeys(fails):
        print(f"check-task: FAIL {fn}: {f}")
    return 1 if fails else 0


def record(fn: str) -> int:
    """Checks results/<fn>.toml and prints shell assignments for check-task.sh."""
    path = HERE / "results" / f"{fn}.toml"
    fails = []
    try:
        rec = tomllib.loads(path.read_text())
    except FileNotFoundError:
        print(f"check-task: FAIL {fn}: no results/{fn}.toml")
        return 1
    except tomllib.TOMLDecodeError as e:
        print(f"check-task: FAIL {fn}: results/{fn}.toml does not parse: {e}")
        return 1
    for k, ty in FIELDS.items():
        if k not in rec:
            fails.append(f"results/{fn}.toml: missing field `{k}`")
        elif not isinstance(rec[k], ty) or (ty is list and not all(isinstance(x, str) for x in rec[k])):
            fails.append(f"results/{fn}.toml: `{k}` must be a {'list of strings' if ty is list else 'string'}")
    for k in rec:
        if k not in FIELDS and k not in OPTIONAL:
            fails.append(f"results/{fn}.toml: unknown field `{k}`")
    if "terminates" in rec and not isinstance(rec["terminates"], bool):
        fails.append(f"results/{fn}.toml: `terminates` must be a boolean")
    if fails:
        for f in fails:
            print(f"check-task: FAIL {fn}: {f}")
        return 1
    if fn not in targets():
        fails.append(f"`{fn}` is not a function of trial/targets.tsv")
    if rec["function"] != fn:
        fails.append(f"results/{fn}.toml: function = {rec['function']!r}")
    level = rec["level"]
    if level == "none":
        if not rec["blocked"]:
            fails.append('level = "none" needs `blocked` (why the function cannot reach L0)')
    elif level not in LEVELS:
        fails.append(f"level = {level!r}: must be one of {', '.join(LEVELS)} (or \"none\" with `blocked`)")
    if level in LEVELS and not rec["theorems"]:
        fails.append("`theorems` is empty")
    if level in LEVELS[2:] and not rec["oracle"]:
        fails.append(f"level {level} needs `oracle`")
    if level in LEVELS[3:]:
        for u in rec["uses"]:
            p = HERE / "results" / f"{u}.toml"
            ulevel = tomllib.loads(p.read_text()).get("level") if p.exists() else None
            # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
            need = 1 if oracleless(u) else 2
            if ulevel not in LEVELS[need:]:
                fails.append(f"uses {u}, whose record is at {ulevel or 'no record'} (L3 needs L{need} or above)")
    for f in fails:
        print(f"check-task: FAIL {fn}: {f}")
    obj = targets().get(fn, {}).get("object", "")
    print(f"level={shlex.quote(level)}", file=sys.stderr)
    print(f"object={shlex.quote(obj)}", file=sys.stderr)
    print(f"oracle={shlex.quote(rec['oracle'])}", file=sys.stderr)
    print(f"theorems={shlex.quote(' '.join(rec['theorems']))}", file=sys.stderr)
    atom = atom_of(fn, obj) if obj and atoms_path(obj).exists() else None
    print(f"atom={shlex.quote(atom or '')}", file=sys.stderr)
    return 1 if fails else 0


def modules(fn: str) -> None:
    d = HERE / "fn" / fn
    for p in sorted(d.rglob("*.lean")) if d.exists() else []:
        rel = p.relative_to(HERE).with_suffix("")
        print(".".join(rel.parts))


def inspect(fn: str) -> tuple[str, str, str]:
    """(atom, object, `--inspect` output) for fn."""
    obj = targets()[fn]["object"]
    atom = atom_of(fn, obj)
    if atom is None:
        sys.exit(f"{fn}: no code atom in {atoms_path(obj).relative_to(HERE)}")
    out = subprocess.run([tool("arm64-decompile"), "--inspect", "--atoms",
                          str(atoms_path(obj).relative_to(HERE)), "--atom", atom],
                         cwd=HERE, text=True, capture_output=True)
    return atom, obj, out.stdout + out.stderr


# External callees (called through a symbol: the C library, and libbz2's global functions, whose
# ABI clang cannot change): their AAPCS64 signatures from the C prototypes ([argument registers,
# result registers]). `arm64-decompile` guesses an external callee's signature from what the
# caller leaves live (fwrite: 7 arguments, fgetc: none, BZ2_bz__AssertH__fail: a result), so
# `init` writes these instead. Variadic fprintf: all eight argument registers, and no result
# (libbz2 never uses it, and `arm64-decompile` needs a tail call's callee to return what the
# caller returns: mainSort tail-calls fprintf). Static callees (`atom:...`) keep the inferred
# signature: clang may drop their unused arguments.
EXTERN_SIGS = {
    "BZ2_bz__AssertH__fail": [1, 0], "BZ2_hbCreateDecodeTables": [7, 0],
    "BZ2_hbMakeCodeLengths": [4, 0], "BZ2_hbAssignCodes": [5, 0], "BZ2_indexIntoF": [2, 1],
    "BZ2_blockSort": [1, 0], "BZ2_bsInitWrite": [1, 0], "BZ2_compressBlock": [2, 0],
    "BZ2_decompress": [1, 1], "BZ2_bzCompressInit": [4, 1], "BZ2_bzCompress": [2, 1],
    "BZ2_bzCompressEnd": [1, 1], "BZ2_bzDecompressInit": [3, 1], "BZ2_bzDecompress": [1, 1],
    "BZ2_bzDecompressEnd": [1, 1], "BZ2_bzWriteOpen": [5, 1], "BZ2_bzWrite": [4, 0],
    "BZ2_bzWriteClose": [5, 0], "BZ2_bzWriteClose64": [7, 0], "BZ2_bzReadOpen": [6, 1],
    "BZ2_bzReadClose": [2, 0], "BZ2_bzRead": [4, 1], "BZ2_bzlibVersion": [0, 1],
    "memset": [3, 1], "memcpy": [3, 1], "malloc": [1, 1], "free": [1, 0], "exit": [1, 0],
    "fprintf": [8, 0], "fwrite": [4, 1], "fread": [4, 1], "fputc": [2, 1], "fgetc": [1, 1],
    "ungetc": [2, 1], "ferror": [1, 1], "fflush": [1, 1], "fclose": [1, 1], "fopen": [2, 1],
    "fdopen": [2, 1],
    "strlen": [1, 1], "__ctype_b_loc": [0, 1]}
NORETURN = ["exit"]


def toml_value(v) -> str:
    if isinstance(v, dict):
        return "{ " + ", ".join(f"{toml_value(k)} = {toml_value(x)}" for k, x in v.items()) + " }"
    if isinstance(v, list):
        return "[" + ", ".join(toml_value(x) for x in v) + "]"
    if isinstance(v, str):
        return '"' + v + '"'
    return str(v).lower() if isinstance(v, bool) else str(v)


def fn_name(fn: str) -> str:
    return fn[4:] if fn.startswith("BZ2_") else fn


def init(fn: str, extra: dict[str, str]) -> None:
    atom, obj, text = inspect(fn)
    stanza = text.split("# Ready-to-paste decompile.toml stanza:", 1)
    keep = []
    if len(stanza) == 2:
        for line in stanza[1].strip().splitlines():
            if line.startswith(("[[fn]]", "atom =", "v2 =")) or not line.strip():
                continue
            key = line.split("=", 1)[0].strip()
            # The cold-block heuristic marks every block after a call it thinks does not return
            # (BZ2_bz__AssertH__fail's fwrite and exit, which always run): never taken from it.
            if key in extra or key == "unreachable_blocks":
                continue
            if key == "call_sigs":
                sigs = tomllib.loads(line)["call_sigs"]
                for k in sigs:
                    if k in EXTERN_SIGS:
                        # The prototype fixes the general-register counts; keep what the
                        # decompiler inferred after them (FP/SIMD arguments and results, as in
                        # fprintf's `double` in v0: [8, 0, 1, 0]).
                        sigs[k] = EXTERN_SIGS[k] + sigs[k][2:]
                line = f"call_sigs = {toml_value(sigs)}"
                noret = [k for k in sigs if k in NORETURN]
                if noret and "noreturn_syms" not in extra:
                    keep.append(f"noreturn_syms = {toml_value(noret)}")
            keep.append(line)
    else:
        sys.exit(f"{fn}: arm64-decompile --inspect gave no stanza:\n{text}")
    if fn in EXTERN_SIGS:  # a global function: its ABI is the C prototype's
        nargs, nrets = EXTERN_SIGS[fn]
        keep = [l for l in keep if l.split("=", 1)[0].strip() not in ("args", "ret")]
        keep[:0] = [f"args = {toml_value([f'x{i}' for i in range(nargs)])}",
                    f"ret = {toml_value(['x0'] if nrets else [])}"]
    for k, v in extra.items():
        keep.append(f"{k} = {v}")
    header = [f"# `arm64-decompile` configuration for `{fn}` ({targets()[fn]['source']}): lift the",
              f"# function's code atom `{atom}Atom` (objects/build/{obj}.o) to LowIR with a",
              "# kernel-checked certificate that the blocks are the bytes (fn/<F>/Decomp.lean).",
              "# Written by `scripts/prooflib.py init` from `arm64-decompile --inspect`; the ABI",
              "# fields below may be edited (then regenerate: scripts/prooflib.py decomp <F>).",
              'base_dir = "../.."',
              f'atoms = "Bzip2ProofLib/Atoms/{module_name(obj)}.lean"',
              f'out_dir = "fn/{fn}"',
              "v2 = true", "",
              "[[fn]]",
              f'atom = "{atom}"',
              f'fn_name = "{fn_name(fn)}"',
              'out = "Decomp.lean"',
              f'namespace = "Bzip2ProofLib.Decomp.{fn}"',
              f'atom_import = "Bzip2ProofLib.Atoms.{module_name(obj)}"']
    d = HERE / "fn" / fn
    d.mkdir(parents=True, exist_ok=True)
    (d / "decompile.toml").write_text("\n".join(header + keep) + "\n")


RELOC_RE = re.compile(r'\{ offset := (0x[0-9a-f]+), kind := \.(\w+), target := (\.sym "([^"]+)" \w+|\.atom (\w+)AtomId (\d+)), addend := (-?\d+) \}')


def facts(fn: str) -> dict:
    """Facts about fn's code atom: size, blocks, relocations, callees, data, indirect calls."""
    obj = targets()[fn]["object"]
    atom = atom_of(fn, obj)
    if atom is None:
        return {"function": fn, "object": obj, "atom": ""}
    text = atoms_path(obj).read_text()
    start = text.index(f"def {atom}Atom : AtomSep.ObjLink.CodeAtom :=")
    end = text.find("@[expose] def", start + 1)
    chunk = text[start:end if end > 0 else len(text)]
    m = re.search(r'include_bytes% "[^"]+" (\d+) (\d+)', chunk)
    nbytes = int(m.group(2)) if m else chunk.split("relocs :=")[0].count("#8")
    kinds, calls, data = {}, [], []
    for off, kind, _, sym, atomtgt, _, _ in RELOC_RE.findall(chunk):
        kinds[kind] = kinds.get(kind, 0) + 1
        target = sym or atomtgt
        if kind in ("call26", "jump26"):
            calls.append(target + (" (tail)" if kind == "jump26" else ""))
        else:
            data.append(target)
    objdump = shutil.which("llvm-objdump") or "llvm-objdump"
    dis = subprocess.run([objdump, "-d", "--no-show-raw-insn", str(HERE / "objects/build" / f"{obj}.o"),
                          f"--section=.text.{fn}", f"--section=.text.unlikely.{fn}"],
                         text=True, capture_output=True).stdout
    blr = len(re.findall(r"\tblr\t", dis))
    dec = HERE / "fn" / fn / "Decomp.lean"
    blocks = None
    if dec.exists():
        mb = re.search(r"BlockOffs : List Nat := (.*)", dec.read_text())
        blocks = len(re.findall(r"\d+", mb.group(1))) if mb else None
    dec_lines = sum(len(p.read_text().splitlines()) for p in (HERE / "fn" / fn).rglob("Decomp*.lean")) \
        + sum(len(p.read_text().splitlines()) for p in (HERE / "fn" / fn).glob("Decomp/**/*.lean"))
    def uniq(xs):
        out = {}
        for x in xs:
            out[x] = out.get(x, 0) + 1
        return ", ".join(f"{k}" + (f" x{v}" if v > 1 else "") for k, v in out.items())
    return {"function": fn, "object": obj, "atom": atom, "insns": nbytes // 4, "blocks": blocks,
            "relocs": ", ".join(f"{v} {k}" for k, v in sorted(kinds.items())) or "none",
            "calls": uniq(calls) or "none", "data": uniq(data) or "none", "blr": blr,
            "decomp_lines": dec_lines}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("atoms"); a.add_argument("--out", type=Path, default=HERE); a.add_argument("objs", nargs="*")
    d = sub.add_parser("decomp"); d.add_argument("--out", type=Path); d.add_argument("fns", nargs="+")
    for name in ("regen-check", "record", "modules"):
        s = sub.add_parser(name); s.add_argument("fn")
        if name == "regen-check":
            s.add_argument("--blocks-only", action="store_true",
                           help="compare only the blocks, from the committed atoms")
    fa = sub.add_parser("facts"); fa.add_argument("fns", nargs="*")
    i = sub.add_parser("init"); i.add_argument("--set", action="append", default=[],
                                               help="KEY=TOML: extra [[fn]] field")
    i.add_argument("fns", nargs="+")
    args = ap.parse_args()
    if args.cmd == "atoms":
        objs = args.objs or sorted({t["object"] for t in targets().values()} | {"crctable", "randtable"})
        gen_atoms(objs, args.out)
    elif args.cmd == "decomp":
        gen_decomp(args.fns, args.out)
    elif args.cmd == "regen-check":
        return regen_check(args.fn, args.blocks_only)
    elif args.cmd == "record":
        return record(args.fn)
    elif args.cmd == "modules":
        modules(args.fn)
    elif args.cmd == "facts":
        cols = ["function", "object", "atom", "insns", "blocks", "relocs", "calls", "data", "blr",
                "decomp_lines"]
        print("\t".join(cols))
        for fn in args.fns or list(targets()):
            fa = facts(fn)
            print("\t".join(str(fa.get(c, "")) for c in cols))
    elif args.cmd == "init":
        extra = dict(s.split("=", 1) for s in args.set)
        for fn in args.fns:
            init(fn, extra)
    return 0


if __name__ == "__main__":
    sys.exit(main())
