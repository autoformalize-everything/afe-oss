#!/usr/bin/env python3
"""Extract a C library's surface from its source, with clang and nm only.

The mechanical half of docs/surface-area.json, for onboarding a project: what the library
defines, declares, exports and calls, with where. The prose half (what each function means,
its errors, pre- and postconditions) is still written by hand against this skeleton.

    functions   every function the library defines or its headers declare: signature,
                parameters, return type, static or not, where defined and declared, whether a
                public header declares it (`public`) and whether the objects export it
                (`exported`, from nm), and what it calls: `calls` (direct), `indirect_calls`
                (through a pointer: `->bzalloc`, or `*` when not through a field), `refs`
                (functions whose address it takes)
    data        file-scope variables: type, static or not, exported
    types       structs and unions (fields with type, and their layout: offsets and sizes in
                bits and bytes, from clang's record layouts), typedefs, enums (constants)
    macros      every macro the headers and sources define (after configuration), with value
                and parameters; `public` when a public header defines it. `tested` lists the
                macros public headers test (#ifdef, defined()) without defining.

Each translation unit is read with `clang -Xclang -ast-dump=json`; macros with `clang -E -dD`;
layouts with `-Xclang -fdump-record-layouts` on a probe that takes the size of every record;
exports with `nm` on objects built with the same flags. Locations are relative to --root.

    tools/extract_surface.py --root upstream --header bzlib.h --private-header bzlib_private.h \\
        --source blocksort.c ... [--cflags '-I upstream'] [--out surface.json]
    tools/extract_surface.py --compile-commands build/compile_commands.json --root src --header png.h
    tools/extract_surface.py ... --compare docs/surface-area.json   # against a curated surface

With --compare, prints every difference in names, `public` and signatures from the curated file
(its `functions`, `data`, `types`, `macros`) and exits 1 if there is any.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

# -- running clang ------------------------------------------------------------------------------


class Clang:
    def __init__(self, clang: str, nm: str, root: Path):
        self.clang, self.nm, self.root = clang, nm, root.resolve()

    def run(self, args: list[str], cwd: Path) -> str:
        p = subprocess.run([self.clang, *args], cwd=cwd, capture_output=True, text=True, errors="replace")
        if p.returncode != 0:
            sys.exit(f"extract_surface: clang {shlex.join(args)} failed:\n{p.stderr[-3000:]}")
        return p.stdout

    def version(self) -> str:
        return subprocess.run([self.clang, "--version"], capture_output=True, text=True).stdout.splitlines()[0]

    def rel(self, path: str | None, cwd: Path) -> str | None:
        """`path` relative to the root, or None outside it (system headers, built-ins)."""
        if not path or path.startswith("<"):
            return None
        p = (cwd / path).resolve()
        try:
            return p.relative_to(self.root).as_posix()
        except ValueError:
            return None


class Unit:
    """One translation unit: a source file, its flags, and the directory they are relative to."""

    def __init__(self, file: str, flags: list[str], cwd: Path):
        self.file, self.flags, self.cwd = file, flags, cwd


C_SUFFIXES = (".c", ".cc", ".cpp", ".cxx", ".c++", ".C")
# compile-command flags that would write files beside the build's (dependency files) or make
# something other than an object nm reads (LTO bitcode); with an argument, or alone
DROP_WITH_ARG = ("-o", "-MF", "-MT", "-MQ")
DROP = ("-c", "-MD", "-MMD", "-MP", "-M", "-MM")


def units_from_compile_commands(path: Path) -> list[Unit]:
    out = []
    for e in json.loads(path.read_text()):
        if not e["file"].endswith(C_SUFFIXES):  # assembly (`arm/filter_neon.S`) has no AST
            continue
        argv = e.get("arguments") or shlex.split(e["command"])
        cwd = Path(e.get("directory", path.parent))
        flags, skip = [], False
        for a in argv[1:]:
            if skip:
                skip = False
                continue
            if a in DROP or a in DROP_WITH_ARG:
                skip = a in DROP_WITH_ARG
                continue
            if a.startswith(("-Wp,-M", "-flto", "-MF", "-MT", "-MQ", "-fsanitize", "-fprofile", "-fcoverage")) \
                    or a.startswith("-o") and len(a) > 2 and not a.startswith("-objc"):
                continue
            if a == e["file"] or a.endswith(("/" + Path(e["file"]).name)) and Path(cwd / a).resolve() == \
                    Path(cwd / e["file"]).resolve():
                continue
            flags.append(a)
        out.append(Unit(e["file"], flags, cwd))
    return out


# -- the AST ------------------------------------------------------------------------------------


def annotate_locations(node, state=None) -> None:
    """clang's JSON writes a location's `file` and `line` only when they change from the
    previous location written, in document order. Walk in that order and give every location
    its full `_file` and `_line` (for a macro location, the expansion's)."""
    if state is None:
        state = {"file": None, "line": None}
    if isinstance(node, dict):
        is_loc = "offset" in node or "spellingLoc" in node or "expansionLoc" in node
        if is_loc and "spellingLoc" not in node:
            if "file" in node:
                state["file"] = node["file"]
            if "line" in node:
                state["line"] = node["line"]
            node["_file"], node["_line"] = state["file"], state["line"]
            return
        for v in node.values():
            annotate_locations(v, state)
        if is_loc and "expansionLoc" in node:
            node["_file"], node["_line"] = node["expansionLoc"].get("_file"), node["expansionLoc"].get("_line")
    elif isinstance(node, list):
        for v in node:
            annotate_locations(v, state)


def _strip(n):
    """The expression under casts, parentheses and `*`/`&`: what a callee expression names."""
    while n.get("kind") in ("ImplicitCastExpr", "ParenExpr", "UnaryOperator", "CStyleCastExpr") and n.get("inner"):
        n = n["inner"][0]
    return n


def _callee(node) -> tuple[str, str] | None:
    """('direct', name) or ('indirect', how) for the callee expression of a CallExpr."""
    node = _strip(node)
    if node.get("kind") == "DeclRefExpr":
        ref = node.get("referencedDecl", {})
        if ref.get("kind") == "FunctionDecl":
            return ("direct", ref["name"])
        return ("indirect", "*" + ref.get("name", ""))
    if node.get("kind") == "MemberExpr":
        return ("indirect", ("->" if node.get("isArrow") else ".") + node.get("name", ""))
    return ("indirect", "*")


def _uses(body) -> tuple[set[str], set[str], set[str]]:
    calls, indirect, refs = set(), set(), set()
    callees = set()

    def walk(n):
        if isinstance(n, dict):
            if n.get("kind") == "CallExpr" and n.get("inner"):
                c = _callee(n["inner"][0])
                if c:
                    (calls if c[0] == "direct" else indirect).add(c[1])
                callees.add(id(_strip(n["inner"][0])))
            if n.get("kind") == "DeclRefExpr" and n.get("referencedDecl", {}).get("kind") == "FunctionDecl" \
                    and id(n) not in callees:
                refs.add(n["referencedDecl"]["name"])
            for v in n.get("inner", ()):
                walk(v)

    walk(body)
    return calls, indirect, refs


def _loc(cl: Clang, node: dict, cwd: Path) -> tuple[str | None, int | None, int | None]:
    loc = node.get("loc", {})
    end = node.get("range", {}).get("end", {})
    begin = node.get("range", {}).get("begin", {})
    f = cl.rel(loc.get("_file"), cwd)
    return f, begin.get("_line") or loc.get("_line"), end.get("_line")


def read_unit(cl: Clang, u: Unit, surface: dict) -> set[str]:
    """Adds the unit's declarations to `surface`; returns the record types it defines."""
    seen: set[str] = set()
    ast = json.loads(cl.run(["-Xclang", "-ast-dump=json", "-fsyntax-only", "-w", *u.flags, u.file], u.cwd))
    annotate_locations(ast)
    records_by_id: dict[str, dict] = {}
    statics: set[str] = set()  # names this unit gives internal linkage (a later `void f() {}` stays static)
    for d in _file_scope_decls(ast):
        if d.get("isImplicit"):
            continue
        f, a, b = _loc(cl, d, u.cwd)
        if f is None:
            continue
        kind, name = d.get("kind"), d.get("name")
        where = f"{f}:{a}" + (f"-{b}" if b and b != a else "")
        if kind in ("FunctionDecl", "VarDecl") and name and d.get("storageClass") == "static":
            statics.add(name)
        # a static is its file's own: two files' `static void helper()` are two functions, and
        # neither makes another file's exported `helper` static
        key = f"{f}:{name}" if name in statics else name
        if kind == "FunctionDecl" and name:
            body = next((x for x in d.get("inner", []) if x.get("kind") == "CompoundStmt"), None)
            params = [{"name": p.get("name", ""), "type": p["type"]["qualType"]}
                      for p in d.get("inner", []) if p.get("kind") == "ParmVarDecl"]
            qual = d["type"]["qualType"]
            e = surface["functions"].setdefault(key, {"name": name})
            e.setdefault("returns", _returns(qual))
            e.setdefault("parameters", params)
            if params and not any(p["name"] for p in e["parameters"]):
                e["parameters"] = params
            sp = _params_span(qual)
            e["variadic"] = sp is not None and qual[sp[0]: sp[1] + 1].replace(" ", "").endswith("...)")
            e["static"] = name in statics
            if body is not None:
                e["defined"] = where
                e["_key"], e["_unit_statics"] = key, (f, statics)
                calls, indirect, refs = _uses(body)
                e["calls"], e["indirect_calls"], e["refs"] = sorted(calls), sorted(indirect), sorted(refs)
            else:
                e.setdefault("declared", [])
                if where not in e["declared"]:
                    e["declared"].append(where)
        elif kind == "VarDecl" and name:
            e = surface["data"].setdefault(key, {"name": name})
            e["type"] = d["type"]["qualType"]
            e["static"] = name in statics
            if d.get("storageClass") == "extern" and not d.get("init"):
                e.setdefault("declared", [])
                if where not in e["declared"]:
                    e["declared"].append(where)
            else:
                e["defined"] = where
        elif kind == "RecordDecl" and d.get("completeDefinition"):
            rec = {"kind": d.get("tagUsed", "struct"), "defined": where,
                   "fields": [{"name": x.get("name", ""), "type": x["type"]["qualType"],
                               **({"bitfield": True} if x.get("isBitfield") else {})}
                              for x in d.get("inner", []) if x.get("kind") == "FieldDecl"]}
            records_by_id[d["id"]] = rec
            if name:
                surface["types"].setdefault(f"{rec['kind']} {name}", {"name": f"{rec['kind']} {name}", **rec})
                seen.add(f"{rec['kind']} {name}")
        elif kind == "TypedefDecl" and name:
            under = d["type"]["qualType"]
            e = {"name": name, "kind": "typedef", "type": under, "defined": where}
            decl = _owned_record(d)
            if decl and decl in records_by_id:  # typedef struct { ... } name
                e.update(records_by_id[decl], kind=records_by_id[decl]["kind"], typedef=True)
                seen.add(name)
            surface["types"].setdefault(name, e)
        elif kind == "EnumDecl":
            consts = [x["name"] for x in d.get("inner", []) if x.get("kind") == "EnumConstantDecl"]
            key = f"enum {name}" if name else f"enum@{where}"
            surface["types"].setdefault(key, {"name": key, "kind": "enum", "defined": where, "constants": consts})
    return seen


def _file_scope_decls(ast: dict):
    """The translation unit's top-level declarations, with those inside `extern "C" { }`."""
    for d in ast.get("inner", []):
        if d.get("kind") == "LinkageSpecDecl":
            yield from _file_scope_decls(d)
        else:
            yield d


def _params_span(qual: str) -> tuple[int, int] | None:
    """Where the function's own parameter list is in its type as clang prints it: `int (int)`,
    and for a function returning a function pointer `void (*(int))(char)`, the `(int)`."""
    for i, ch in enumerate(qual):
        if ch == "(" and not qual[i + 1:].lstrip().startswith(("*", "^")):
            depth = 0
            for j in range(i, len(qual)):
                depth += {"(": 1, ")": -1}.get(qual[j], 0)
                if depth == 0:
                    return i, j
    return None


def _returns(qual: str) -> str:
    sp = _params_span(qual)
    return qual if sp is None else " ".join((qual[: sp[0]] + qual[sp[1] + 1:]).split())


def _declarator(type_: str, name: str) -> str:
    """`type name` in C syntax: `int a[4]`, `void (*fn)(int)`."""
    if not name:
        return type_
    m = re.search(r"\(\s*[*^]+(?:\s*(?:const|volatile|restrict|__restrict)\b\s*\**)*", type_)
    if m:
        head = type_[: m.end()].rstrip()
        return head + (" " if head[-1].isalnum() or head[-1] == "_" else "") + name + type_[m.end():]
    if "[" in type_:
        i = type_.index("[")
        return f"{type_[:i].rstrip()} {name}{type_[i:]}"
    return f"{type_} {name}"


def _owned_record(typedef: dict) -> str | None:
    def find(n):
        if isinstance(n, dict):
            if n.get("kind") == "RecordType" and "decl" in n:
                return n["decl"].get("id")
            for v in n.get("inner", ()):
                r = find(v)
                if r:
                    return r
        return None
    return find(typedef)


# -- macros, layouts, exports -------------------------------------------------------------------


def read_macros(cl: Clang, u: Unit, surface: dict) -> None:
    out = cl.run(["-E", "-dD", "-w", *u.flags, u.file], u.cwd)
    cur, at = None, 0  # the file and line the next output line comes from
    for line in out.splitlines():
        m = re.match(r'#\s*(\d+)\s+"([^"]*)"', line)
        if m:
            cur, at = cl.rel(m.group(2), u.cwd), int(m.group(1))
            continue
        at += 1
        m = re.match(r"#undef\s+([A-Za-z_]\w*)", line)
        if m and cur is not None and surface["macros"].get(m.group(1), {}).get("file") == cur:
            # a helper its file defines and takes back: kept (functions use it), never public
            surface["macros"][m.group(1)].setdefault("undef", f"{cur}:{at - 1}")
            continue
        m = re.match(r"#define\s+([A-Za-z_]\w*)(\(([^)]*)\))?\s?(.*)$", line)
        old = surface["macros"].get(m.group(1)) if m else None
        if m and cur is not None and (old is None or old.get("file") == cur and "undef" in old):
            # `at` can drift after a continued #define, which -E prints on one line: macro_lines
            # takes the #define of this name nearest to it, which is the active one (#ifdef
            # branches defining the same name are apart)
            e = {"name": m.group(1), "file": cur, "value": m.group(4).strip(), "_near": at - 1}
            if m.group(2) is not None:
                e["parameters"] = [p.strip() for p in m.group(3).split(",") if p.strip()]
            surface["macros"][m.group(1)] = e


def macro_lines(root: Path, surface: dict) -> None:
    cache: dict[str, list[str]] = {}
    for e in surface["macros"].values():
        lines = cache.setdefault(e["file"], (root / e["file"]).read_text(encoding="latin-1").splitlines())
        rx = re.compile(rf"^\s*#\s*define\s+{re.escape(e['name'])}\b")
        hits = [i for i, ln in enumerate(lines, 1) if rx.match(ln)]
        near = e.pop("_near", 0)
        if hits:
            a = min(hits, key=lambda h: (abs(h - near), h))
            b = a
            while lines[b - 1].rstrip().endswith("\\") and b < len(lines):
                b += 1
            e["defined"] = f"{e['file']}:{a}" + (f"-{b}" if b != a else "")
        e.pop("file", None)


def tested_macros(root: Path, headers: list[str]) -> list[str]:
    """Macros the headers test in #if, #ifdef, #ifndef or defined(), comments aside."""
    found = set()
    for h in headers:
        t = re.sub(r"/\*.*?\*/|//[^\n]*", lambda m: re.sub(r"[^\n]", " ", m.group(0)),
                   (root / h).read_text(encoding="latin-1"), flags=re.S)
        for line in re.findall(r"^\s*#\s*(?:el)?if(?:n?def)?\b(.*)$", t, flags=re.M):
            found |= set(re.findall(r"defined\s*\(?\s*([A-Za-z_]\w*)", line))
            found |= {w for w in re.findall(r"\b([A-Za-z_]\w*)\b", line) if w != "defined"}
    return sorted(found)


def include_guard(root: Path, header: str) -> str | None:
    m = re.search(r"^\s*#\s*ifndef\s+(\w+)\s*\n\s*#\s*define\s+\1\b", (root / header).read_text(encoding="latin-1"),
                  flags=re.M)
    return m.group(1) if m else None


def reserved(name: str) -> bool:
    """An identifier C reserves for the implementation: `__x`, `_X` (platform and compiler macros)."""
    return name.startswith("__") or bool(re.match(r"_[A-Z]", name))


def read_layouts(cl: Clang, u: Unit, names: list[str], surface: dict) -> None:
    """Sizes and offsets of the records `names` that unit `u` defines, from a probe that
    includes the unit's source and then asks for each one's size."""
    names = [n for n in names if "size" not in surface["types"][n] and surface["types"][n].get("fields")]
    if not names:
        return
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "afe_layout_probe.c"
        probe.write_text(f'#include "{(u.cwd / u.file).resolve().as_posix()}"\n'
                         + "".join(f"char afe_probe_{i}[sizeof({n})];\n" for i, n in enumerate(names)))
        out = cl.run(["-fsyntax-only", "-w", "-Xclang", "-fdump-record-layouts", *u.flags, str(probe)], u.cwd)
    for block in out.split("*** Dumping AST Record Layout")[1:]:
        lines = [ln for ln in block.splitlines() if "|" in ln]
        if not lines:
            continue
        # `struct X`; a typedef of an unnamed record as its typedef name (clang >= 15) or as
        # `struct (unnamed at FILE:LINE:COL)` (older clang)
        head = re.match(r"\s*\d+ \| (?:(struct|union) )?(.+?)\s*$", lines[0])
        if not head:
            continue
        kind, rec_name = head.group(1), head.group(2)
        target = None
        for key in (rec_name, f"{kind} {rec_name}" if kind else None):
            if key in names:
                target = surface["types"][key]
                break
        if target is None and kind:
            target = _match_unnamed(surface, names, kind, rec_name)
        if target is None or "size" in target:
            continue
        base = len(lines[0].split("|", 1)[1]) - len(lines[0].split("|", 1)[1].lstrip())
        by_name = {fd["name"]: fd for fd in target["fields"]}
        for ln in lines[1:]:
            m = re.match(r"\s*(\d+)(?::(\d+)-(\d+))? \|( +)(.*)$", ln)
            if m and len(m.group(4)) == base + 2:
                fname = m.group(5).rsplit(" ", 1)[-1]
                fd = by_name.get(fname)
                if fd is not None and "offset" not in fd:
                    fd["offset"] = int(m.group(1))
                    if m.group(2) is not None:
                        fd["bits"] = [int(m.group(2)), int(m.group(3))]
            s = re.search(r"\[sizeof=(\d+),.*?align=(\d+)", ln)
            if s:
                target["size"], target["align"] = int(s.group(1)), int(s.group(2))


def _match_unnamed(surface: dict, names: list[str], kind: str, rec_name: str) -> dict | None:
    """A typedef of an unnamed record, whose layout is headed `struct (unnamed at FILE:LINE:COL)`."""
    m = re.search(r"\(unnamed at (.+?):(\d+):\d+\)", rec_name)
    if not m:
        return None
    for n in names:
        t = surface["types"][n]
        f, _, rng = t["defined"].rpartition(":")
        if t.get("typedef") and t["kind"] == kind and m.group(1).endswith(f) and rng.split("-")[0] == m.group(2):
            return t
    return None


def exported(cl: Clang, units: list[Unit]) -> dict[str, str]:
    """name -> 'function' | 'data': the global symbols the library's objects define."""
    syms: dict[str, str] = {}
    with tempfile.TemporaryDirectory() as tmp:
        objs = []
        for i, u in enumerate(units):
            obj = Path(tmp) / f"{i}.o"
            cl.run(["-c", "-O0", "-w", *u.flags, "-fno-lto", u.file, "-o", str(obj)], u.cwd)
            objs.append(str(obj))
        out = subprocess.run([cl.nm, "-g", "--defined-only", *objs], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[1] in "TWiDRBCGSV":  # W, V: weak; i: an ifunc
            syms[parts[2]] = "function" if parts[1] in "TWi" else "data"
    return syms


# -- putting it together ------------------------------------------------------------------------


def signature(e: dict) -> str:
    params = ", ".join(_declarator(p["type"], p["name"]) for p in e.get("parameters", []))
    if e.get("variadic"):
        params += ", ..."
    ret = e.get("returns", "")
    m = re.search(r"\(\s*[*^]\s*\)", ret)  # returns a function pointer: the name goes inside
    if m:
        return f"{ret[: m.end() - 1]}{e['name']}({params or 'void'}){ret[m.end() - 1:]}"
    return f"{ret} {e['name']}({params or 'void'})"


def extract(cl: Clang, units: list[Unit], headers: list[str], private: list[str], flags: list[str],
            cwd: Path) -> dict:
    surface: dict = {"functions": {}, "data": {}, "types": {}, "macros": {}}
    for u in units:
        records = read_unit(cl, u, surface)
        read_macros(cl, u, surface)
        read_layouts(cl, u, sorted(records), surface)
    for h in headers + private:  # a header no unit includes still counts
        hu = Unit(str(cl.root / h), flags, units[0].cwd if units else cwd)
        read_unit(cl, hu, surface)
        read_macros(cl, hu, surface)
    macro_lines(cl.root, surface)
    syms = exported(cl, units)

    def public(where: str | list | None) -> bool:
        places = where if isinstance(where, list) else [where] if where else []
        return any(p.rsplit(":", 1)[0] in headers for p in places)

    functions = []
    for name, e in sorted(surface["functions"].items()):
        e["signature"] = signature(e)
        e["public"] = public(e.get("declared")) or public(e.get("defined"))
        e["exported"] = not e["static"] and syms.get(e["name"]) == "function"
        functions.append(e)
    data = []
    for name, e in sorted(surface["data"].items()):
        e["public"] = public(e.get("declared")) or public(e.get("defined"))
        e["exported"] = not e["static"] and syms.get(e["name"]) == "data"
        data.append(e)
    types = []
    for name, t in sorted(surface["types"].items()):
        t["public"] = public(t.get("defined"))
        types.append(t)
    guards = {g for h in headers + private if (g := include_guard(cl.root, h))}
    macros = []
    for name, m in sorted(surface["macros"].items()):
        m["public"] = public(m.get("defined")) and "undef" not in m
        if name in guards:
            m["include_guard"] = True
        macros.append(m)
    defined = {m["name"] for m in macros}
    # a call names a static of the caller's own file if there is one (`static helper` in a.c and
    # in b.c are two functions), else the external function.
    # Known limitation: a `static inline` helper defined in an included header (keyed as
    # `priv.h:helper`) is looked up here as `{here}:helper` (the caller's file) and missed;
    # fix by storing `statics: dict[str, str]` (`name -> f"{f}:{name}"`) and setting `_key`
    # unconditionally on `setdefault`.
    called_by: dict[str, set[str]] = {}
    for f in functions:
        here, statics = f.pop("_unit_statics", (None, set()))
        for c in f.get("calls", []):
            target = f"{here}:{c}" if c in statics else c
            called_by.setdefault(target, set()).add(f["name"])
    for f in functions:
        f["called_by"] = sorted(called_by.get(f.pop("_key", f["name"]), set()))
    return {
        "generator": "extract_surface.py",
        "clang": cl.version(),
        "headers": headers,
        "private_headers": private,
        "units": sorted(cl.rel(u.file, u.cwd) or u.file for u in units),
        "functions": functions,
        "data": data,
        "types": types,
        "macros": macros,
        "tested": [m for m in tested_macros(cl.root, headers) if m not in defined],
    }


# -- comparing with a curated surface -----------------------------------------------------------


def _norm_sig(s: str) -> str:
    s = re.sub(r"\b[A-Z_]+_API\s*\(\s*(\w+)\s*\)", r"\1", s)  # BZ_API(name)
    s = re.sub(r"\bBZ_EXTERN\b", "", s)
    s = re.sub(r"\(\s*void\s*\)", "()", s)
    return re.sub(r"\s+", "", s)


def compare(got: dict, curated: dict, ignore: set[str] = frozenset()) -> list[str]:
    diffs = []
    gf = {f["name"]: f for f in got["functions"] if f["public"] or f["exported"]}
    cf = {f["name"]: f for f in curated.get("functions", []) if isinstance(f, dict) and "name" in f}
    for n in sorted(set(cf) - set(gf)):
        diffs.append(f"functions: {n}: curated, but neither public nor exported in the source")
    for n in sorted(set(gf) - set(cf)):
        diffs.append(f"functions: {n}: {'public' if gf[n]['public'] else 'exported'} in the source, not curated")
    for n in sorted(set(cf) & set(gf)):
        c, g = cf[n], gf[n]
        if "public" in c and c["public"] != g["public"]:
            diffs.append(f"functions: {n}: curated public={c['public']}, source public={g['public']}")
        if c.get("signature") and _norm_sig(c["signature"]) != _norm_sig(g["signature"]):
            diffs.append(f"functions: {n}: signature: curated `{c['signature']}`, source `{g['signature']}`")
    gd = {d["name"] for d in got["data"] if d["exported"] or d["public"]}
    cd = {d["name"] for d in curated.get("data", []) if isinstance(d, dict)}
    diffs += [f"data: {n}: curated, not exported" for n in sorted(cd - gd)]
    diffs += [f"data: {n}: exported, not curated" for n in sorted(gd - cd)]
    gt = {t["name"] for t in got["types"] if t["public"]}
    ct = {t["name"] for t in curated.get("types", []) if isinstance(t, dict)}
    diffs += [f"types: {n}: curated, not a public type in the source" for n in sorted(ct - gt)]
    diffs += [f"types: {n}: a public type in the source, not curated" for n in sorted(gt - ct)]
    gm = {m["name"] for m in got["macros"] if m["public"] and not m.get("include_guard")} | set(got["tested"])
    gm = {n for n in gm if not reserved(n)}  # platform and compiler macros: not the library's
    cm = {m["name"] for m in curated.get("macros", []) if isinstance(m, dict)}
    diffs += [f"macros: {n}: curated, not defined or tested by a public header" for n in sorted(cm - gm)]
    diffs += [f"macros: {n}: defined or tested by a public header, not curated" for n in sorted(gm - cm)]
    return [d for d in diffs if d.split(": ", 2)[1] not in ignore]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default="upstream", help="the library's source root (locations are relative to it)")
    ap.add_argument("--header", action="append", default=[], help="a public header, relative to --root")
    ap.add_argument("--private-header", action="append", default=[], help="an internal header, relative to --root")
    ap.add_argument("--source", action="append", default=[], help="a library source, relative to --root")
    ap.add_argument("--compile-commands", help="compile_commands.json: its units instead of --source")
    ap.add_argument("--cflags", default=None, help="flags for --source units (default: -I ROOT)")
    ap.add_argument("--clang", default=os.environ.get("CLANG", "clang"))
    ap.add_argument("--nm", default=os.environ.get("NM", "nm"))
    ap.add_argument("--out", help="write the JSON here (default: stdout)")
    ap.add_argument("--compare", help="a curated surface-area.json to compare with; exit 1 on differences")
    ap.add_argument("--ignore", action="append", default=[], help="a name --compare leaves out (repeatable)")
    a = ap.parse_args()
    root = Path(a.root).resolve()
    for tool in (a.clang, a.nm):
        if not shutil.which(tool):
            sys.exit(f"extract_surface: needs {tool} on PATH")
    cl = Clang(a.clang, a.nm, root)
    cwd = Path.cwd()
    flags = shlex.split(a.cflags) if a.cflags is not None else ["-I", str(root)]
    if a.compile_commands:
        units = units_from_compile_commands(Path(a.compile_commands))
        flags = units[0].flags if units and a.cflags is None else flags
    else:
        units = [Unit(str(root / s), flags, cwd) for s in a.source]
    if not units:
        sys.exit("extract_surface: no translation units (--source or --compile-commands)")
    got = extract(cl, units, a.header, a.private_header, flags, cwd)
    # clang spells an anonymous record's type with its absolute path: keep it relative to --root
    text = json.dumps(got, indent=2).replace(f" at {root}/", " at ") + "\n"
    if a.out:
        Path(a.out).write_text(text)
    elif not a.compare:
        sys.stdout.write(text)
    if a.compare:
        diffs = compare(got, json.loads(Path(a.compare).read_text()), set(a.ignore))
        for d in diffs:
            print(f"  - {d}")
        print(f"extract_surface: {len(diffs)} difference(s) from {a.compare}" if diffs else
              f"extract_surface: matches {a.compare}: {sum(1 for f in got['functions'] if f['public'] or f['exported'])}"
              f" functions, {len(got['data'])} data, {sum(1 for t in got['types'] if t['public'])} public types, "
              f"{sum(1 for m in got['macros'] if m['public'])} public macros")
        return 1 if diffs else 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
