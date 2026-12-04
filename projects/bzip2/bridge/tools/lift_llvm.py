#!/usr/bin/env python3
"""Lift C functions to Lean through Clang's LLVM IR (WS6, Option B: a focused lifter).

    python3 bridge/tools/lift_llvm.py FILE.c FUNC [FUNC...] --module NAME [--check]

Run from projects/bzip2, in the project's image (clang and opt 14). It compiles
upstream/FILE.c with

    clang -O0 -Xclang -disable-O0-optnone -emit-llvm -S
    opt -passes=mem2reg,instnamer,simplifycfg

and writes bridge/Bzip2/Bridge/Lifted/NAME.lean: for each FUNC, one Lean function per basic
block, in a `mutual` block, against the semantics in Bzip2.Bridge.Semantics. A block's
parameters are the fuel, its phi values, and the values live into it; a branch is a call of
the target block with the values its phis take on that edge. The file's header records the
source's SHA-256 and the compiler version; with --check, the file is regenerated and compared,
and the check fails if the source, the compiler or the lifter changed its output.

The IR subset: integer types (`i1` as `Bool`), typed pointers (LLVM 14) to integer types,
phi, icmp, add/sub/mul/shl with nsw/nuw, lshr, ashr, and/or/xor, sext/zext/trunc, select,
single-index `getelementptr inbounds`, load, store, br, ret. Anything else stops the lift
with the offending line; the lifter never guesses a meaning.
"""

from __future__ import annotations

import hashlib
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
OUT_DIR = PROJECT / "bridge/Bzip2/Bridge/Lifted"
KEYWORDS = {"fun", "let", "if", "then", "else", "do", "match", "with", "def", "end", "in", "at",
            "by", "have", "show", "from", "open", "where", "instance", "structure", "pure", "fuel"}


class LiftError(Exception):
    pass


@dataclass
class Instr:
    dest: str | None  # SSA name without %, or None
    op: str
    text: str  # the IR line
    args: list[str] = field(default_factory=list)  # operands as IR tokens (%x or constants)
    ty: str = ""  # result or operand type
    extra: dict = field(default_factory=dict)


@dataclass
class Block:
    name: str
    phis: list[Instr] = field(default_factory=list)
    body: list[Instr] = field(default_factory=list)
    term: Instr | None = None


@dataclass
class Func:
    name: str
    ret: str
    params: list[tuple[str, str]]  # (name, type)
    blocks: list[Block]
    ir: str


def sh(*cmd: str) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        raise LiftError(f"{' '.join(cmd)}: {p.stderr.strip()}")
    return p.stdout


def tool(name: str) -> str:
    """`name` on the PATH, else LLVM 14's (the image installs opt only there)."""
    found = shutil.which(name) or shutil.which(f"/usr/lib/llvm-14/bin/{name}")
    if not found:
        raise LiftError(f"no {name}: run this in the project's image")
    return found


def compile_ir(src: Path, build: Path) -> str:
    build.mkdir(parents=True, exist_ok=True)
    raw, clean = build / (src.stem + ".ll"), build / (src.stem + ".clean.ll")
    sh(tool("clang"), "-O0", "-Xclang", "-disable-O0-optnone", "-emit-llvm", "-S", str(src), "-o", str(raw))
    sh(tool("opt"), "-passes=mem2reg,instnamer,simplifycfg", "-S", str(raw), "-o", str(clean))
    return clean.read_text()


def strip_meta(line: str) -> str:
    line = re.sub(r",\s*!\S+\s+!\d+", "", line)
    line = re.sub(r",\s*align \d+", "", line)
    return line.split(";")[0].rstrip()


def parse_func(ir: str, name: str) -> Func:
    m = re.search(rf"^define [^@]*?(\S+) @{re.escape(name)}\((.*?)\)[^{{]*\{{\n(.*?)^\}}", ir, re.M | re.S)
    if not m:
        raise LiftError(f"no definition of @{name} in the IR")
    ret, params_text, body = m.group(1), m.group(2), m.group(3)
    params = []
    for p in filter(None, (x.strip() for x in params_text.split(","))):
        toks = p.split()
        params.append((toks[-1].lstrip("%"), toks[0]))
    blocks: list[Block] = []
    for raw in body.splitlines():
        line = strip_meta(raw)
        if not line.strip():
            continue
        lab = re.match(r"^([\w.]+):", line)
        if lab:
            blocks.append(Block(lab.group(1)))
            continue
        if not blocks:
            raise LiftError(f"instruction before the first label: {raw.strip()}")
        ins = parse_instr(line.strip())
        b = blocks[-1]
        if ins.op == "phi":
            b.phis.append(ins)
        elif ins.op in ("br", "ret"):
            b.term = ins
        else:
            b.body.append(ins)
    return Func(name, ret, params, blocks, m.group(0))


def parse_instr(line: str) -> Instr:
    dest = None
    m = re.match(r"^%([\w.]+) = (.*)$", line)
    rest = line
    if m:
        dest, rest = m.group(1), m.group(2)
    op = rest.split()[0]
    if op == "phi":
        ty = rest.split()[1]
        inc = re.findall(r"\[\s*([^,\]]+),\s*%([\w.]+)\s*\]", rest)
        return Instr(dest, op, line, ty=ty, extra={"incoming": [(v.strip(), b) for v, b in inc]})
    if op == "icmp":
        mm = re.match(r"icmp (\w+) (\S+) (\S+), (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported icmp: {line}")
        return Instr(dest, op, line, [mm.group(3), mm.group(4)], mm.group(2), {"pred": mm.group(1)})
    if op in ("add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor"):
        mm = re.match(rf"{op}((?: (?:nsw|nuw|exact))*) (\S+) (\S+), (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported {op}: {line}")
        flags = mm.group(1).split()
        if "exact" in flags:
            raise LiftError(f"`exact` is not modelled: {line}")
        return Instr(dest, op, line, [mm.group(3), mm.group(4)], mm.group(2),
                     {"nsw": "nsw" in flags, "nuw": "nuw" in flags})
    if op in ("sext", "zext", "trunc"):
        mm = re.match(rf"{op} (\S+) (\S+) to (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported {op}: {line}")
        return Instr(dest, op, line, [mm.group(2)], mm.group(3), {"from": mm.group(1)})
    if op == "select":
        mm = re.match(r"select i1 (\S+), (\S+) (\S+), \S+ (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported select: {line}")
        return Instr(dest, op, line, [mm.group(1), mm.group(3), mm.group(4)], mm.group(2))
    if op == "getelementptr":
        mm = re.match(r"getelementptr inbounds (i\d+), \1\* (\S+), i64 (\S+)$", rest)
        if not mm:
            raise LiftError(f"only single-index `getelementptr inbounds iN, iN* p, i64 k` is modelled: {line}")
        return Instr(dest, op, line, [mm.group(2), mm.group(3)], mm.group(1))
    if op == "load":
        mm = re.match(r"load (i\d+), \1\* (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported load: {line}")
        return Instr(dest, op, line, [mm.group(2)], mm.group(1))
    if op == "store":
        mm = re.match(r"store (i\d+) (\S+), \1\* (\S+)$", rest)
        if not mm:
            raise LiftError(f"unsupported store: {line}")
        return Instr(None, op, line, [mm.group(2), mm.group(3)], mm.group(1))
    if op == "br":
        mm = re.match(r"br label %([\w.]+)$", rest)
        if mm:
            return Instr(None, op, line, extra={"targets": [mm.group(1)]})
        mm = re.match(r"br i1 (\S+), label %([\w.]+), label %([\w.]+)$", rest)
        if mm:
            return Instr(None, op, line, [mm.group(1)], extra={"targets": [mm.group(2), mm.group(3)]})
        raise LiftError(f"unsupported br: {line}")
    if op == "ret":
        mm = re.match(r"ret (\S+)(?: (\S+))?$", rest)
        if not mm:
            raise LiftError(f"unsupported ret: {line}")
        return Instr(None, op, line, [mm.group(2)] if mm.group(2) else [], mm.group(1))
    raise LiftError(f"instruction not in the modelled subset: {line}")


def is_val(tok: str) -> bool:
    return tok.startswith("%")


def uses(ins: Instr) -> list[str]:
    return [a[1:] for a in ins.args if is_val(a)]


def liveness(f: Func) -> dict[str, list[str]]:
    """Values live into each block, other than its phis, in definition order."""
    order = [p for p, _ in f.params]
    for b in f.blocks:
        order += [i.dest for i in b.phis + b.body if i.dest]
    index = {v: k for k, v in enumerate(order)}
    by = {b.name: b for b in f.blocks}
    gen, kill = {}, {}
    for b in f.blocks:
        defined = {i.dest for i in b.phis if i.dest}
        g: set[str] = set()
        for ins in b.body + ([b.term] if b.term else []):
            g |= {u for u in uses(ins) if u not in defined}
            if ins.dest:
                defined.add(ins.dest)
        gen[b.name], kill[b.name] = g, defined
    live_in = {b.name: set() for b in f.blocks}
    changed = True
    while changed:
        changed = False
        for b in reversed(f.blocks):
            out: set[str] = set()
            for t in (b.term.extra.get("targets", []) if b.term else []):
                s = by[t]
                out |= live_in[t] - {p.dest for p in s.phis}
                for p in s.phis:
                    for v, pred in p.extra["incoming"]:
                        if pred == b.name and is_val(v):
                            out.add(v[1:])
            new = gen[b.name] | (out - kill[b.name])
            if new != live_in[b.name]:
                live_in[b.name], changed = new, True
    return {k: sorted(v, key=lambda x: index.get(x, 1 << 30)) for k, v in live_in.items()}


def ident(name: str) -> str:
    s = re.sub(r"[^\w]", "_", name)
    if not s[0].isalpha() or s in KEYWORDS:
        s = "x" + s if s[0] == "_" else "x_" + s
    return s


def lean_ty(ty: str) -> str:
    if ty == "i1":
        return "Bool"
    if re.fullmatch(r"i\d+", ty):
        return f"BitVec {ty[1:]}"
    if re.fullmatch(r"i\d+\*", ty):
        return "Ptr"
    if ty == "void":
        return "Unit"
    raise LiftError(f"type not modelled: {ty}")


def operand(tok: str, ty: str) -> str:
    if is_val(tok):
        return ident(tok[1:])
    if ty == "i1":
        if tok in ("true", "false"):
            return tok
        raise LiftError(f"i1 constant {tok}")
    if re.fullmatch(r"-?\d+", tok) and re.fullmatch(r"i\d+", ty):
        w = ty[1:]
        return f"({tok} : BitVec {w})" if not tok.startswith("-") else f"(BitVec.ofInt {w} ({tok}))"
    raise LiftError(f"operand not modelled: {ty} {tok}")


def width(ty: str) -> str:
    return ty[1:]


def expr(ins: Instr, env_ty: dict[str, str]) -> tuple[bool, str]:
    """(monadic?, Lean expression) for a non-phi, non-terminator instruction."""
    op, ty = ins.op, ins.ty
    if op == "icmp":
        a, b = (operand(x, ty) for x in ins.args)
        pred = ins.extra["pred"]
        table = {"eq": f"{a} == {b}", "ne": f"{a} != {b}", "slt": f"BitVec.slt {a} {b}",
                 "sle": f"BitVec.sle {a} {b}", "sgt": f"BitVec.slt {b} {a}", "sge": f"BitVec.sle {b} {a}",
                 "ult": f"BitVec.ult {a} {b}", "ule": f"BitVec.ule {a} {b}", "ugt": f"BitVec.ult {b} {a}",
                 "uge": f"BitVec.ule {b} {a}"}
        if pred not in table:
            raise LiftError(f"icmp predicate {pred}")
        return False, table[pred]
    if op in ("add", "sub", "mul", "shl"):
        a, b = (operand(x, ty) for x in ins.args)
        return True, f"{op} {str(ins.extra['nsw']).lower()} {str(ins.extra['nuw']).lower()} {a} {b}"
    if op in ("lshr", "ashr"):
        a, b = (operand(x, ty) for x in ins.args)
        return True, f"{op} {a} {b}"
    if op in ("and", "or", "xor"):
        a, b = (operand(x, ty) for x in ins.args)
        if ty == "i1":
            return False, {"and": f"({a} && {b})", "or": f"({a} || {b})", "xor": f"(xor {a} {b})"}[op]
        return False, {"and": f"({a} &&& {b})", "or": f"({a} ||| {b})", "xor": f"({a} ^^^ {b})"}[op]
    if op in ("sext", "zext", "trunc"):
        src = ins.extra["from"]
        a = operand(ins.args[0], src)
        if src == "i1":
            if op != "zext":
                raise LiftError(f"{op} of i1: {ins.text}")
            return False, f"(if {a} then 1 else 0 : BitVec {width(ty)})"
        if ty == "i1":
            raise LiftError(f"{op} to i1: {ins.text}")
        fn = {"sext": "signExtend", "zext": "setWidth", "trunc": "setWidth"}[op]
        return False, f"{a}.{fn} {width(ty)}"
    if op == "select":
        c = operand(ins.args[0], "i1")
        a, b = operand(ins.args[1], ty), operand(ins.args[2], ty)
        return False, f"(if {c} then {a} else {b})"
    if op == "getelementptr":
        return True, f"gep {width(ty)} {operand(ins.args[0], ty + '*')} {operand(ins.args[1], 'i64')}"
    if op == "load":
        return True, f"load {width(ty)} {operand(ins.args[0], ty + '*')}"
    if op == "store":
        return True, f"store {operand(ins.args[0], ty)} {operand(ins.args[1], ty + '*')}"
    raise LiftError(f"not modelled: {ins.text}")


def result_ty(ins: Instr) -> str:
    if ins.op == "icmp":
        return "i1"
    if ins.op == "getelementptr":
        return ins.ty + "*"
    return ins.ty


def emit_func(f: Func) -> str:
    live = liveness(f)
    env_ty = {p: t for p, t in f.params}
    for b in f.blocks:
        for i in b.phis + b.body:
            if i.dest:
                env_ty[i.dest] = i.ty if i.op == "phi" else result_ty(i)
    by = {b.name: b for b in f.blocks}
    params_of = {b.name: [p.dest for p in b.phis] + live[b.name] for b in f.blocks}
    ret = lean_ty(f.ret)
    out = [f"namespace {f.name}", "", "mutual"]
    for b in f.blocks:
        ps = [f"({ident(v)} : {lean_ty(env_ty[v])})" for v in params_of[b.name]]
        out.append(f"/-- Block `{b.name}` of `{f.name}`. -/")
        out += wrap(f"def {ident(b.name)}", ["(fuel : Nat)"] + ps, f": M {paren(ret)} :=")
        out.append("  match fuel with")
        out.append("  | 0 => throw .fuel")
        out.append(f"  | {'_' if b.term and b.term.op == 'ret' else 'fuel'} + 1 => do")
        for ins in b.body:
            monadic, e = expr(ins, env_ty)
            if ins.dest:
                out.append(f"    let {ident(ins.dest)} {'←' if monadic else ':='} {e}")
            else:
                out.append(f"    {e}")
        t = b.term
        if t is None:
            raise LiftError(f"block {b.name} has no terminator")
        if t.op == "ret":
            out.append(f"    pure {operand(t.args[0], t.ty) if t.args else '()'}")
        else:
            calls = []
            for tgt in t.extra["targets"]:
                s = by[tgt]
                args = []
                for p in s.phis:
                    inc = [v for v, pred in p.extra["incoming"] if pred == b.name]
                    if len(inc) != 1:
                        raise LiftError(f"phi {p.dest} has {len(inc)} values from {b.name}")
                    args.append(operand(inc[0], p.ty))
                args += [ident(v) for v in live[tgt]]
                calls.append([f"{ident(tgt)} fuel"] + args)
            if len(calls) == 1:
                out += wrap("   ", calls[0], "")
            else:
                out += wrap(f"    if {operand(t.args[0], 'i1')} then", calls[0], "")
                out += wrap("    else", calls[1], "")
    out.append("end")
    out.append("")
    out.append(f"end {f.name}")
    out.append("")
    entry = f.blocks[0]
    ps = [f"({ident(p)} : {lean_ty(t)})" for p, t in f.params]
    out.append(f"/-- `{f.name}`, lifted: the entry block, given `fuel` block steps. -/")
    out += wrap(f"def {f.name}", ["(fuel : Nat)"] + ps, f": M {paren(ret)} :=")
    out += wrap(f"  {f.name}.{ident(entry.name)}", ["fuel"] + [ident(v) for v in params_of[entry.name]], "")
    return "\n".join(out)


def paren(t: str) -> str:
    return f"({t})" if " " in t else t


def wrap(head: str, items: list[str], tail: str, limit: int = 100) -> list[str]:
    """`head item item ... tail`, broken before an item where a line would pass `limit`; the
    continuation lines are indented four columns more than `head`."""
    indent = " " * (len(head) - len(head.lstrip()) + 4)
    lines, cur = [], head
    for it in items + ([tail] if tail else []):
        if len(cur) + 1 + len(it) > limit and cur.strip() != head.strip():
            lines.append(cur)
            cur = indent + it
        else:
            cur += " " + it
    lines.append(cur)
    return lines


def generate(src_name: str, funcs: list[str], module: str) -> str:
    src = PROJECT / "upstream" / src_name
    ir = compile_ir(src, PROJECT / "bridge/build")
    clang = sh(tool("clang"), "--version").splitlines()[0].strip()
    digest = hashlib.sha256(src.read_bytes()).hexdigest()
    parsed = [parse_func(ir, f) for f in funcs]
    head = [
        "import Bzip2.Bridge.Semantics",
        "",
        "/-!",
        f"# Lifted from `upstream/{src_name}`: {', '.join(f'`{f}`' for f in funcs)}",
        "",
        "Generated by `bridge/tools/lift_llvm.py`; do not edit. Regenerate with",
        f"`python3 bridge/tools/lift_llvm.py {src_name} {' '.join(funcs)} --module {module}`, and check",
        "with `--check`.",
        "",
        f"* source: `upstream/{src_name}`, SHA-256 `{digest}`",
        f"* compiler: {clang}",
        "* pipeline: `clang -O0 -Xclang -disable-O0-optnone -emit-llvm`, then",
        "  `opt -passes=mem2reg,instnamer,simplifycfg`",
        "",
        "The IR each function is lifted from:",
        "",
    ]
    for p in parsed:
        head += ["```llvm"] + [ln.rstrip() for ln in p.ir.strip().splitlines()] + ["```", ""]
    head += ["-/", "", f"namespace Bzip2.Bridge.Lifted.{module}", "", "open Bzip2.Bridge", ""]
    body = "\n\n".join(emit_func(p) for p in parsed)
    return "\n".join(head) + body + f"\n\nend Bzip2.Bridge.Lifted.{module}\n"


def main() -> int:
    args = sys.argv[1:]
    if len(args) < 3 or "--module" not in args:
        print(__doc__)
        return 2
    i = args.index("--module")
    module = args[i + 1]
    check = "--check" in args
    rest = [a for k, a in enumerate(args) if a != "--check" and k not in (i, i + 1)]
    src_name, funcs = rest[0], rest[1:]
    try:
        text = generate(src_name, funcs, module)
    except LiftError as e:
        print(f"lift_llvm: {e}")
        return 1
    out = OUT_DIR / f"{module}.lean"
    if check:
        if not out.exists() or out.read_text() != text:
            print(f"lift_llvm: {out.relative_to(PROJECT)} is not what the lifter generates now "
                  "(the source, the compiler or the lifter changed): regenerate it")
            return 1
        print(f"lift_llvm: {out.relative_to(PROJECT)}: ok")
        return 0
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out.write_text(text)
    print(f"lift_llvm: wrote {out.relative_to(PROJECT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
