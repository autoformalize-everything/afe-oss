#!/usr/bin/env python3
"""Import bzip2's C functions into Lean-MLIR: clang's LLVM IR to an SLLVM control-flow graph.

    python3 tools/import_c.py FUNC... | --all          write fn/<f>/Program.lean and fn/<f>/ir.ll
    python3 tools/import_c.py --check FUNC... | --all  regenerate and compare; exit 1 on a difference

Run from anywhere, in the track's image (afe-bzip2-leanmlir:dev), which has the pinned clang-19 and
opt-19. For each function, named as in trial/targets.tsv, it compiles the function's source file
from upstream/ with

    clang-19 -O0 -Xclang -disable-O0-optnone -emit-llvm -S
    opt-19 -passes=mem2reg,instnamer,simplifycfg

(the pipeline of round 0 and of the bridge track) and translates the function's IR to a
`Bzip2LeanMLIR.CFG.Fn` (see Bzip2LeanMLIR/CFG.lean): slots for the values that cross nodes, and
nodes that are straight-line SLLVM `Com`s, calls, or the return. Every IR instruction becomes
SLLVM operations:

* integer arithmetic, `icmp`, `select`, casts: the LLVM operation with its flags (`nsw`, `nuw`,
  `exact`, `disjoint`, `nneg`);
* `getelementptr`: the byte offset (constant indices folded with the x86-64 data layout, a
  variable index sign-extended to i64 and multiplied by its element size) and `ptr.add`;
  `inbounds` is dropped (SLLVM has none: an out-of-bounds access is UB at the load or store);
* `load`/`store` of integers: `load w`/`store w`; of pointers: `load 64` + `intToPtr` and
  `ptrToInt` + `store 64` (patch 0004's encoding); `alloca`: `alloca` of the type's bits;
* pointer `icmp`/`select`: `icmpPtr`/`selectPtr`; `ptrtoint`/`inttoptr`: patch 0004's casts;
* `br`, `switch`: the next node's index computed with `icmp eq` and `select`; each successor's
  phis written to their slots, under the same conditions (so a slot keeps its value on the
  other edges); a phi's `undef` incoming value leaves the slot unchanged;
* `ret`: the value to the return slot, then the `ret` node; `unreachable`: node index -1 (UB);
* calls: a `call` node (by name) or a `callPtr` node (function pointer), through the `Env`;
  `llvm.memset` with constant length and value becomes byte stores; floating-point
  instructions (only in verbosity output) become calls of `fp.<op>.<types>` with floats as
  32- or 64-bit integers, so their meaning is a parameter;
* globals (tables, string constants, function addresses) are slots set from `Env.global`; a
  file-local global is named `<file>:<name>`.

Anything else stops the import with the offending line: the importer never guesses. The output
records the source's SHA-256, the compiler versions and this file's SHA-256; `--check` fails if
any of them, or the output, changed.
"""

from __future__ import annotations

import argparse
import csv
import difflib
import hashlib
import os
import re
import struct
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

TRACK = Path(__file__).resolve().parents[1]          # projects/bzip2/leanmlir
PROJECT = TRACK.parent                               # projects/bzip2
UPSTREAM = PROJECT / "upstream"
TARGETS = PROJECT / "trial" / "targets.tsv"
FN_DIR = TRACK / "fn"
CLANG, OPT = "clang-19", "opt-19"
CLANG_FLAGS = ["-O0", "-Xclang", "-disable-O0-optnone", "-emit-llvm", "-S"]
OPT_PASSES = "mem2reg,instnamer,simplifycfg"
# A code node holds at most this many IR instructions; a longer block is cut into several nodes
# (values crossing a cut go through slots). Lean elaborates a `Com` in time quadratic in its
# length: sendMTFValues has a block of 700 instructions.
MAX_NODE = 48


class ImportError_(Exception):
    pass


def fail(msg: str):
    raise ImportError_(msg)


# ---------------------------------------------------------------------------------------------
# Types and the x86-64 data layout

@dataclass(frozen=True)
class T:
    kind: str                 # int, ptr, float, double, void, array, struct
    bits: int = 0             # int width
    n: int = 0                # array length
    elem: "T | None" = None   # array element
    name: str = ""            # struct name (%struct.X) or "" for a literal struct
    fields: tuple = ()        # literal struct fields


class Types:
    def __init__(self, module: str):
        self.defs: dict[str, str] = {}
        for m in re.finditer(r"^(%[\w.]+) = type (.*)$", module, re.M):
            self.defs[m.group(1)] = m.group(2).strip()
        self.cache: dict[str, T] = {}

    def parse(self, s: str) -> T:
        t, rest = self._parse(s.strip())
        if rest.strip():
            fail(f"type: trailing text in {s!r}")
        return t

    def _parse(self, s: str) -> tuple[T, str]:
        s = s.lstrip()
        m = re.match(r"i(\d+)\b", s)
        if m:
            return T("int", bits=int(m.group(1))), s[m.end():]
        for k in ("ptr", "float", "double", "void"):
            if re.match(rf"{k}\b", s):
                return T(k), s[len(k):]
        m = re.match(r"\[(\d+) x ", s)
        if m:
            e, rest = self._parse(s[m.end():])
            rest = rest.lstrip()
            if not rest.startswith("]"):
                fail(f"type: bad array {s!r}")
            return T("array", n=int(m.group(1)), elem=e), rest[1:]
        m = re.match(r"(%[\w.]+)", s)
        if m:
            return T("struct", name=m.group(1)), s[m.end():]
        if s.startswith("{"):
            fs, rest = [], s[1:].lstrip()
            if rest.startswith("}"):
                return T("struct", fields=()), rest[1:]
            while True:
                f, rest = self._parse(rest)
                fs.append(f)
                rest = rest.lstrip()
                if rest.startswith(","):
                    rest = rest[1:]
                    continue
                if rest.startswith("}"):
                    return T("struct", fields=tuple(fs)), rest[1:]
                fail(f"type: bad struct {s!r}")
        fail(f"type: unsupported {s!r}")

    def fields(self, t: T) -> tuple:
        if t.name:
            body = self.defs.get(t.name)
            if body is None:
                fail(f"type: no definition of {t.name}")
            if body.startswith("<{"):
                fail(f"type: packed struct {t.name}")
            return self.parse(body).fields
        return t.fields

    def size_align(self, t: T) -> tuple[int, int]:
        if t.kind == "int":
            b = max(1, (t.bits + 7) // 8)
            sz = 1 << (b - 1).bit_length()
            return sz, min(sz, 16)
        if t.kind in ("ptr", "double"):
            return 8, 8
        if t.kind == "float":
            return 4, 4
        if t.kind == "array":
            s, a = self.size_align(t.elem)
            return s * t.n, a
        if t.kind == "struct":
            off, al = 0, 1
            for f in self.fields(t):
                s, a = self.size_align(f)
                off = (off + a - 1) // a * a + s
                al = max(al, a)
            return (off + al - 1) // al * al, al
        fail(f"type: no size for {t}")

    def size(self, t: T) -> int:
        return self.size_align(t)[0]

    def field_offset(self, t: T, i: int) -> tuple[int, T]:
        off = 0
        fs = self.fields(t)
        for k, f in enumerate(fs):
            s, a = self.size_align(f)
            off = (off + a - 1) // a * a
            if k == i:
                return off, f
            off += s
        fail(f"type: field {i} of {t}")


def slot_ty(t: T) -> str:
    """The SLLVM type of a value of IR type `t`, as Lean."""
    if t.kind == "int":
        return f"SLLVM.Ty.bitvec {t.bits}"
    if t.kind == "ptr":
        return "SLLVM.Ty.ptr"
    if t.kind == "float":
        return "SLLVM.Ty.bitvec 32"
    if t.kind == "double":
        return "SLLVM.Ty.bitvec 64"
    fail(f"no SLLVM type for {t}")


def width(t: T) -> int:
    if t.kind == "int":
        return t.bits
    if t.kind == "float":
        return 32
    if t.kind == "double":
        return 64
    fail(f"not an integer-like type: {t}")


# ---------------------------------------------------------------------------------------------
# Parsing a function

@dataclass
class Ins:
    dest: str | None
    op: str
    text: str
    ty: T | None = None
    args: list = field(default_factory=list)   # [(T, value-token)]
    flags: set = field(default_factory=set)
    extra: dict = field(default_factory=dict)


@dataclass
class Blk:
    name: str
    phis: list = field(default_factory=list)
    body: list = field(default_factory=list)
    term: Ins | None = None


@dataclass
class Func:
    name: str
    ret: T
    params: list            # [(name, T)]
    blocks: list
    text: str


def split_top(s: str, sep: str = ",") -> list[str]:
    """Split on `sep` outside brackets."""
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "([{<":
            depth += 1
        elif ch in ")]}>":
            depth -= 1
        if ch == sep and depth == 0:
            out.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    if "".join(cur).strip():
        out.append("".join(cur))
    return [x.strip() for x in out]


PARAM_ATTRS = {"noundef", "signext", "zeroext", "noalias", "nonnull", "readonly", "writeonly",
               "nocapture", "returned", "immarg", "inreg", "nofree", "dereferenceable"}


def typed_value(types: Types, s: str) -> tuple[T, str]:
    """`i32 noundef %x`, `ptr align 1 %p`: the type and the value token."""
    s = s.strip()
    t, rest = types._parse(s)
    toks = rest.split()
    while len(toks) > 1:
        if toks[0] in PARAM_ATTRS or toks[0].startswith("dereferenceable("):
            toks = toks[1:]
        elif toks[0] == "align" and len(toks) > 2:
            toks = toks[2:]
        else:
            break
    if len(toks) != 1:
        fail(f"operand: cannot read {s!r}")
    return t, toks[0]


def strip_line(line: str) -> str:
    line = re.sub(r",\s*!\S+\s+!\d+", "", line)
    line = re.sub(r",\s*align \d+", "", line)
    line = re.sub(r"\s+#\d+\s*$", "", line)
    return line.split(";")[0].rstrip()


def parse_func(module: str, types: Types, name: str) -> Func:
    m = re.search(rf"^define [^@]*?@{re.escape(name)}\((.*?)\)[^{{\n]*\{{\n(.*?)^\}}", module,
                  re.M | re.S)
    if not m:
        fail(f"no definition of @{name} in the IR")
    head = module[m.start():module.index("(", m.start())]
    rt = re.sub(r"\b(define|dso_local|internal|noundef|signext|zeroext|noalias|nonnull)\b", "",
                head.rsplit("@", 1)[0]).strip()
    ret = types.parse(rt)
    params = []
    for p in split_top(m.group(1)):
        t, v = typed_value(types, p)
        params.append((v.lstrip("%"), t))
    lines, pending = [], ""
    for raw in m.group(2).splitlines():
        line = strip_line(raw)
        if not line.strip():
            continue
        if pending:
            pending += " " + line.strip()
            if "]" in line:
                lines.append(pending)
                pending = ""
            continue
        if re.match(r"^\s+switch ", line) and "]" not in line:
            pending = line.strip()
            continue
        lines.append(line)
    blocks: list[Blk] = []
    for line in lines:
        lab = re.match(r"^([\w.]+):", line)
        if lab:
            blocks.append(Blk(lab.group(1)))
            continue
        if not blocks:
            fail(f"instruction before the first label: {line.strip()}")
        ins = parse_ins(types, line.strip())
        b = blocks[-1]
        if ins.op == "phi":
            if b.body:
                fail(f"phi after an instruction: {line.strip()}")
            b.phis.append(ins)
        elif ins.op in ("br", "ret", "switch", "unreachable"):
            b.term = ins
        else:
            if b.term:
                fail(f"instruction after the terminator: {line.strip()}")
            b.body.append(ins)
    for b in blocks:
        if b.term is None:
            fail(f"block {b.name} has no terminator")
    return Func(name, ret, params, blocks, m.group(0))


BINOPS = {"add", "sub", "mul", "and", "or", "xor", "shl", "lshr", "ashr", "udiv", "sdiv", "urem",
          "srem"}
CASTS = {"zext", "sext", "trunc", "ptrtoint", "inttoptr", "sitofp", "uitofp", "fpext", "fptrunc",
         "fptosi", "fptoui", "bitcast"}
FBINOPS = {"fadd", "fsub", "fmul", "fdiv", "frem"}
FLAGS = {"nsw", "nuw", "exact", "disjoint", "nneg", "inbounds", "nusw"}


def parse_ins(types: Types, line: str) -> Ins:
    dest = None
    m = re.match(r"^%([\w.]+) = (.*)$", line)
    rest = line
    if m:
        dest, rest = m.group(1), m.group(2)
    toks = rest.split(None, 1)
    op = toks[0]
    body = toks[1] if len(toks) > 1 else ""
    ins = Ins(dest, op, line)
    if op in BINOPS or op in FBINOPS:
        while body.split(None, 1)[0] in FLAGS | {"fast", "nnan", "ninf", "nsz", "arcp", "contract",
                                                 "afn", "reassoc"}:
            f, body = body.split(None, 1)
            ins.flags.add(f)
        a, b = split_top(body)
        t, va = typed_value(types, a)
        ins.ty, ins.args = t, [(t, va), (t, b)]
    elif op == "icmp":
        pred, body = body.split(None, 1)
        if pred == "samesign":
            fail(f"icmp samesign: {line}")
        a, b = split_top(body)
        t, va = typed_value(types, a)
        ins.ty, ins.args, ins.extra["pred"] = T("int", bits=1), [(t, va), (t, b)], pred
    elif op in CASTS:
        while body.split(None, 1)[0] in FLAGS:
            f, body = body.split(None, 1)
            ins.flags.add(f)
        src, dst = body.rsplit(" to ", 1)
        t, v = typed_value(types, src)
        ins.args, ins.ty = [(t, v)], types.parse(dst)
    elif op == "select":
        c, a, b = split_top(body)
        tc, vc = typed_value(types, c)
        ta, va = typed_value(types, a)
        tb, vb = typed_value(types, b)
        ins.args, ins.ty = [(tc, vc), (ta, va), (tb, vb)], ta
    elif op == "load":
        if body.startswith("volatile") or body.startswith("atomic"):
            fail(f"volatile/atomic load: {line}")
        ty, p = split_top(body)
        ins.ty = types.parse(ty)
        ins.args = [typed_value(types, p)]
    elif op == "store":
        if body.startswith("volatile") or body.startswith("atomic"):
            fail(f"volatile/atomic store: {line}")
        v, p = split_top(body)
        ins.args = [typed_value(types, v), typed_value(types, p)]
    elif op == "getelementptr":
        while body.split(None, 1)[0] in FLAGS:
            f, body = body.split(None, 1)
            ins.flags.add(f)
        parts = split_top(body)
        ins.extra["src"] = types.parse(parts[0])
        ins.args = [typed_value(types, x) for x in parts[1:]]
        ins.ty = T("ptr")
    elif op == "alloca":
        parts = split_top(body)
        if len(parts) != 1:
            fail(f"alloca with a count: {line}")
        ins.extra["alloc"] = types.parse(parts[0])
        ins.ty = T("ptr")
    elif op == "phi":
        t, rest2 = types._parse(body)
        ins.ty = t
        ins.extra["inc"] = [(v.strip(), b.strip().lstrip("%"))
                            for v, b in re.findall(r"\[\s*([^,\]]+),\s*(%[\w.]+)\s*\]", rest2)]
    elif op == "br":
        m2 = re.match(r"label %([\w.]+)$", body)
        if m2:
            ins.extra["targets"] = [m2.group(1)]
        else:
            m2 = re.match(r"i1 (\S+), label %([\w.]+), label %([\w.]+)$", body)
            if not m2:
                fail(f"br: {line}")
            ins.args = [(T("int", bits=1), m2.group(1))]
            ins.extra["targets"] = [m2.group(2), m2.group(3)]
    elif op == "switch":
        m2 = re.match(r"(i\d+) (\S+), label %([\w.]+) \[(.*)\]$", body)
        if not m2:
            fail(f"switch: {line}")
        t = types.parse(m2.group(1))
        ins.args = [(t, m2.group(2))]
        ins.extra["default"] = m2.group(3)
        ins.extra["cases"] = [(int(v), lab) for v, lab in
                              re.findall(r"i\d+ (-?\d+), label %([\w.]+)", m2.group(4))]
    elif op == "ret":
        if body.strip() == "void":
            ins.args = []
        else:
            ins.args = [typed_value(types, body)]
    elif op == "unreachable":
        pass
    elif op == "call" or op == "tail" or op == "musttail" or op == "notail":
        if op != "call":
            fail(f"tail call: {line}")
        mcall = re.match(r"^(.*?)(@[\w.$]+|%[\w.]+)\((.*)\)$", body)
        if not mcall:
            fail(f"call: {line}")
        pre, callee, args = mcall.groups()
        pre = re.sub(r"\([^)]*\)\s*$", "", pre.strip())   # the varargs function type
        toks = [x for x in pre.split() if x not in PARAM_ATTRS]
        ins.ty = types.parse(" ".join(toks))
        ins.extra["callee"] = callee
        ins.args = [typed_value(types, a) for a in split_top(args)]
    else:
        fail(f"unsupported instruction `{op}`: {line}")
    return ins


# ---------------------------------------------------------------------------------------------
# Constants

def int_const(tok: str, t: T) -> int | None:
    if re.fullmatch(r"-?\d+", tok):
        return int(tok)
    if tok == "true":
        return 1
    if tok == "false":
        return 0
    return None


def fp_bits(tok: str, t: T) -> int | None:
    if t.kind not in ("float", "double"):
        return None
    if re.fullmatch(r"0x[0-9A-Fa-f]{16}", tok):
        v = int(tok, 16)          # LLVM prints float constants as doubles, also for `float`
        if t.kind == "double":
            return v
        d = struct.unpack("<d", struct.pack("<Q", v))[0]
        return struct.unpack("<I", struct.pack("<f", d))[0]
    if re.fullmatch(r"-?\d+\.\d+e[+-]\d+", tok):
        d = float(tok)
        if t.kind == "double":
            return struct.unpack("<Q", struct.pack("<d", d))[0]
        return struct.unpack("<I", struct.pack("<f", d))[0]
    return None


def lean_int(v: int) -> str:
    return f"({v})" if v < 0 else str(v)


# ---------------------------------------------------------------------------------------------
# Translation

@dataclass
class Node:
    kind: str                 # code, call, callPtr, ret
    block: str
    ins: list = field(default_factory=list)       # code: IR instructions (Ins)
    term: Ins | None = None                       # code: the block's terminator, if last
    call: Ins | None = None                       # call nodes
    index: int = 0
    edge_to: str = ""                             # an edge node: writes edge_to's phis


class FnImporter:
    def __init__(self, module: str, types: Types, fn: Func, file: str, globals_: dict,
                 library: set[str]):
        self.module, self.types, self.fn, self.file = module, types, fn, file
        self.globals_def = globals_
        self.library = library
        self.nodes: list[Node] = []
        self.block_first: dict[str, int] = {}
        self.block_last: dict[str, int] = {}
        self.def_node: dict[str, int] = {}
        self.vty: dict[str, T] = {}
        self.slots: list[tuple[str, str, str]] = []   # (key, lean type, description)
        self.slot_of: dict[str, int] = {}
        self.callees: set[str] = set()
        self.externals: set[str] = set()

    # -- slots
    def add_slot(self, key: str, t: T | str, desc: str) -> int:
        if key in self.slot_of:
            return self.slot_of[key]
        self.slot_of[key] = len(self.slots)
        self.slots.append((key, t if isinstance(t, str) else slot_ty(t), desc))
        return self.slot_of[key]

    def global_name(self, g: str) -> str:
        name = g.lstrip("@")
        d = self.globals_def.get(name)
        if d is not None and re.search(r"\b(private|internal)\b", d):
            return f"{self.file}:{name}"
        return name

    def is_call_node(self, ins: Ins) -> bool:
        if ins.op == "call":
            c = ins.extra["callee"]
            if c.startswith("@llvm.memset."):
                return False
            if c.startswith("@llvm.") and not c.startswith("@llvm.memset."):
                fail(f"intrinsic {c}: {ins.text}")
            return True
        return ins.op in FBINOPS or ins.op in ("sitofp", "uitofp", "fpext", "fptrunc", "fptosi",
                                                "fptoui")

    def split(self):
        for b in self.fn.blocks:
            self.block_first[b.name] = len(self.nodes)
            cur = Node("code", b.name)
            for ins in b.body:
                if cur.ins and len(cur.ins) >= MAX_NODE and not self.is_call_node(ins):
                    self.nodes.append(cur)
                    cur = Node("code", b.name)
                if self.is_call_node(ins):
                    self.nodes.append(cur)
                    kind = "callPtr" if ins.op == "call" and ins.extra["callee"].startswith("%") \
                        else "call"
                    self.nodes.append(Node(kind, b.name, call=ins))
                    cur = Node("code", b.name)
                else:
                    cur.ins.append(ins)
            cur.term = b.term
            self.nodes.append(cur)
            self.block_last[b.name] = len(self.nodes) - 1
        # A switch's successors that have phis get an edge node each, which writes the phis
        # and jumps on: one node writing the phis of fifty successors under fifty conditions
        # (BZ2_decompress's state machine) is too large for Lean to elaborate.
        self.edge_node: dict[tuple[str, str], int] = {}
        blocks = {b.name: b for b in self.fn.blocks}
        for b in self.fn.blocks:
            if b.term.op == "switch":
                tgts = [lab for _, lab in b.term.extra["cases"]] + [b.term.extra["default"]]
                for t in dict.fromkeys(tgts):
                    if blocks[t].phis:
                        self.edge_node[(b.name, t)] = len(self.nodes)
                        self.nodes.append(Node("code", b.name, edge_to=t))
        self.nodes.append(Node("ret", ""))
        for i, n in enumerate(self.nodes):
            n.index = i

    def analyse(self):
        fn = self.fn
        for name, t in fn.params:
            self.vty[name] = t
            self.add_slot("%" + name, t, f"parameter %{name}")
        for b in fn.blocks:
            for p in b.phis:
                self.vty[p.dest] = p.ty
                self.def_node[p.dest] = -1             # phis always live in slots
        for n in self.nodes:
            items = n.ins if n.kind == "code" else [n.call] if n.call else []
            for ins in items:
                if ins.dest:
                    self.vty[ins.dest] = ins.ty
                    self.def_node[ins.dest] = n.index
        # uses
        uses: dict[str, set[int]] = {}

        def use(tok: str, node: int):
            if tok.startswith("%"):
                uses.setdefault(tok[1:], set()).add(node)

        for n in self.nodes:
            if n.kind == "code":
                for ins in n.ins:
                    for _, v in ins.args:
                        use(v, n.index)
                if n.term:
                    for _, v in n.term.args:
                        use(v, n.index)
            elif n.call:
                for _, v in n.call.args:
                    use(v, -2)                          # call nodes read slots only
                if n.kind == "callPtr":
                    use(n.call.extra["callee"], -2)
        for b in fn.blocks:
            for p in b.phis:
                for v, pred in p.extra["inc"]:
                    use(v, self.edge_node.get((pred, b.name), self.block_last[pred]))
        # slots: phis, then values used outside their node, then call results
        for b in fn.blocks:
            for p in b.phis:
                self.add_slot("%" + p.dest, p.ty, f"phi %{p.dest} of {b.name}")
        for v, ns in uses.items():
            d = self.def_node.get(v)
            if d is None:
                if "%" + v not in self.slot_of:
                    fail(f"use of undefined %{v}")
                continue
            if d >= 0 and ns != {d}:
                self.add_slot("%" + v, self.vty[v], f"%{v}")
        for n in self.nodes:
            if n.call and n.call.dest is None and n.call.ty.kind != "void":
                n.call.dest = f"__res{n.index}"
                self.vty[n.call.dest] = n.call.ty
            if n.call and n.call.dest:
                self.add_slot("%" + n.call.dest, n.call.ty, f"result of node {n.index}")
        if fn.ret.kind != "void":
            self.add_slot("$ret", fn.ret, "return value")

    def arg_slot(self, n: Node, k: int, t: T, tok: str) -> int:
        """The slot holding call argument `k` of node `n`: the value's slot, a global's slot, or
        a temporary the previous code node fills."""
        if tok.startswith("%"):
            return self.slot_of[tok]
        if tok.startswith("@"):
            return self.global_slot(tok)
        return self.add_slot(f"$arg{n.index}.{k}", t, f"argument {k} of node {n.index}")

    def global_slot(self, tok: str) -> int:
        name = self.global_name(tok)
        return self.add_slot("@" + name, "SLLVM.Ty.ptr", f"address of {name}")

    def run(self):
        self.split()
        self.analyse()
        # fix the call nodes' slots first, so that code nodes see every slot
        for n in self.nodes:
            if n.call:
                n.extra_args = [self.arg_slot(n, k, t, v) for k, (t, v) in enumerate(n.call.args)]
                if n.kind == "callPtr":
                    n.fp = self.slot_of[n.call.extra["callee"]]
                n.res = [self.slot_of["%" + n.call.dest]] if n.call.dest else []
        for b in self.fn.blocks:
            for p in b.phis:
                for v, _ in p.extra["inc"]:
                    if v.startswith("@"):
                        self.global_slot(v)
        for n in self.nodes:
            for ins in (n.ins if n.kind == "code" else []):
                for _, v in ins.args:
                    if v.startswith("@"):
                        self.global_slot(v)
            if n.term:
                for _, v in n.term.args:
                    if v.startswith("@"):
                        self.global_slot(v)
        self.code = {n.index: CodeGen(self, n).gen() for n in self.nodes if n.kind == "code"}


class CodeGen:
    """One code node: SLLVM operations on a context of slots read (`ins`) and bindings."""

    def __init__(self, imp: FnImporter, node: Node):
        self.imp, self.node = imp, node
        self.ins: list[int] = []           # slots read, in context order
        self.nb = 0                         # bindings so far
        self.local: dict = {}               # symbol -> binding number
        self.lines: list[str] = []
        self.bind_tys: list[str] = []

    # -- context
    def ref(self, sym) -> int:
        if sym in self.local:
            return self.nb - 1 - self.local[sym]
        if sym[0] == "slot":
            s = sym[1]
            if s not in self.ins:
                self.ins.append(s)
            return self.nb + self.ins.index(s)
        fail(f"internal: no symbol {sym}")

    def emit(self, op: str, args: list, res_ty: str | None, sym=None, comment: str = "") -> object:
        argstr = ".nil"
        for a in reversed(args):
            argstr = f"(.cons ⟨{self.ref(a)}, rfl⟩ {argstr})"
        line = f"  Com.var (op ({op}) {argstr}) <|"
        if comment:
            line += f"  -- {comment}"
        self.lines.append(line)
        if res_ty is None:
            return None
        sym = sym if sym is not None else ("tmp", self.nb)
        self.local[sym] = self.nb
        self.nb += 1
        self.bind_tys.append(res_ty)
        return sym

    def const(self, w: int, v: int):
        v = v % (1 << w)
        sym = ("const", w, v)
        if sym in self.local:
            return sym
        sv = v - (1 << w) if w > 1 and v >= 1 << (w - 1) else v
        return self.emit(f"SLLVM.Op.const {w} {lean_int(sv)}", [], f"SLLVM.Ty.bitvec {w}", sym)

    def null(self):
        sym = ("null",)
        if sym in self.local:
            return sym
        z = self.const(64, 0)
        return self.emit(".intToPtr", [z], "SLLVM.Ty.ptr", sym)

    def value(self, t: T, tok: str):
        """The symbol for IR operand `tok` of type `t`, emitting constants as needed."""
        if tok.startswith("%"):
            name = tok[1:]
            if ("v", name) in self.local:
                return ("v", name)
            if tok in self.imp.slot_of:
                return ("slot", self.imp.slot_of[tok])
            fail(f"value %{name} is neither local nor in a slot ({self.node.block})")
        if tok.startswith("@"):
            return ("slot", self.imp.global_slot(tok))
        if tok == "null":
            if t.kind != "ptr":
                fail(f"null of type {t}")
            return self.null()
        if tok in ("undef", "poison"):
            fail(f"{tok} operand outside a phi in {self.node.block}")
        c = int_const(tok, t)
        if c is not None and t.kind == "int":
            return self.const(t.bits, c)
        f = fp_bits(tok, t)
        if f is not None:
            return self.const(width(t), f)
        fail(f"operand {tok!r} of type {t}")

    def flags(self, ins: Ins, kind: str) -> str:
        if kind == "nw":
            nsw, nuw = "nsw" in ins.flags, "nuw" in ins.flags
            if not (nsw or nuw):
                return ""
            # ⟨nsw, nuw⟩ (`nsw` is a keyword in Lean-MLIR's syntax, so no field names)
            return f" ⟨{str(nsw).lower()}, {str(nuw).lower()}⟩"
        if kind in ("exact", "disjoint", "nneg"):
            return " ⟨true⟩" if kind in ins.flags else ""
        return ""

    # -- instructions
    def instr(self, ins: Ins):
        t = ins.ty
        op = ins.op
        cm = ins.text
        if op in BINOPS:
            if t.kind != "int":
                fail(f"{op} on {t}")
            w = t.bits
            a, b = (self.value(*x) for x in ins.args)
            name = {"add": "add", "sub": "sub", "mul": "mul", "and": "and", "or": "or",
                    "xor": "xor", "shl": "shl", "lshr": "lshr", "ashr": "ashr", "udiv": "udiv",
                    "sdiv": "sdiv", "urem": "urem", "srem": "srem"}[op]
            fk = {"add": "nw", "sub": "nw", "mul": "nw", "shl": "nw", "lshr": "exact",
                  "ashr": "exact", "udiv": "exact", "sdiv": "exact", "or": "disjoint"}.get(op, "")
            fl = self.flags(ins, fk) if fk else ""
            self.emit(f"SLLVM.Op.{name} {w}{fl}", [a, b], slot_ty(t), ("v", ins.dest), cm)
        elif op == "icmp":
            (ta, va), (_, vb) = ins.args
            a, b = self.value(ta, va), self.value(ta, vb)
            pred = ins.extra["pred"]
            if ta.kind == "ptr":
                self.emit(f".icmpPtr .{pred}", [a, b], "SLLVM.Ty.bitvec 1", ("v", ins.dest), cm)
            else:
                self.emit(f"SLLVM.Op.icmp .{pred} {ta.bits}", [a, b], "SLLVM.Ty.bitvec 1",
                          ("v", ins.dest), cm)
        elif op == "select":
            c, a, b = (self.value(*x) for x in ins.args)
            if t.kind == "ptr":
                self.emit(".selectPtr", [c, a, b], "SLLVM.Ty.ptr", ("v", ins.dest), cm)
            else:
                self.emit(f"SLLVM.Op.select {width(t)}", [c, a, b], slot_ty(t), ("v", ins.dest), cm)
        elif op in ("zext", "sext", "trunc"):
            (ts, vs), = ins.args
            a = self.value(ts, vs)
            if op == "zext":
                o = f"SLLVM.Op.zext {ts.bits} {t.bits}{self.flags(ins, 'nneg')}"
            elif op == "sext":
                o = f"SLLVM.Op.sext {ts.bits} {t.bits}"
            else:
                o = f"SLLVM.Op.trunc {ts.bits} {t.bits}{self.flags(ins, 'nw')}"
            self.emit(o, [a], slot_ty(t), ("v", ins.dest), cm)
        elif op == "ptrtoint":
            (ts, vs), = ins.args
            a = self.value(ts, vs)
            if t.bits == 64:
                self.emit(".ptrToInt", [a], "SLLVM.Ty.bitvec 64", ("v", ins.dest), cm)
            else:
                x = self.emit(".ptrToInt", [a], "SLLVM.Ty.bitvec 64", None, cm)
                self.emit(f"SLLVM.Op.trunc 64 {t.bits}", [x], slot_ty(t), ("v", ins.dest))
        elif op == "inttoptr":
            (ts, vs), = ins.args
            a = self.value(ts, vs)
            if ts.bits != 64:
                a = self.emit(f"SLLVM.Op.zext {ts.bits} 64", [a], "SLLVM.Ty.bitvec 64", None, cm)
            self.emit(".intToPtr", [a], "SLLVM.Ty.ptr", ("v", ins.dest), cm)
        elif op == "load":
            p = self.value(*ins.args[0])
            if t.kind == "ptr":
                x = self.emit(".load 64", [p], "SLLVM.Ty.bitvec 64", None, cm)
                self.emit(".intToPtr", [x], "SLLVM.Ty.ptr", ("v", ins.dest))
            elif t.kind in ("int", "float", "double"):
                self.emit(f".load {width(t)}", [p], slot_ty(t), ("v", ins.dest), cm)
            else:
                fail(f"load of {t}: {cm}")
        elif op == "store":
            (tv, vv), (tp, vp) = ins.args
            v, p = self.value(tv, vv), self.value(tp, vp)
            if tv.kind == "ptr":
                x = self.emit(".ptrToInt", [v], "SLLVM.Ty.bitvec 64", None, cm)
                self.emit(".store 64", [p, x], None)
            elif tv.kind in ("int", "float", "double"):
                self.emit(f".store {width(tv)}", [p, v], None, None, cm)
            else:
                fail(f"store of {tv}: {cm}")
        elif op == "getelementptr":
            self.gep(ins)
        elif op == "alloca":
            bits = 8 * self.imp.types.size(ins.extra["alloc"])
            self.emit(f".alloca {bits}", [], "SLLVM.Ty.ptr", ("v", ins.dest), cm)
        elif op == "call":
            self.memset(ins)
        else:
            fail(f"unsupported instruction in a code node: {cm}")

    def gep(self, ins: Ins):
        types = self.imp.types
        (tb, vb), *idx = ins.args
        base = self.value(tb, vb)
        cur = ins.extra["src"]
        const_off = 0
        terms = []                     # (symbol of an i64 index, element size)
        for k, (ti, vi) in enumerate(idx):
            if k == 0:
                size, nxt = types.size(cur), cur
            elif cur.kind == "array":
                size, nxt = types.size(cur.elem), cur.elem
            elif cur.kind == "struct":
                c = int_const(vi, ti)
                if c is None:
                    fail(f"variable struct index: {ins.text}")
                off, nxt = types.field_offset(cur, c)
                const_off += off
                cur = nxt
                continue
            else:
                fail(f"getelementptr into {cur}: {ins.text}")
            c = int_const(vi, ti)
            if c is not None:
                const_off += c * size
            else:
                terms.append((ti, vi, size))
            cur = nxt
        cm = ins.text
        if not terms and const_off == 0:
            self.alias_value(ins.dest, base)
            return
        off = None
        for ti, vi, size in terms:
            x = self.value(ti, vi)
            if ti.bits < 64:
                x = self.emit(f"SLLVM.Op.sext {ti.bits} 64", [x], "SLLVM.Ty.bitvec 64", None, cm)
                cm = ""
            elif ti.bits > 64:
                fail(f"index wider than 64 bits: {ins.text}")
            if size != 1:
                x = self.emit("SLLVM.Op.mul 64", [x, self.const(64, size)], "SLLVM.Ty.bitvec 64",
                              None, cm)
                cm = ""
            off = x if off is None else self.emit("SLLVM.Op.add 64", [off, x],
                                                  "SLLVM.Ty.bitvec 64", None, cm)
            cm = ""
        if const_off:
            c = self.const(64, const_off)
            off = c if off is None else self.emit("SLLVM.Op.add 64", [off, c],
                                                  "SLLVM.Ty.bitvec 64", None, cm)
            cm = ""
        self.emit(".ptradd", [base, off], "SLLVM.Ty.ptr", ("v", ins.dest), cm or ins.text)

    def alias_value(self, dest: str, sym):
        """`dest` is the same value as `sym` (a zero-offset getelementptr): bind it by `copy`."""
        if sym[0] == "slot" or sym in self.local:
            # pointers have no `copy`; re-use the symbol
            self.aliases[dest] = sym
        else:
            fail(f"internal: alias of {sym}")

    def memset(self, ins: Ins):
        callee = ins.extra["callee"]
        if not callee.startswith("@llvm.memset."):
            fail(f"internal: call in a code node: {ins.text}")
        (tp, vp), (tv, vv), (tn, vn), _ = ins.args
        n, v = int_const(vn, tn), int_const(vv, tv)
        if n is None or v is None or n > 256:
            fail(f"memset with a variable or long length: {ins.text}")
        p = self.value(tp, vp)
        val = self.const(8, v)
        for k in range(n):
            q = p if k == 0 else self.emit(".ptradd", [p, self.const(64, k)], "SLLVM.Ty.ptr", None,
                                            ins.text if k == 1 else "")
            self.emit(".store 8", [q, val], None, None, ins.text if k == 0 else "")

    # -- the terminator, and the phis of the successors
    def edge_writes(self, target: str, cond, outs: list):
        """Write `target`'s phis for an edge from this block, under `cond` (None: always)."""
        imp = self.imp
        blk = next(b for b in imp.fn.blocks if b.name == target)
        here = self.node.block
        for p in blk.phis:
            inc = [v for v, pred in p.extra["inc"] if pred == here]
            if not inc:
                fail(f"phi %{p.dest} of {target} has no value for {here}")
            if len(set(inc)) != 1:
                fail(f"phi %{p.dest} has different values for the edges from {here}")
            tok = inc[0]
            s = imp.slot_of["%" + p.dest]
            if tok in ("undef", "poison"):
                continue
            v = self.value(p.ty, tok)
            if cond is not None:
                old = ("slot", s)
                if p.ty.kind == "ptr":
                    v = self.emit(".selectPtr", [cond, v, old], "SLLVM.Ty.ptr", None,
                                  f"%{p.dest} on the edge to {target}")
                else:
                    v = self.emit(f"SLLVM.Op.select {width(p.ty)}", [cond, v, old], slot_ty(p.ty),
                                  None, f"%{p.dest} on the edge to {target}")
            outs.append((s, v))

    def terminator(self, outs: list):
        imp = self.imp
        term = self.node.term
        node_of = lambda b: imp.block_first[b]
        if term.op == "br" and len(term.extra["targets"]) == 1:
            t = term.extra["targets"][0]
            self.edge_writes(t, None, outs)
            return self.const(32, node_of(t))
        if term.op == "br":
            c = self.value(*term.args[0])
            t, f = term.extra["targets"]
            if t == f:
                self.edge_writes(t, None, outs)
                return self.const(32, node_of(t))
            self.edge_writes(t, c, outs)
            nc = None
            if any(p for p in next(b for b in imp.fn.blocks if b.name == f).phis):
                nc = self.emit("SLLVM.Op.xor 1", [c, self.const(1, 1)], "SLLVM.Ty.bitvec 1", None,
                               "not the branch condition")
            self.edge_writes(f, nc, outs)
            return self.emit("SLLVM.Op.select 32", [c, self.const(32, node_of(t)),
                                                    self.const(32, node_of(f))],
                             "SLLVM.Ty.bitvec 32", None, term.text)
        if term.op == "switch":
            (tv, vv), = term.args
            x = self.value(tv, vv)
            conds = []
            for val, lab in term.extra["cases"]:
                c = self.emit(f"SLLVM.Op.icmp .eq {tv.bits}", [x, self.const(tv.bits, val)],
                              "SLLVM.Ty.bitvec 1", None, f"case {val}")
                conds.append((c, lab))
            default = term.extra["default"]
            targets = []
            for _, lab in conds:
                if lab not in targets:
                    targets.append(lab)
            if default not in targets:
                targets.append(default)
            here = self.node.block
            dest = lambda lab: imp.edge_node.get((here, lab), node_of(lab))
            pc = self.const(32, dest(default))
            for c, lab in reversed(conds):
                pc = self.emit("SLLVM.Op.select 32", [c, self.const(32, dest(lab)), pc],
                               "SLLVM.Ty.bitvec 32", None)
            return pc
        if term.op == "ret":
            if term.args:
                outs.append((imp.slot_of["$ret"], self.value(*term.args[0])))
            return self.const(32, imp.nodes[-1].index)
        if term.op == "unreachable":
            return self.const(32, (1 << 32) - 1)
        fail(f"terminator {term.text}")

    def gen(self):
        imp, n = self.imp, self.node
        self.aliases = {}
        orig_value = self.value

        def value(t, tok):
            if tok.startswith("%") and tok[1:] in self.aliases:
                return self.aliases[tok[1:]]
            return orig_value(t, tok)
        self.value = value
        for ins in n.ins:
            self.instr(ins)
        outs: list = []
        if n.edge_to:
            self.edge_writes(n.edge_to, None, outs)
            pc = self.const(32, imp.block_first[n.edge_to])
        elif n.term is not None:
            pc = self.terminator(outs)
        elif imp.nodes[n.index + 1].kind == "code":
            pc = self.const(32, n.index + 1)
        else:
            nxt = imp.nodes[n.index + 1]
            for k, (t, v) in enumerate(nxt.call.args):
                if not (v.startswith("%") or v.startswith("@")):
                    outs.append((nxt.extra_args[k], self.value(t, v)))
            pc = self.const(32, nxt.index)
        # values defined here and used in other nodes
        for ins in n.ins:
            if ins.dest and "%" + ins.dest in imp.slot_of:
                outs.append((imp.slot_of["%" + ins.dest], self.value(ins.ty, "%" + ins.dest)))
        seen = set()
        for s, _ in outs:
            if s in seen:
                fail(f"internal: slot {s} written twice in node {n.index}")
            seen.add(s)
        refs = [self.ref(pc)] + [self.ref(v) for _, v in outs]
        rets = ".nil"
        for r in reversed(refs):
            rets = f"(.cons ⟨{r}, rfl⟩ {rets})"
        self.lines.append(f"  Com.rets {rets}")
        return {"ins": list(self.ins), "outs": [s for s, _ in outs], "lines": self.lines}


# ---------------------------------------------------------------------------------------------
# Output

def sh(*cmd: str) -> str:
    p = subprocess.run(cmd, capture_output=True, text=True)
    if p.returncode != 0:
        fail(f"{' '.join(cmd)}: {p.stderr.strip()}")
    return p.stdout


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tool_versions() -> tuple[str, str]:
    clang = sh(CLANG, "--version").splitlines()[0].strip()
    opt = " ".join(x.strip() for x in sh(OPT, "--version").splitlines()[:2] if x.strip())
    return clang, opt


_ir_cache: dict[str, str] = {}


def compile_ir(src: Path) -> str:
    if src.name in _ir_cache:
        return _ir_cache[src.name]
    with tempfile.TemporaryDirectory() as d:
        raw, clean = Path(d) / "raw.ll", Path(d) / "clean.ll"
        sh(CLANG, *CLANG_FLAGS, str(src), "-o", str(raw))
        sh(OPT, f"-passes={OPT_PASSES}", "-S", str(raw), "-o", str(clean))
        text = clean.read_text()
    _ir_cache[src.name] = text
    return text


def targets() -> list[dict]:
    with open(TARGETS, newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def globals_of(module: str) -> dict[str, str]:
    out = {}
    for m in re.finditer(r"^@([\w.$]+) = (.*)$", module, re.M):
        out[m.group(1)] = m.group(2)
    return out


def struct_defs_used(module: str, text: str) -> list[str]:
    names, todo = [], set(re.findall(r"%struct\.[\w.]+", text))
    defs = {m.group(1): m.group(0) for m in re.finditer(r"^(%[\w.]+) = type .*$", module, re.M)}
    while todo:
        n = todo.pop()
        if n in names or n not in defs:
            continue
        names.append(n)
        todo |= set(re.findall(r"%struct\.[\w.]+", defs[n])) - set(names)
    return [defs[n] for n in sorted(names)]


def call_name(n: Node) -> str:
    """The name a call node calls: the callee, or `fp.<op>.<types>` for floating point."""
    if n.call.op == "call":
        return n.call.extra["callee"][1:]
    tys = [n.call.args[0][0], n.call.ty]
    return f"fp.{n.call.op}." + ".".join(
        {"float": "f32", "double": "f64"}.get(t.kind, f"i{t.bits}") for t in tys)


def lean_list(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def render(row: dict, versions: tuple[str, str]) -> tuple[str, str]:
    fname = row["function"]
    file, lines = row["source"].split(":")
    src = UPSTREAM / file
    module = compile_ir(src)
    types = Types(module)
    fn = parse_func(module, types, fname)
    library = {r["function"] for r in targets()}
    imp = FnImporter(module, types, fn, file, globals_of(module), library)
    imp.run()
    clang, opt = versions
    ir_text = "\n".join(
        [f"; {fname} ({row['source']}), from {CLANG} {' '.join(CLANG_FLAGS)} and "
         f"{OPT} -passes={OPT_PASSES}", ""]
        + struct_defs_used(module, fn.text) + [""]
        + [f"@{g} = {d}" for g, d in sorted(globals_of(module).items())
           if re.search(rf"@{re.escape(g)}\b", fn.text)]
        + ["", fn.text, ""])

    ns = f"Bzip2LeanMLIR.Fn.{fname}"
    names = {n.index: call_name(n) for n in imp.nodes if n.kind == "call"}
    callees = sorted({c for c in names.values() if c in library})
    externals = sorted({c for c in names.values() if c not in library})
    out = []
    out.append("import Bzip2LeanMLIR.CFG")
    for c in callees:
        if c != fname:
            out.append(f"import {c}.Program")
    out.append("")
    out.append("/-!")
    out.append(f"# `{fname}` (`{row['source']}`), imported from clang's LLVM IR")
    out.append("")
    out.append("Generated by `tools/import_c.py`; do not edit. `check-task.sh` regenerates it and")
    out.append("fails on any difference. The IR it was made from is `ir.ll`, next to this file.")
    out.append("")
    out.append(f"* source: `upstream/{file}`, SHA-256 `{sha256(src)}`")
    out.append(f"* compiler: {clang}; {opt}")
    out.append(f"* pipeline: `{CLANG} {' '.join(CLANG_FLAGS)}`, then `{OPT} -passes={OPT_PASSES}`")
    out.append(f"* importer: `tools/import_c.py`, SHA-256 `{sha256(Path(__file__))}`")
    out.append(f"* {len(fn.blocks)} basic blocks, {len(imp.nodes)} nodes, {len(imp.slots)} slots")
    if callees:
        out.append(f"* library callees (linked by `env`): {', '.join(f'`{c}`' for c in callees)}")
    if externals:
        out.append(f"* external calls (left to the environment): "
                   f"{', '.join(f'`{c}`' for c in externals)}")
    if any(n.kind == "callPtr" for n in imp.nodes):
        out.append("* calls through function pointers (`Env.callPtr`)")
    gl = sorted(k[1:] for k, _, _ in imp.slots if k.startswith("@"))
    if gl:
        out.append(f"* globals (`Env.global`): {', '.join(f'`{g}`' for g in gl)}")
    out.append("-/")
    out.append("")
    out.append(f"namespace {ns}")
    out.append("")
    out.append("-- Long blocks and node lists are deep terms.")
    out.append("set_option maxRecDepth 100000")
    out.append("")
    out.append("open LeanMLIR Bzip2LeanMLIR.CFG")
    out.append("")
    out.append("/-- The slots: -/")
    out.append("abbrev tys : List Ty := [")
    for i, (k, t, d) in enumerate(imp.slots):
        comma = "," if i + 1 < len(imp.slots) else ""
        out.append(f"  {t}{comma}  -- {i}: {d}")
    out.append("]")
    out.append("")
    node_terms = []
    for n in imp.nodes:
        if n.kind == "code":
            g = imp.code[n.index]
            nxt = imp.nodes[n.index + 1] if n.index + 1 < len(imp.nodes) else None
            what = (f"the edge from `{n.block}` to `{n.edge_to}`" if n.edge_to else
                    f"block `{n.block}`") + ("" if n.term or n.edge_to else
                                          f", up to the call in node {n.index + 1}"
                                          if nxt.kind != "code" else ", first part")
            out.append(f"/-- Node {n.index}: {what}. Reads slots {lean_list(g['ins'])}; returns "
                       f"the next node, then slots {lean_list(g['outs'])}. -/")
            out.append(f"def node{n.index} : Com SLLVM ⟨{lean_list(g['ins'])}.map (slotTy tys)⟩ .impure")
            out.append(f"    (SLLVM.Ty.bitvec 32 :: {lean_list(g['outs'])}.map (slotTy tys)) :=")
            out.extend(g["lines"])
            out.append("")
            node_terms.append(f".code {lean_list(g['ins'])} {lean_list(g['outs'])} node{n.index}")
        elif n.kind == "call":
            c = names[n.index]
            node_terms.append((f".call \"{c}\" {lean_list(n.extra_args)} {lean_list(n.res)} "
                               f"{n.index + 1}", n.call.text))
        elif n.kind == "callPtr":
            node_terms.append((f".callPtr {n.fp} {lean_list(n.extra_args)} {lean_list(n.res)} "
                               f"{n.index + 1}", n.call.text))
        else:
            node_terms.append(".ret")
    params = [imp.slot_of["%" + p] for p, _ in fn.params]
    globs = [(k[1:], i) for i, (k, _, _) in enumerate(imp.slots) if k.startswith("@")]
    out.append(f"/-- `{fname}` as an SLLVM control-flow graph. -/")
    out.append("def fn : Fn where")
    out.append("  tys := tys")
    out.append(f"  params := {lean_list(params)}")
    out.append("  globals := [" + ", ".join(f'("{g}", {i})' for g, i in globs) + "]")
    out.append(f"  ret := {lean_list([imp.slot_of['$ret']] if '$ret' in imp.slot_of else [])}")
    out.append("  nodes := [")
    for i, t in enumerate(node_terms):
        t, cm = t if isinstance(t, tuple) else (t, "")
        out.append(f"    {t}{',' if i + 1 < len(node_terms) else ''}"
                   + (f"  -- {i}: {cm}" if cm else f"  -- {i}"))
    out.append("  ]")
    out.append("")
    out.append("/-- The environment of this function's body: the library callees bound to their")
    out.append("imported programs (each with its own `env`), everything else from `X`. -/")
    out.append("noncomputable def env (X : Env) : Env :=")
    e = "X"
    for c in callees:
        if c == fname:
            fail(f"{fname} calls itself")
        e = f"({e}.bind \"{c}\" (Bzip2LeanMLIR.Fn.{c}.fn.callee (Bzip2LeanMLIR.Fn.{c}.env X)))"
    out.append(f"  {e}")
    out.append("")
    out.append(f"/-- `{fname}`'s meaning in the library, given `X` for what is outside it. -/")
    out.append("noncomputable def sem (X : Env) := fn.run (env X)")
    out.append("")
    out.append(f"end {ns}")
    out.append("")
    return "\n".join(out), ir_text


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("functions", nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    rows = {r["function"]: r for r in targets()}
    names = list(rows) if a.all else a.functions
    if not names:
        ap.error("name functions, or --all")
    versions = tool_versions()
    bad = 0
    for f in names:
        if f not in rows:
            print(f"import_c: {f} is not in trial/targets.tsv", file=sys.stderr)
            return 2
        try:
            lean, ir = render(rows[f], versions)
        except ImportError_ as e:
            print(f"import_c: {f}: cannot import: {e}", file=sys.stderr)
            bad += 1
            continue
        d = FN_DIR / f
        if a.check:
            for name, text in (("Program.lean", lean), ("ir.ll", ir)):
                p = d / name
                old = p.read_text() if p.exists() else ""
                if old != text:
                    bad += 1
                    diff = list(difflib.unified_diff(old.splitlines(), text.splitlines(),
                                                     f"committed {name}", f"regenerated {name}",
                                                     lineterm="", n=1))
                    print(f"import_c: {f}: {name} differs from what the importer gives now:",
                          file=sys.stderr)
                    print("\n".join(diff[:40]), file=sys.stderr)
            if not bad:
                print(f"import_c: {f}: Program.lean and ir.ll regenerate identically")
        else:
            d.mkdir(parents=True, exist_ok=True)
            (d / "Program.lean").write_text(lean)
            (d / "ir.ll").write_text(ir)
            print(f"import_c: {f}: wrote fn/{f}/Program.lean ({lean.count(chr(10))} lines)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
