#!/usr/bin/env python3
"""Lift bzip2's library to Lean through Clang's LLVM IR (the bridge's lifter).

    python3 bridge/tools/lift_llvm.py FUNC [FUNC...] [--check]
    python3 bridge/tools/lift_llvm.py --all [--check]

Run from any directory, in the project's image (clang and opt 14). For each function of
trial/targets.tsv it compiles the function's file, upstream/FILE.c, with

    clang -O0 -Xclang -disable-O0-optnone -emit-llvm -S
    opt -passes=mem2reg,instnamer,simplifycfg

and writes bridge/fn/FUNC/Lifted.lean (module `fn.FUNC.Lifted`, namespace
`Bzip2.Bridge.Fn.FUNC`) against bridge/Bzip2/Bridge/Semantics.lean:
* `Label`, one constructor per basic block, carrying the block's phi values and the values live
  into it;
* one definition per block, returning the next `Step` (a jump with the values the target's phis
  take on that edge, or the return value);
* `step`, the dispatch, and `lifted E fuel args`, which runs from the entry block;
* `entry E fuel vals`, the same with the arguments as `Val`s, as `Env.call` takes them.

Integers are `Bits N` (a value, the mask of its defined bits, a tag; `i1` included); an operation
that has UB on an undefined bit (a branch, a `select`, a `getelementptr` index, a `switch`) is
monadic, and so is a comparison of pointers, a call of an external function and a call through a
pointer (`Semantics.lean`). The lifter tells the semantics what it cannot know from the values:
which calls are external (not one of the library's functions), which `i8` loads only copy their
value (`loadByte`), and which values flow through a phi.

`--all` also writes bridge/Bzip2/Bridge/Lifted/Globals.lean (every global of the seven objects
of libbz2: tables, strings) and bridge/Bzip2/Bridge/Lifted/Library.lean (the functions linked
to each other through an `Env`).

Each file's header records the SHA-256 of the C file and of the headers it includes, and the
compiler; with --check the files are regenerated in memory and compared, and the check fails if
the sources, the compiler or the lifter changed the output.

The IR subset is what Clang 14 emits for libbz2 at -O0 after mem2reg (see the README). Anything
outside it stops the lift with the offending line: the lifter never guesses a meaning.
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
BRIDGE = PROJECT / "bridge"
FN_DIR = BRIDGE / "fn"
GROUP = 200  # blocks per `Label` inductive (the runtime allows about 240 constructors)
LIB_DIR = BRIDGE / "Bzip2/Bridge/Lifted"
BUILD = BRIDGE / "build"
TARGETS = PROJECT / "trial/targets.tsv"
OBJECTS = ["blocksort", "huffman", "crctable", "randtable", "compress", "decompress", "bzlib"]
HEADERS = ["bzlib.h", "bzlib_private.h"]
PIPELINE = [
    "* pipeline: `clang -O0 -Xclang -disable-O0-optnone -emit-llvm`, then",
    "  `opt -passes=mem2reg,instnamer,simplifycfg`",
]
LEAN_RESERVED = {
    "fun", "let", "if", "then", "else", "do", "match", "with", "def", "end", "in", "at", "by",
    "have", "show", "from", "open", "where", "instance", "structure", "pure", "fuel", "E",
    "step", "lifted", "entry", "Label", "Step", "for", "unless", "return", "mut", "theorem",
    "namespace", "section", "variable", "universe", "import", "deriving", "inductive", "class",
    "abbrev", "example", "set_option", "local", "private", "protected", "partial", "this",
    "Type", "Prop", "Sort", "true", "false", "load", "store", "gep", "add", "sub", "mul", "shl",
    "lshr", "ashr", "ub", "memset", "memcpy", "alloca", "frame", "args", "r", "select", "udiv",
    "urem", "sdiv", "srem", "ptrEq", "ptrNe", "ptrLt", "ptrLe", "ptrtoint", "inttoptr", "callExt",
    "callInd", "loadByte", "loadPtr", "storePtr", "sitofp32", "uitofp32", "sitofp64", "uitofp64",
    "Bits", "Val", "Ptr", "Byte",
}


class LiftError(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# Compiling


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


_ir_cache: dict[str, str] = {}


def compile_ir(obj: str) -> str:
    if obj in _ir_cache:
        return _ir_cache[obj]
    src = PROJECT / "upstream" / f"{obj}.c"
    BUILD.mkdir(parents=True, exist_ok=True)
    raw, clean = BUILD / f"{obj}.ll", BUILD / f"{obj}.clean.ll"
    sh(tool("clang"), "-O0", "-Xclang", "-disable-O0-optnone", "-emit-llvm", "-S", str(src), "-o", str(raw))
    sh(tool("opt"), "-passes=mem2reg,instnamer,simplifycfg", "-S", str(raw), "-o", str(clean))
    _ir_cache[obj] = clean.read_text()
    return _ir_cache[obj]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def provenance(objs: list[str]) -> list[str]:
    clang = sh(tool("clang"), "--version").splitlines()[0].strip()
    out = []
    for o in objs:
        out.append(f"* source: `upstream/{o}.c`, SHA-256 `{sha(PROJECT / 'upstream' / f'{o}.c')}`")
    for h in HEADERS:
        out.append(f"* header: `upstream/{h}`, SHA-256 `{sha(PROJECT / 'upstream' / h)}`")
    out.append(f"* compiler: {clang}")
    return out + PIPELINE


# ---------------------------------------------------------------------------------------------
# Tokens and types

TOKEN = re.compile(r"""\s*(?:
    (?P<str>c"[^"]*")
  | (?P<local>%[-\w.$]+)
  | (?P<global>@[-\w.$]+)
  | (?P<num>-?\d+\.\d+(?:e[+-]?\d+)?|0x[0-9A-Fa-f]+|-?\d+)
  | (?P<word>[A-Za-z_][\w.]*)
  | (?P<punct>\.\.\.|[()\[\]{},*=<>!#:])
)""", re.X)


def tokenize(text: str) -> list[tuple[str, str]]:
    toks, i = [], 0
    text = text.rstrip()
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m or m.end() == i:
            if text[i:].strip() == "":
                break
            raise LiftError(f"cannot tokenize at {text[i:i + 40]!r} in: {text}")
        kind = m.lastgroup
        toks.append((kind, m.group(kind)))
        i = m.end()
    return toks


# Types: ("int", N) | ("ptr", T) | ("arr", n, T) | ("struct", name) | ("lstruct", [T]) |
#        ("fn", R, [T], vararg) | ("float",) | ("double",) | ("void",) | ("label",)


def tstr(t) -> str:
    k = t[0]
    if k == "int":
        return f"i{t[1]}"
    if k == "ptr":
        return tstr(t[1]) + "*"
    if k == "arr":
        return f"[{t[1]} x {tstr(t[2])}]"
    if k == "struct":
        return f"%{t[1]}"
    if k == "fn":
        return f"{tstr(t[1])} ({', '.join(tstr(p) for p in t[2])}{', ...' if t[3] else ''})"
    return k


ARG_ATTRS = {"noundef", "zeroext", "signext", "nonnull", "nocapture", "writeonly", "readonly",
             "immarg", "noalias", "inreg", "returned", "nofree"}


class Parser:
    def __init__(self, text: str, line: str | None = None):
        self.toks = tokenize(text)
        self.i = 0
        self.line = line or text

    def err(self, what: str) -> LiftError:
        return LiftError(f"{what}: {self.line.strip()}")

    def peek(self, k: int = 0):
        j = self.i + k
        return self.toks[j] if j < len(self.toks) else (None, None)

    def next(self):
        t = self.peek()
        if t[0] is None:
            raise self.err("unexpected end of instruction")
        self.i += 1
        return t

    def accept(self, val: str) -> bool:
        if self.peek()[1] == val:
            self.i += 1
            return True
        return False

    def expect(self, val: str):
        t = self.next()
        if t[1] != val:
            raise self.err(f"expected {val!r}, found {t[1]!r}")
        return t

    def done(self) -> bool:
        return self.i >= len(self.toks)

    def word(self) -> str:
        k, v = self.next()
        if k != "word":
            raise self.err(f"expected a keyword, found {v!r}")
        return v

    def skip_attrs(self):
        while True:
            v = self.peek()[1]
            if v in ARG_ATTRS:
                self.i += 1
            elif v in ("align", "dereferenceable", "dereferenceable_or_null"):
                self.i += 1
                if self.accept("("):
                    self.next()
                    self.expect(")")
                else:
                    self.next()
            else:
                return

    def type(self):
        k, v = self.next()
        if k == "word" and re.fullmatch(r"i\d+", v):
            t = ("int", int(v[1:]))
        elif v in ("void", "float", "double", "label"):
            t = (v,)
        elif k == "local":
            t = ("struct", v[1:])
        elif v == "[":
            n = int(self.next()[1])
            self.expect("x")
            el = self.type()
            self.expect("]")
            t = ("arr", n, el)
        elif v == "{":
            fs = []
            if not self.accept("}"):
                fs.append(self.type())
                while self.accept(","):
                    fs.append(self.type())
                self.expect("}")
            t = ("lstruct", fs)
        else:
            raise self.err(f"type not modelled: {v!r}")
        while True:
            if self.accept("*"):
                t = ("ptr", t)
            elif self.peek()[1] == "(":
                self.next()
                ps, va = [], False
                if not self.accept(")"):
                    while True:
                        if self.accept("..."):
                            va = True
                        else:
                            ps.append(self.type())
                            self.skip_attrs()
                        if self.accept(")"):
                            break
                        self.expect(",")
                t = ("fn", t, ps, va)
            else:
                return t

    def value(self, ty):
        """An operand of type `ty`: ("reg", n) | ("glob", n) | ("int", k) | ("float", x) |
        ("bool", b) | ("null",) | ("undef",) | ("gepc", T, base, [idx...]) | ("castc", v)."""
        k, v = self.next()
        if k == "local":
            return ("reg", v[1:])
        if k == "global":
            return ("glob", v[1:])
        if k == "num":
            if ty[0] in ("float", "double"):
                return ("float", float(v) if not v.startswith("0x") else v)
            if "." in v or v.startswith("0x"):
                raise self.err(f"integer constant {v}")
            return ("int", int(v))
        if v in ("true", "false"):
            return ("bool", v == "true")
        if v == "null":
            return ("null",)
        if v in ("undef", "poison"):
            return ("undef",)
        if v == "zeroinitializer":
            return ("zero",)
        if v == "getelementptr":
            inb = self.accept("inbounds")
            self.expect("(")
            st = self.type()
            self.expect(",")
            bt = self.type()
            base = self.value(bt)
            idx = []
            while self.accept(","):
                it = self.type()
                idx.append((it, self.value(it)))
            self.expect(")")
            return ("gepc", st, base, idx, inb)
        if v in ("bitcast",):
            self.expect("(")
            ft = self.type()
            inner = self.value(ft)
            self.expect("to")
            self.type()
            self.expect(")")
            return inner
        raise self.err(f"operand not modelled: {v!r}")

    def typed_value(self):
        t = self.type()
        self.skip_attrs()
        return t, self.value(t)


# ---------------------------------------------------------------------------------------------
# The module: struct layouts, globals, functions


@dataclass
class Instr:
    dest: str | None
    op: str
    text: str
    ty: object = None  # result type, or the operand type for store/icmp/...
    args: list = field(default_factory=list)  # operands: (type, value)
    extra: dict = field(default_factory=dict)


@dataclass
class BasicBlock:
    name: str
    phis: list[Instr] = field(default_factory=list)
    body: list[Instr] = field(default_factory=list)
    term: Instr | None = None


@dataclass
class Func:
    name: str
    obj: str
    ret: object
    params: list[tuple[str, object]]
    blocks: list[BasicBlock]
    ir: str


@dataclass
class GlobalVar:
    name: str  # the IR name
    obj: str
    linkage: str
    constant: bool
    ty: object
    init: object  # None for an external declaration


class Module:
    def __init__(self, obj: str, ir: str):
        self.obj, self.ir = obj, ir
        self.structs: dict[str, list] = {}
        self.globals: dict[str, GlobalVar] = {}
        self.fn_names: set[str] = set()
        self.defined: dict[str, str] = {}  # function -> its define text
        self.linkage: dict[str, str] = {}
        for line in ir.splitlines():
            m = re.match(r"^%([\w.]+) = type (.*)$", line)
            if m:
                if m.group(2).strip() == "opaque":
                    self.structs[m.group(1)] = None
                else:
                    self.structs[m.group(1)] = Parser(m.group(2)).type()[1]
                continue
            m = re.match(r"^@([\w.]+) = (.*)$", line)
            if m:
                self.parse_global(m.group(1), m.group(2), line)
                continue
            m = re.match(r"^(define|declare) (.*?)@([\w.]+)\(", line)
            if m:
                self.fn_names.add(m.group(3))
                self.linkage[m.group(3)] = "internal" if " internal " in f" {m.group(2)}" else "external"
        for m in re.finditer(r"^define [^@]*@([\w.]+)\(.*?^\}", ir, re.M | re.S):
            self.defined[m.group(1)] = m.group(0)

    def parse_global(self, name: str, rest: str, line: str):
        rest = re.sub(r",\s*align \d+\s*$", "", rest)
        p = Parser(rest, line)
        linkage, extern, const = "external", False, False
        while True:
            w = p.peek()[1]
            if w in ("private", "internal"):
                linkage = "internal"
            elif w == "external":
                extern = True
            elif w in ("constant", "global"):
                p.next()
                const = w == "constant"
                break
            elif w not in ("dso_local", "unnamed_addr", "local_unnamed_addr"):
                raise LiftError(f"global not modelled: {line}")
            p.next()
        ty = p.type()
        init = None if extern else self.parse_init(p, ty)
        self.globals[name] = GlobalVar(name, self.obj, "extern" if extern else linkage, const, ty, init)

    def parse_init(self, p: Parser, ty):
        """A constant initializer of type `ty`, as a tree: ("int", w, k) | ("ptr", value) |
        ("arr", [..]) | ("struct", [..]) | ("zero", ty) | ("bytes", [k...])."""
        k, v = p.peek()
        if v == "zeroinitializer":
            p.next()
            return ("zero", ty)
        if ty[0] == "int":
            val = p.value(ty)
            if val[0] != "int":
                raise p.err("integer initializer")
            return ("int", ty[1], val[1])
        if ty[0] == "ptr":
            return ("ptr", p.value(ty))
        if ty[0] == "arr" and k == "str":
            return ("bytes", decode_cstring(v))
        if ty[0] == "arr":
            p.expect("[")
            items = []
            while True:
                et = p.type()
                items.append(self.parse_init(p, et))
                if not p.accept(","):
                    break
            p.expect("]")
            return ("arr", items)
        raise p.err(f"initializer of type {tstr(ty)} not modelled")

    # layout (x86-64)
    def size_align(self, t) -> tuple[int, int]:
        k = t[0]
        if k == "int":
            if t[1] == 1:
                return 1, 1
            if t[1] % 8:
                raise LiftError(f"in-memory type i{t[1]} not modelled")
            return t[1] // 8, t[1] // 8
        if k in ("ptr",):
            return 8, 8
        if k == "float":
            return 4, 4
        if k == "double":
            return 8, 8
        if k == "arr":
            s, a = self.size_align(t[2])
            return t[1] * s, a
        if k in ("struct", "lstruct"):
            fields = self.structs.get(t[1]) if k == "struct" else t[1]
            if fields is None:
                raise LiftError(f"layout of opaque struct %{t[1]}")
            off, al = 0, 1
            for f in fields:
                s, a = self.size_align(f)
                off = (off + a - 1) // a * a + s
                al = max(al, a)
            return (off + al - 1) // al * al, al
        raise LiftError(f"layout of {tstr(t)} not modelled")

    def field_offset(self, t, i: int) -> tuple[int, object]:
        fields = self.structs.get(t[1]) if t[0] == "struct" else t[1]
        off = 0
        for j, f in enumerate(fields):
            s, a = self.size_align(f)
            off = (off + a - 1) // a * a
            if j == i:
                return off, f
            off += s
        raise LiftError(f"field {i} of {tstr(t)}")

    def glob_name(self, name: str) -> str:
        """The name the Lean code gives a global: `file.c:name` for a file's private ones."""
        g = self.globals.get(name)
        if g is not None and g.linkage == "internal":
            return f"{self.obj}.c:{name}"
        return name


def decode_cstring(lit: str) -> list[int]:
    body = lit[2:-1]
    out, i = [], 0
    while i < len(body):
        if body[i] == "\\":
            out.append(int(body[i + 1:i + 3], 16))
            i += 3
        else:
            out.append(ord(body[i]))
            i += 1
    return out


def strip_meta(line: str) -> str:
    line = re.sub(r",\s*!\S+\s+!\d+", "", line)
    line = re.sub(r"\s+#\d+\s*$", "", line)
    return line.split(";")[0].rstrip()


def parse_func(mod: Module, name: str) -> Func:
    text = mod.defined.get(name)
    if text is None:
        raise LiftError(f"no definition of @{name} in upstream/{mod.obj}.c's IR")
    head, body = text.split("{\n", 1)
    m = re.match(r"^define (.*?)@[\w.]+\((.*)\)[^(]*$", head.strip())
    if not m:
        raise LiftError(f"cannot read the definition of @{name}: {head}")
    p = Parser(m.group(1), head)
    while p.peek()[1] in ("dso_local", "internal", "zeroext", "signext", "noundef", "noalias"):
        p.next()
    ret = p.type()
    params = []
    if m.group(2).strip():
        p = Parser(m.group(2), head)
        while True:
            t = p.type()
            p.skip_attrs()
            k, v = p.next()
            if k != "local":
                raise p.err("unnamed parameter")
            params.append((v[1:], t))
            if not p.accept(","):
                break
    blocks: list[BasicBlock] = []
    lines = body.rsplit("}", 1)[0].splitlines()
    joined: list[str] = []
    for raw in lines:
        line = strip_meta(raw)
        if not line.strip():
            continue
        if joined and joined[-1].lstrip().startswith(("switch", "%")) and "switch" in joined[-1] \
                and joined[-1].count("[") > joined[-1].count("]"):
            joined[-1] += " " + line.strip()
            continue
        joined.append(line)
    for line in joined:
        lab = re.match(r"^([\w.]+):", line)
        if lab:
            blocks.append(BasicBlock(lab.group(1)))
            continue
        if not blocks:
            blocks.append(BasicBlock("entry"))
        ins = parse_instr(mod, line.strip())
        b = blocks[-1]
        if ins.op == "phi":
            b.phis.append(ins)
        elif ins.op in ("br", "ret", "switch", "unreachable"):
            b.term = ins
        else:
            b.body.append(ins)
    return Func(name, mod.obj, ret, params, blocks, text)


CASTS = {"sext", "zext", "trunc", "bitcast", "ptrtoint", "inttoptr", "sitofp", "uitofp", "fpext",
         "fptrunc", "fptosi", "fptoui"}
INT_BINOPS = {"add", "sub", "mul", "shl", "lshr", "ashr", "and", "or", "xor", "udiv", "sdiv",
              "urem", "srem"}
FP_BINOPS = {"fadd", "fsub", "fmul", "fdiv"}


def parse_instr(mod: Module, line: str) -> Instr:
    dest = None
    m = re.match(r"^%([-\w.$]+) = (.*)$", line)
    rest = line
    if m:
        dest, rest = m.group(1), m.group(2)
    p = Parser(rest, line)
    op = p.word()
    if op == "phi":
        ty = p.type()
        inc = []
        while True:
            p.expect("[")
            v = p.value(ty)
            p.expect(",")
            k, b = p.next()
            if k != "local":
                raise p.err("phi predecessor")
            p.expect("]")
            inc.append((v, b[1:]))
            if not p.accept(","):
                break
        return Instr(dest, op, line, ty, extra={"incoming": inc})
    if op == "icmp":
        pred = p.word()
        ty = p.type()
        a = p.value(ty)
        p.expect(",")
        b = p.value(ty)
        return Instr(dest, op, line, ty, [(ty, a), (ty, b)], {"pred": pred})
    if op in INT_BINOPS or op in FP_BINOPS:
        flags = []
        while p.peek()[1] in ("nsw", "nuw", "exact"):
            flags.append(p.next()[1])
        if "exact" in flags:
            raise p.err("`exact` is not modelled")
        ty = p.type()
        a = p.value(ty)
        p.expect(",")
        b = p.value(ty)
        return Instr(dest, op, line, ty, [(ty, a), (ty, b)], {"nsw": "nsw" in flags, "nuw": "nuw" in flags})
    if op in CASTS:
        ft = p.type()
        v = p.value(ft)
        p.expect("to")
        tt = p.type()
        return Instr(dest, op, line, tt, [(ft, v)])
    if op == "select":
        ct, c = p.typed_value()
        p.expect(",")
        at, a = p.typed_value()
        p.expect(",")
        bt, b = p.typed_value()
        return Instr(dest, op, line, at, [(ct, c), (at, a), (bt, b)])
    if op == "getelementptr":
        inb = p.accept("inbounds")
        st = p.type()
        p.expect(",")
        bt, base = p.typed_value()
        idx = []
        while p.accept(","):
            idx.append(p.typed_value())
        return Instr(dest, op, line, ("ptr", None), [(bt, base)] + idx, {"src": st, "inbounds": inb})
    if op == "load":
        ty = p.type()
        p.expect(",")
        pt, ptr = p.typed_value()
        align = 1
        if p.accept(","):
            p.expect("align")
            align = int(p.next()[1])
        return Instr(dest, op, line, ty, [(pt, ptr)], {"align": align})
    if op == "store":
        vt, v = p.typed_value()
        p.expect(",")
        pt, ptr = p.typed_value()
        align = 1
        if p.accept(","):
            p.expect("align")
            align = int(p.next()[1])
        return Instr(None, op, line, vt, [(vt, v), (pt, ptr)], {"align": align})
    if op == "alloca":
        ty = p.type()
        align = 1
        if p.accept(","):
            if p.peek()[1] != "align":
                raise p.err("alloca with a count")
            p.expect("align")
            align = int(p.next()[1])
        return Instr(dest, op, line, ("ptr", ty), [], {"alloc": ty, "align": align})
    if op == "call":
        while p.peek()[1] in ("noundef", "zeroext", "signext", "noalias", "nonnull"):
            p.next()
        rt = p.type()
        fty = None
        if rt[0] == "fn":
            fty, rt = rt, rt[1]
        k, callee = p.next()
        if k not in ("global", "local"):
            raise p.err("callee")
        p.expect("(")
        args = []
        if not p.accept(")"):
            while True:
                args.append(p.typed_value())
                if p.accept(")"):
                    break
                p.expect(",")
        return Instr(dest, op, line, rt, args,
                     {"callee": callee[1:], "indirect": k == "local", "fty": fty})
    if op == "br":
        if p.accept("label"):
            return Instr(None, op, line, extra={"targets": [p.next()[1][1:]]})
        ct, c = p.typed_value()
        p.expect(",")
        p.expect("label")
        t1 = p.next()[1][1:]
        p.expect(",")
        p.expect("label")
        t2 = p.next()[1][1:]
        return Instr(None, op, line, args=[(ct, c)], extra={"targets": [t1, t2]})
    if op == "switch":
        ty, v = p.typed_value()
        p.expect(",")
        p.expect("label")
        default = p.next()[1][1:]
        p.expect("[")
        cases = []
        while not p.accept("]"):
            ct, cv = p.typed_value()
            p.expect(",")
            p.expect("label")
            cases.append((cv, p.next()[1][1:]))
        return Instr(None, op, line, ty, [(ty, v)],
                     {"default": default, "cases": cases, "targets": [t for _, t in cases] + [default]})
    if op == "ret":
        ty = p.type()
        if ty == ("void",):
            return Instr(None, op, line, ty)
        return Instr(None, op, line, ty, [(ty, p.value(ty))])
    if op == "unreachable":
        return Instr(None, op, line, extra={"targets": []})
    raise LiftError(f"instruction not in the modelled subset: {line}")


# ---------------------------------------------------------------------------------------------
# Liveness


def regs(v) -> list[str]:
    if v is None:
        return []
    if v[0] == "reg":
        return [v[1]]
    if v[0] == "gepc":
        return regs(v[2]) + [r for _, x in v[3] for r in regs(x)]
    return []


def uses(ins: Instr) -> list[str]:
    return [r for _, v in ins.args for r in regs(v)]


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
                for ph in s.phis:
                    for v, pred in ph.extra["incoming"]:
                        if pred == b.name:
                            out |= set(regs(v))
            new = gen[b.name] | (out - kill[b.name])
            if new != live_in[b.name]:
                live_in[b.name], changed = new, True
    return {k: sorted(v, key=lambda x: index.get(x, 1 << 30)) for k, v in live_in.items()}


# ---------------------------------------------------------------------------------------------
# Emitting Lean


def ident(name: str) -> str:
    s = re.sub(r"[^\w]", "_", name)
    if not s[0].isalpha() or s in LEAN_RESERVED:
        s = "x" + s if s[0] == "_" else "x_" + s
    return s


def copy_only_loads(f: Func) -> set[str]:
    """The `i8` loads whose value is only ever stored (as the value stored, not as the address):
    they may load a byte of a stored pointer, which the store then puts back (`loadByte`); every
    other `i8` load is an integer load (UB on a pointer's byte)."""
    uses: dict[str, list[str]] = {}
    for b in f.blocks:
        for ins in b.phis:
            for v, _ in ins.extra["incoming"]:
                for r in regs(v):
                    uses.setdefault(r, []).append("phi")
        for ins in b.body + ([b.term] if b.term else []):
            for k, (_, v) in enumerate(ins.args):
                for r in regs(v):
                    uses.setdefault(r, []).append("stored" if ins.op == "store" and k == 0 else ins.op)
    return {i.dest for b in f.blocks for i in b.body
            if i.op == "load" and i.ty == ("int", 8) and i.dest and uses.get(i.dest)
            and all(u == "stored" for u in uses[i.dest])}


def library_functions() -> set[str]:
    """The names of the library's 64 functions: a call of any other function is external."""
    return {fn for fn, _ in targets()}


def lean_ty(t) -> str:
    k = t[0]
    if k == "byte":
        return "Byte"
    if k == "int":
        return f"Bits {t[1]}"
    if k == "ptr":
        return "Ptr"
    if k == "float":
        return "Bits 32"
    if k == "double":
        return "Bits 64"
    if k == "void":
        return "Unit"
    raise LiftError(f"type of a value not modelled: {tstr(t)}")


class Emitter:
    def __init__(self, mod: Module, f: Func, fn_index: dict[str, Module]):
        self.mod, self.f, self.fn_index = mod, f, fn_index
        self.pre: list[tuple[str, str]] = []  # (name, monadic expression) to bind before the instruction
        self.copy_only = copy_only_loads(f)

    def glob(self, name: str) -> str:
        if name in self.mod.fn_names:
            return f'(Ptr.fn "{name}")'
        if name not in self.mod.globals:
            raise LiftError(f"@{name} is neither a global nor a function of {self.mod.obj}.c")
        return f'(E.glob "{self.mod.glob_name(name)}")'

    def operand(self, ty, v) -> str:
        k = v[0]
        if k == "reg":
            return ident(v[1])
        if k == "glob":
            return self.glob(v[1])
        if k == "bool":
            if ty != ("int", 1):
                raise LiftError(f"boolean constant of type {tstr(ty)}")
            return "(Bits.ofBool true)" if v[1] else "(Bits.ofBool false)"
        if k == "int":
            if ty == ("int", 1):
                return "(Bits.ofBool true)" if v[1] else "(Bits.ofBool false)"
            if ty[0] != "int":
                raise LiftError(f"integer constant of type {tstr(ty)}")
            if v[1] >= 0:
                return f"(Bits.ofBitVec ({v[1]} : BitVec {ty[1]}))"
            return f"(Bits.ofBitVec (BitVec.ofInt {ty[1]} ({v[1]})))"
        if k == "null":
            return "Ptr.null"
        if k == "undef":
            if ty[0] == "int":
                return f"(Bits.undef (E.arb {ty[1]}))"
            raise LiftError(f"undef of type {tstr(ty)}")
        if k == "float":
            if not isinstance(v[1], float):
                raise LiftError(f"hexadecimal float constant {v[1]}")
            fn = "ofFloat32" if ty == ("float",) else "ofFloat"
            return f"(Bits.{fn} {v[1]!r})"
        if k == "gepc":
            _, st, base, idx, inb = v
            if base[0] != "glob" or any(x[0] != "int" for _, x in idx):
                raise LiftError(f"constant getelementptr not modelled: {v}")
            off, _ = self.offsets(st, [(t, x) for t, x in idx])
            total = sum(int(o) for o in off)
            g = self.mod.globals[base[1]]
            size = self.mod.size_align(g.ty)[0]
            if not (0 <= total <= size):
                raise LiftError(f"constant getelementptr out of @{base[1]}")
            if total:
                raise LiftError(f"constant getelementptr with a nonzero offset into @{base[1]}")
            return self.glob(base[1])
        raise LiftError(f"operand not modelled: {v}")

    def bitvec(self, ty, v) -> str:
        """An integer constant as a Lean `BitVec`."""
        if v[0] != "int" or ty[0] != "int":
            raise LiftError(f"switch case {v}")
        return f"({v[1]} : BitVec {ty[1]})" if v[1] >= 0 else f"(BitVec.ofInt {ty[1]} ({v[1]}))"

    def offsets(self, src, idx, dest: str | None = None) -> tuple[list[str], object]:
        """The byte offset each index of a getelementptr adds, as Lean `Int` expressions. A
        variable index is bound first (`Bits.index`: UB if a bit of it is undefined)."""
        out = []
        size = self.mod.size_align(src)[0]
        t = src
        for n, (it, iv) in enumerate(idx):
            if n > 0:
                if t[0] == "arr":
                    t = t[2]
                    size = self.mod.size_align(t)[0]
                elif t[0] in ("struct", "lstruct"):
                    if iv[0] != "int":
                        raise LiftError("variable struct index")
                    off, t = self.mod.field_offset(t, iv[1])
                    out.append(str(off))
                    continue
                else:
                    raise LiftError(f"getelementptr into {tstr(t)}")
            if iv[0] == "int":
                out.append(str(iv[1] * size))
            elif iv[0] == "reg":
                if it[0] != "int":
                    raise LiftError("getelementptr index type")
                name = f"{ident(dest)}_ix{n}" if dest else f"ix{n}"
                self.pre.append((name, f"{ident(iv[1])}.index"))
                out.append(name if size == 1 else f"{name} * {size}")
            else:
                raise LiftError(f"getelementptr index {iv}")
        return out, t

    def val_of(self, ty, x: str) -> str:
        """The `Val` of a Lean value of IR type `ty`."""
        k = ty[0]
        if k == "int":
            return f".int {ty[1]} {x}"
        if k == "ptr":
            return f".ptr {x}"
        if k == "float":
            return f".f32 {x}"
        if k == "double":
            return f".f64 {x}"
        raise LiftError(f"call argument of type {tstr(ty)}")

    def from_val(self, ty) -> str:
        k = ty[0]
        if k == "int":
            return f"Val.asInt {ty[1]}"
        if k == "ptr":
            return "Val.asPtr"
        if k == "float":
            return "Val.asF32"
        if k == "double":
            return "Val.asF64"
        raise LiftError(f"call result of type {tstr(ty)}")

    def expr(self, ins: Instr) -> tuple[bool, str]:
        """(monadic?, Lean expression) for a non-phi, non-terminator instruction."""
        op, ty = ins.op, ins.ty
        o = self.operand
        if op == "icmp":
            (at, av), (_, bv) = ins.args
            a, b = o(at, av), o(at, bv)
            pred = ins.extra["pred"]
            if at[0] == "ptr":
                # a comparison of pointers: monadic (a dead pointer, one without provenance or an
                # invalid one may only be copied: `==` and `!=` read `E.quirks`, which can define
                # the dead pointer's), and a relational one needs one object
                table = {"eq": f"ptrEq E {a} {b}", "ne": f"ptrNe E {a} {b}", "slt": f"ptrLt {a} {b}",
                         "ult": f"ptrLt {a} {b}", "sle": f"ptrLe {a} {b}", "ule": f"ptrLe {a} {b}",
                         "sgt": f"ptrLt {b} {a}", "ugt": f"ptrLt {b} {a}", "sge": f"ptrLe {b} {a}",
                         "uge": f"ptrLe {b} {a}"}
                if pred not in table:
                    raise LiftError(f"icmp predicate {pred}")
                return True, table[pred]
            table = {"eq": f"(Bits.eq {a} {b})", "ne": f"(Bits.ne {a} {b})",
                     "slt": f"(Bits.slt {a} {b})", "sle": f"(Bits.sle {a} {b})",
                     "sgt": f"(Bits.slt {b} {a})", "sge": f"(Bits.sle {b} {a})",
                     "ult": f"(Bits.ult {a} {b})", "ule": f"(Bits.ule {a} {b})",
                     "ugt": f"(Bits.ult {b} {a})", "uge": f"(Bits.ule {b} {a})"}
            if pred not in table:
                raise LiftError(f"icmp predicate {pred}")
            return False, table[pred]
        if op in INT_BINOPS:
            (at, av), (_, bv) = ins.args
            a, b = o(at, av), o(at, bv)
            if op in ("add", "sub", "mul", "shl"):
                if at == ("int", 1):
                    raise LiftError(f"{op} on i1: {ins.text}")
                return True, f"{op} {str(ins.extra['nsw']).lower()} {str(ins.extra['nuw']).lower()} {a} {b}"
            if op in ("lshr", "ashr", "udiv", "sdiv", "urem", "srem"):
                if at == ("int", 1):
                    raise LiftError(f"{op} on i1: {ins.text}")
                return True, f"{op} {a} {b}"
            return False, {"and": f"({a} &&& {b})", "or": f"({a} ||| {b})", "xor": f"({a} ^^^ {b})"}[op]
        if op in FP_BINOPS:
            (at, av), (_, bv) = ins.args
            sym = {"fadd": "+", "fsub": "-", "fmul": "*", "fdiv": "/"}[op]
            width = 32 if at == ("float",) else 64
            div = "true" if op == "fdiv" else "false"
            return True, f"fp{width} {div} (· {sym} ·) {o(at, av)} {o(at, bv)}"
        if op in CASTS:
            ((ft, fv),) = ins.args
            a = o(ft, fv)
            if op == "bitcast":
                if ft[0] == "ptr" and ty[0] == "ptr":
                    return False, a
                if lean_ty(ft) == lean_ty(ty) and lean_ty(ty).startswith("Bits "):
                    return False, f"(Bits.bitcast {a})"
                raise LiftError(f"unsupported bitcast: {ins.text}")
            if op == "ptrtoint":
                return True, f"ptrtoint E {ty[1]} {a}"
            if op == "inttoptr":
                if ft[0] != "int" or ty[0] != "ptr":
                    raise LiftError(ins.text)
                return True, f"inttoptr {a}"
            if op in ("sext", "zext", "trunc"):
                if ft[0] != "int" or ty[0] != "int":
                    raise LiftError(ins.text)
                fn = {"sext": "signExtend", "zext": "setWidth", "trunc": "setWidth"}[op]
                return False, f"({a}.{fn} {ty[1]})"
            if op in ("sitofp", "uitofp") and ft[0] == "int" and ty[0] in ("float", "double"):
                return False, f"{op[:-2]}fp{32 if ty[0] == 'float' else 64} {a}"
            if op == "fpext" and ft == ("float",) and ty == ("double",):
                return False, f"fpext {a}"
            if op == "fptrunc" and ft == ("double",) and ty == ("float",):
                return False, f"fptrunc {a}"
            raise LiftError(f"cast not modelled: {ins.text}")
        if op == "select":
            (ct, cv), (at, av), (_, bv) = ins.args
            sel = "Bits.select" if at[0] == "int" else "select"
            return True, f"{sel} {o(ct, cv)} {o(at, av)} {o(at, bv)}"
        if op == "getelementptr":
            (bt, bv), idx = ins.args[0], ins.args[1:]
            offs, _ = self.offsets(ins.extra["src"], idx, ins.dest)
            offs = [x for x in offs if x != "0"]
            return True, f"gep {o(bt, bv)} [{', '.join(offs)}]"
        if op == "load":
            ((pt, pv),) = ins.args
            al = ins.extra["align"]
            if ty == ("int", 8) and ins.dest in self.copy_only:
                return True, f"loadByte {o(pt, pv)} {al}"
            if ty[0] == "int" and ty[1] % 8 == 0:
                return True, f"load {ty[1]} {o(pt, pv)} {al}"
            if ty[0] == "ptr":
                return True, f"loadPtr {o(pt, pv)} {al}"
            raise LiftError(f"load of {tstr(ty)}: {ins.text}")
        if op == "store":
            (vt, vv), (pt, pv) = ins.args
            al = ins.extra["align"]
            if vv[0] == "reg" and vv[1] in self.copy_only:
                return True, f"storeByte {o(vt, vv)} {o(pt, pv)} {al}"
            if vt[0] == "int" and vt[1] % 8 == 0:
                return True, f"store {o(vt, vv)} {o(pt, pv)} {al}"
            if vt[0] == "ptr":
                return True, f"storePtr {o(vt, vv)} {o(pt, pv)} {al}"
            raise LiftError(f"store of {tstr(vt)}: {ins.text}")
        if op == "alloca":
            if ins.extra["align"] > 16:
                raise LiftError(f"alloca aligned beyond 16: {ins.text}")
            return True, f"alloca E {self.mod.size_align(ins.extra['alloc'])[0]}"
        if op == "call":
            callee = ins.extra["callee"]
            if callee.startswith("llvm."):
                if re.fullmatch(r"llvm\.memset\.p0i8\.i64", callee):
                    (pt, pv), (vt, vv), (nt, nv), _ = ins.args
                    return True, f"memset {o(pt, pv)} {o(vt, vv)} {o(nt, nv)}"
                if re.fullmatch(r"llvm\.memcpy\.p0i8\.p0i8\.i64", callee):
                    (dt, dv), (st, sv), (nt, nv), _ = ins.args
                    return True, f"memcpy {o(dt, dv)} {o(st, sv)} {o(nt, nv)}"
                raise LiftError(f"intrinsic not modelled: {ins.text}")
            args = "[" + ", ".join(self.val_of(t, o(t, v)) for t, v in ins.args) + "]"
            if ins.extra["indirect"]:
                call = f"callInd E {ident(callee)} {args}"
            else:
                if callee not in self.mod.fn_names:
                    raise LiftError(f"call of @{callee}, which is not a function")
                # the library's own functions are called as they are (undefined bits may be
                # passed on); any other is external: its arguments must be defined
                fn = "E.call" if callee in library_functions() else "callExt E"
                call = f'{fn} "{callee}" {args}'
            if ty == ("void",):
                return True, call
            return True, f"{call} >>= {self.from_val(ty)}"
        raise LiftError(f"not modelled: {ins.text}")

    def emit(self) -> str:
        f = self.f
        live = liveness(f)
        env_ty = {p: t for p, t in f.params}
        for b in f.blocks:
            for i in b.phis + b.body:
                if i.dest:
                    env_ty[i.dest] = i.ty if i.op != "icmp" else ("int", 1)
        for b in f.blocks:
            for i in b.body:
                if i.op == "getelementptr" and i.dest:
                    env_ty[i.dest] = ("ptr", None)
                if i.op == "call" and i.dest and i.ty == ("void",):
                    raise LiftError(f"void call with a result: {i.text}")
        for v in self.copy_only:
            env_ty[v] = ("byte",)
        names = {}
        for v in env_ty:
            n = ident(v)
            if n in names and names[n] != v:
                raise LiftError(f"%{v} and %{names[n]} get the same Lean name {n}")
            names[n] = v
        labels = {}
        for b in f.blocks:
            n = ident(b.name)
            if n in labels:
                raise LiftError(f"blocks {b.name} and {labels[n]} get the same Lean name")
            labels[n] = b.name
        by = {b.name: b for b in f.blocks}
        params_of = {b.name: [p.dest for p in b.phis] + live[b.name] for b in f.blocks}
        ret = paren(lean_ty(f.ret))
        has_alloca = any(i.op == "alloca" for b in f.blocks for i in b.body)
        # The runtime caps an inductive at about 240 constructors: past GROUP blocks, `Label`
        # has one constructor per group of GROUP blocks, each an inductive of its own.
        groups = [f.blocks[k:k + GROUP] for k in range(0, len(f.blocks), GROUP)]
        self.group_of = {b.name: (k if len(groups) > 1 else None) for k, g in enumerate(groups) for b in g}
        out = []
        if any(len(b.body) > 150 for b in f.blocks):
            out += ["set_option maxRecDepth 100000", "set_option maxHeartbeats 4000000", ""]
        for k, g in enumerate(groups):
            lname = f"Label{k}" if len(groups) > 1 else "Label"
            if len(groups) > 1:
                out.append(f"/-- Blocks {k * GROUP} to {k * GROUP + len(g) - 1} of `{f.name}`, each with the "
                           "values it takes. -/")
            else:
                out += [f"/-- The basic blocks of `{f.name}`, each with the values it takes: its phis, then",
                        "the values live into it. -/"]
            out.append(f"inductive {lname} where")
            for b in g:
                ps = [f"({ident(v)} : {lean_ty(env_ty[v])})" for v in params_of[b.name]]
                out += wrap(f"  | {ident(b.name)}", ps, "", indent=6)
            out.append("")
        if len(groups) > 1:
            out.append(f"/-- The basic blocks of `{f.name}`, by group. -/")
            out.append("inductive Label where")
            for k in range(len(groups)):
                out.append(f"  | g{k} (l : Label{k})")
            out.append("")
        for b in f.blocks:
            ps = ["(E : Env)"] + [f"({ident(v)} : {lean_ty(env_ty[v])})" for v in params_of[b.name]]
            out.append(f"/-- Block `{b.name}`. -/")
            out += wrap(f"def {ident(b.name)}", ps, f": M (Step Label {ret}) := do")
            for ins in b.body:
                self.pre = []
                monadic, e = self.expr(ins)
                for pname, prhs in self.pre:
                    out += wrap(f"  let {pname} ←", prhs.split(" "), "", indent=4, glue=True)
                if ins.dest:
                    out += wrap(f"  let {ident(ins.dest)} {'←' if monadic else ':='}", e.split(" "), "",
                                indent=4, glue=True)
                elif ins.op == "call":
                    out += wrap("  let _ ←", e.split(" "), "", indent=4)
                else:
                    out += wrap(" ", e.split(" "), "", indent=4, glue=True)
            out += self.terminator(b, by, live)
            out.append("")
        for k, g in enumerate(groups):
            sname, lname = (f"step{k}", f"Label{k}") if len(groups) > 1 else ("step", "Label")
            out.append(f"/-- One block of `{f.name}`. -/")
            out.append(f"def {sname} (E : Env) : {lname} → M (Step Label {ret})")
            for b in g:
                vs = [ident(v) for v in params_of[b.name]]
                out += wrap(f"  | .{ident(b.name)}", vs + ["=>", ident(b.name), "E"] + vs, "", indent=6)
            out.append("")
        if len(groups) > 1:
            out.append(f"/-- One block of `{f.name}`. -/")
            out.append(f"def step (E : Env) : Label → M (Step Label {ret})")
            for k in range(len(groups)):
                out.append(f"  | .g{k} l => step{k} E l")
            out.append("")
        entry = f.blocks[0]
        ps = [f"({ident(p)} : {lean_ty(t)})" for p, t in f.params]
        out.append(f"/-- `{f.name}`, lifted: run from the entry block with `fuel` block steps.")
        if has_alloca:
            out.append("Its stack objects die when it returns. -/")
        else:
            out[-1] += " -/"
        out += wrap("def lifted", ["(E : Env)", "(fuel : Nat)"] + ps, f": M {ret} :=")
        start = ["Step.run", "(step E)", "fuel"] + self.label(entry.name, [ident(v) for v in params_of[entry.name]]).split(" ")
        if has_alloca:
            start = ["frame", "<|"] + start
        out += wrap(" ", start, "", indent=4)
        out.append("")
        out.append(f"/-- `{f.name}` as `Env.call` calls it: the arguments and result as `Val`s. -/")
        out.append("def entry (E : Env) (fuel : Nat) : List Val → M Val")
        if f.params:
            pat = [f"a{k}" for k in range(len(f.params))]
            out.append(f"  | [{', '.join(pat)}] => do")
        else:
            out.append("  | [] => do")
        conv = [f"(← {self.from_val(t)} a{k})" for k, (_, t) in enumerate(f.params)]
        out += wrap("    let r ←", ["lifted", "E", "fuel"] + conv, "", indent=6)
        out.append(f"    pure ({'Val.void' if f.ret == ('void',) else self.val_of(f.ret, 'r')})")
        out.append(f'  | _ => ub "{f.name}: wrong arguments"')
        return "\n".join(out)

    def phi_operand(self, ty, v) -> str:
        """A phi copies the incoming register on this edge, including its mask and tag."""
        x = self.operand(ty, v)
        return f"(Bits.phi {x})" if v[0] == "reg" and ty[0] == "int" else x

    def jump(self, src: str, tgt: str, by, live) -> str:
        s = by[tgt]
        args = []
        for ph in s.phis:
            inc = {self.phi_operand(ph.ty, v) for v, pred in ph.extra["incoming"] if pred == src}
            if len(inc) != 1:
                raise LiftError(f"phi %{ph.dest} has {len(inc)} values from {src}")
            args.append(inc.pop())
        args += [ident(v) for v in live[tgt]]
        return f".jump {self.label(tgt, args)}"

    def label(self, tgt: str, args: list[str]) -> str:
        """The `Label` of block `tgt` with the values `args`, as a Lean term."""
        t = f".{ident(tgt)}" if not args else f"(.{ident(tgt)} {' '.join(args)})"
        g = self.group_of[tgt]
        return t if g is None else f"(.g{g} {t})"

    def terminator(self, b: BasicBlock, by, live) -> list[str]:
        t = b.term
        if t is None:
            raise LiftError(f"block {b.name} has no terminator")
        if t.op == "ret":
            if not t.args:
                return ["  pure (.ret ())"]
            ((rt, rv),) = t.args
            return [f"  pure (.ret {self.operand(rt, rv)})"]
        if t.op == "unreachable":
            return ['  ub "unreachable"']
        if t.op == "br":
            tg = t.extra["targets"]
            if len(tg) == 1:
                return wrap("  pure (", self.jump(b.name, tg[0], by, live).split(" "), "", indent=4,
                            glue=True, close=")")
            (ct, cv), = t.args
            out = [f"  if (← {self.operand(ct, cv)}.branch) then"]
            out += wrap("    pure (", self.jump(b.name, tg[0], by, live).split(" "), "", indent=6,
                        glue=True, close=")")
            out.append("  else")
            out += wrap("    pure (", self.jump(b.name, tg[1], by, live).split(" "), "", indent=6,
                        glue=True, close=")")
            return out
        if t.op == "switch":
            (st, sv), = t.args
            out = [f"  let swv ← {self.operand(st, sv)}.switch"]
            for k, (cv, tgt) in enumerate(t.extra["cases"]):
                kw = "if" if k == 0 else "else if"
                out.append(f"  {kw} swv == {self.bitvec(st, cv)} then")
                out += wrap("    pure (", self.jump(b.name, tgt, by, live).split(" "), "", indent=6,
                            glue=True, close=")")
            out.append("  else")
            out += wrap("    pure (", self.jump(b.name, t.extra["default"], by, live).split(" "), "",
                        indent=6, glue=True, close=")")
            return out
        raise LiftError(f"terminator {t.op}")


def paren(t: str) -> str:
    return f"({t})" if " " in t else t


def wrap(head: str, items: list[str], tail: str, limit: int = 100, indent: int | None = None,
         glue: bool = False, close: str = "") -> list[str]:
    """`head item item ... tail`, broken before an item where a line would pass `limit`; the
    continuation lines are indented `indent` columns (default: four more than `head`). With
    `glue`, the first item follows `head` without a space."""
    if indent is None:
        indent = len(head) - len(head.lstrip()) + 4
    pad = " " * indent
    items = list(items)
    if close:
        items[-1] += close
    lines, cur = [], head
    first = True
    for it in items + ([tail] if tail else []):
        sep = "" if (glue and first and head.endswith(("(", "["))) else " "
        if len(cur) + len(sep) + len(it) > limit and cur.strip() != head.strip():
            lines.append(cur)
            cur = pad + it
        else:
            cur += sep + it
        first = False
    lines.append(cur)
    return lines


# ---------------------------------------------------------------------------------------------
# Files


def targets() -> list[tuple[str, str]]:
    """(function, object) for each function of trial/targets.tsv."""
    out = []
    for line in TARGETS.read_text().splitlines()[1:]:
        if line.strip():
            cols = line.split("\t")
            out.append((cols[1], cols[2].split(".c:")[0]))
    return out


_modules: dict[str, Module] = {}


def module(obj: str) -> Module:
    if obj not in _modules:
        _modules[obj] = Module(obj, compile_ir(obj))
    return _modules[obj]


def fn_index() -> dict[str, Module]:
    return {fn: module(obj) for fn, obj in targets()}


def lift_function(name: str, obj: str) -> str:
    mod = module(obj)
    f = parse_func(mod, name)
    body = Emitter(mod, f, {}).emit()
    head = [
        "import Bzip2.Bridge.Semantics",
        "",
        "/-!",
        f"# `{name}`, lifted from `upstream/{obj}.c`",
        "",
        "Generated by `bridge/tools/lift_llvm.py`; do not edit. Regenerate with",
        f"`python3 bridge/tools/lift_llvm.py {name}`; `bridge/check-task.sh {name}` checks it is",
        "what the lifter generates now.",
        "",
    ] + provenance([obj]) + [
        "",
        "The IR it is lifted from:",
        "",
        "```llvm",
    ] + [ln.rstrip() for ln in f.ir.strip().splitlines()] + [
        "```",
        "-/",
        "",
        "set_option linter.unusedVariables false",
        "",
        f"namespace Bzip2.Bridge.Fn.{name}",
        "",
        "open Bzip2.Bridge",
        "",
        "",
    ]
    return "\n".join(head) + body + f"\n\nend Bzip2.Bridge.Fn.{name}\n"


def init_items(mod: Module, ty, init, out: list):
    """Flatten an initializer into `Init` items (Lean source), padding included."""
    if init[0] == "zero":
        out.append(("zeros", mod.size_align(ty)[0]))
    elif init[0] == "int":
        out.append(("ints", init[1], [init[2] % (1 << init[1])]))
    elif init[0] == "bytes":
        out.append(("ints", 8, init[1]))
    elif init[0] == "ptr":
        v = init[1]
        if v[0] == "null":
            out.append(("null",))
        elif v[0] == "glob":
            out.append(("ptr", mod.glob_name(v[1])))
        elif v[0] == "gepc" and v[2][0] == "glob" and all(x[1] == 0 for _, x in v[3]):
            out.append(("ptr", mod.glob_name(v[2][1])))
        else:
            raise LiftError(f"pointer initializer {v}")
    elif init[0] == "arr":
        for it in init[1]:
            init_items(mod, ty[2], it, out)
    else:
        raise LiftError(f"initializer {init[0]}")


def merge_items(items: list) -> list:
    out = []
    for it in items:
        if out and it[0] == "ints" and out[-1][0] == "ints" and out[-1][1] == it[1]:
            out[-1] = ("ints", it[1], out[-1][2] + it[2])
        else:
            out.append(it)
    return out


def lean_init(it) -> list[str]:
    if it[0] == "zeros":
        return [f".zeros {it[1]}"]
    if it[0] == "null":
        return [".null"]
    if it[0] == "ptr":
        return [f'.ptr "{it[1]}"']
    vals = [str(v) for v in it[2]]
    return wrap(f".ints {it[1]} [", [v + "," for v in vals[:-1]] + [vals[-1]], "", indent=6,
                glue=True, close="]")


def lift_globals() -> str:
    gs = []
    seen: dict[str, str] = {}
    for obj in OBJECTS:
        mod = module(obj)
        for g in mod.globals.values():
            if g.init is None:
                continue
            name = mod.glob_name(g.name)
            if name in seen:
                raise LiftError(f"global {name} defined in {seen[name]} and {obj}")
            seen[name] = obj
            items: list = []
            init_items(mod, g.ty, g.init, items)
            items = merge_items(items)
            size = mod.size_align(g.ty)[0]
            gs.append((name, obj, g, size, items))
    head = [
        "import Bzip2.Bridge.Link",
        "",
        "/-!",
        "# The globals of libbz2, lifted",
        "",
        "Generated by `bridge/tools/lift_llvm.py --all`; do not edit. Every global variable the",
        "seven objects of libbz2 define, with its initializer: the CRC table, the randomisation",
        "table, `incs`, the error strings and the string literals. A file's private globals are",
        "named `file.c:name`.",
        "",
    ] + provenance(OBJECTS) + ["-/", "", "namespace Bzip2.Bridge.Globals", "", "open Bzip2.Bridge", ""]
    body = []
    for name, obj, g, size, items in gs:
        lname = ident(name.replace(".c:", "_"))
        text = ""
        if g.init[0] == "bytes":
            text = ", " + "`" + "".join(chr(c) if 32 <= c < 127 and c != 96 else f"\\x{c:02x}" for c in g.init[1]) + "`"
        body.append(f"/-- `{g.name}` ({obj}.c, {tstr(g.ty)}, {size} bytes{text}). -/")
        body.append(f"def {lname} : Global where")
        body.append(f'  name := "{name}"')
        body.append(f"  size := {size}")
        body.append(f"  writable := {'false' if g.constant else 'true'}")
        body.append("  init := [")
        for k, it in enumerate(items):
            ls = lean_init(it)
            ls[0] = "    " + ls[0]
            if k < len(items) - 1:
                ls[-1] += ","
            body += ls
        body.append("  ]")
        body.append("")
    names = [ident(n.replace(".c:", "_")) for n, *_ in gs]
    body.append("/-- Every global of libbz2, in the order of the objects in the archive. -/")
    body += wrap("def all : List Global := [", [n + "," for n in names[:-1]] + [names[-1]], "", indent=4,
                 glue=True, close="]")
    return "\n".join(head + body) + "\n\nend Bzip2.Bridge.Globals\n"


def lift_library() -> str:
    fns = targets()
    head = [
        "import Bzip2.Bridge.Link",
        "import Bzip2.Bridge.Lifted.Globals",
    ] + [f"import fn.{f}.Lifted" for f, _ in fns] + [
        "",
        "/-!",
        "# libbz2, lifted and linked",
        "",
        "Generated by `bridge/tools/lift_llvm.py --all`; do not edit. `call E fuel f args` runs",
        "the lifted code of the library function `f`; `link` ties the functions to each other",
        "through the `Env`.",
        "-/",
        "",
        "namespace Bzip2.Bridge.Library",
        "",
        "open Bzip2.Bridge",
        "",
        "/-- The library's functions. -/",
    ]
    body = wrap("def functions : List String := [", [f'"{f}",' for f, _ in fns[:-1]] + [f'"{fns[-1][0]}"'],
                "", indent=4, glue=True, close="]")
    body += [
        "",
        "/-- The lifted code of library function `f`, if it is one. -/",
        "def call (E : Env) (fuel : Nat) (f : String) (args : List Val) : Option (M Val) :=",
        "  match f with",
    ]
    for f, _ in fns:
        body.append(f'  | "{f}" => some (Fn.{f}.entry E fuel args)')
    body += [
        "  | _ => none",
        "",
        "/-- The library linked into `base`: a call of a library function runs its lifted code,",
        "with one unit of fuel less for the calls it makes; any other call is `base`'s (the C",
        "library), and so are the globals' addresses. -/",
        "def link (base : Env) : Nat → Env",
        "  | 0 => { base with call := fun _ _ => throw .fuel }",
        "  | n + 1 => { base with",
        "      call := fun f args => (call (link base n) n f args).getD (base.call f args) }",
    ]
    return "\n".join(head + body) + "\n\nend Bzip2.Bridge.Library\n"


def outputs(funcs: list[str], every: bool) -> dict[Path, str]:
    objs = dict(targets())
    out = {}
    for f in funcs:
        if f not in objs:
            raise LiftError(f"{f} is not in trial/targets.tsv")
        out[FN_DIR / f / "Lifted.lean"] = lift_function(f, objs[f])
    if every:
        names: dict[str, str] = {}
        for obj in OBJECTS:
            for n in module(obj).defined:
                if n in names:
                    raise LiftError(f"function {n} defined in {names[n]} and {obj}")
                names[n] = obj
        missing = set(names) - set(objs)
        if missing:
            raise LiftError(f"functions missing from targets.tsv: {sorted(missing)}")
        out[LIB_DIR / "Globals.lean"] = lift_globals()
        out[LIB_DIR / "Library.lean"] = lift_library()
    return out


def main() -> int:
    args = sys.argv[1:]
    check = "--check" in args
    every = "--all" in args
    funcs = [a for a in args if not a.startswith("--")]
    if every:
        funcs = [f for f, _ in targets()]
    if not funcs:
        print(__doc__)
        return 2
    try:
        files = outputs(funcs, every)
    except LiftError as e:
        print(f"lift_llvm: {e}")
        return 1
    bad = 0
    for path, text in files.items():
        rel = path.relative_to(PROJECT)
        if check:
            if not path.exists() or path.read_text() != text:
                print(f"lift_llvm: {rel} is not what the lifter generates now "
                      "(the source, the compiler or the lifter changed): regenerate it")
                bad = 1
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text() != text:
            path.write_text(text)
            print(f"lift_llvm: wrote {rel}")
    if check and not bad:
        print(f"lift_llvm: {len(files)} file(s) ok")
    return bad


if __name__ == "__main__":
    sys.exit(main())
