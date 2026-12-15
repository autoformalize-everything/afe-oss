#!/usr/bin/env python3
"""Setup tool: write fn/<f>/L0.v and an L0 results/<f>.toml for every function of
trial/targets.tsv that has no results record yet, and print the C features each function's
Clight uses (the track's row of the C-feature matrix).

    python3 tools/make_l0.py            # write missing files, print the feature table
    python3 tools/make_l0.py --table    # only print the table

The feature scan reads the committed Clight (clight/<source>.v): gotos (VST has no rule for a
reachable goto: SeparationLogicAsLogic.semax_goto has precondition FF, and semax_Sgoto_inv shows
every proof of a goto needs one), switches, calls through function pointers, calls to
variable-argument functions, and the external functions called.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
TARGETS = HERE.parent / "trial" / "targets.tsv"

GOTO_BLOCK = ("L1: VST cannot verify a reachable goto. Its rule semax_goto "
              "(VST/floyd/SeparationLogicAsLogic.v) has precondition FF and semax_Sgoto_inv shows "
              "every proof of Sgoto needs one; this function's Clight has {n} reachable goto(s){why}. "
              "Lifting this needs a toolchain change (a goto rule in VST, or restructured C), "
              "which is not a function task.")


# Probed in setup (trial/setup/vst.md): forward_call on fprintf(stderr, fmt, x) leaves the goal
# `typecheck_error wrong_signature`, because VST's typecheck_exprlist (veric/expr.v) needs as
# many arguments as the callee's fixed parameters.
VARARG_BLOCK = {
    "BZ2_bz__AssertH__fail": (
        "L1: its first statement, fprintf(stderr, \"...%d...%s...\", errcode, BZ2_bzlibVersion()) "
        "(bzlib.c:43), is reached on every call and passes variadic arguments. VST 2.17 cannot "
        "verify such a call: typecheck_exprlist (VST/veric/expr.v) requires exactly the callee's "
        "fixed parameters, so forward_call leaves the unprovable goal `typecheck_error "
        "wrong_signature`. Callers can still use a stated spec for it (PRE anything, POST False: "
        "it ends in exit(3))."),
}


def functions(clight: str) -> dict[str, str]:
    out = {}
    for m in re.finditer(r"^Definition f_(\w+) := \{\|\n(.*?)^\|\}\.$", clight, re.M | re.S):
        out[m.group(1)] = m.group(2)
    return out


def features(body: str) -> dict[str, object]:
    calls, vararg, fptr = set(), set(), 0
    for m in re.finditer(r"\(Scall (?:None|\(Some _[\w']+\))\s*\((\w+)( _(\w+))?", body):
        if m.group(1) != "Evar":
            fptr += 1
            continue
        calls.add(m.group(3))
        # the callee's calling convention ends its Tfunction type: cc_default or a record
        ccs = [i for i in (body.find("cc_default", m.end()), body.find("{|cc_vararg:=", m.end()))
               if i >= 0]
        if ccs and body.startswith("{|cc_vararg:=(Some", min(ccs)):
            vararg.add(m.group(3))
    return {
        "goto": len(re.findall(r"\bSgoto\b", body)),
        "switch": len(re.findall(r"\bSswitch\b", body)),
        "fptr_calls": fptr,
        "vararg_calls": sorted(vararg),
        "calls": sorted(calls),
    }


def main() -> int:
    only_table = "--table" in sys.argv
    rows = [r.split("\t") for r in TARGETS.read_text().splitlines()[1:] if r.strip()]
    cache: dict[str, dict[str, str]] = {}
    print("function\tsource\tgoto\tswitch\tfptr_calls\tvararg_calls\tcalls")
    for milestone, f, source, lines, callees in rows:
        src, span = source.split(".c:")
        if src not in cache:
            cache[src] = functions((HERE / "clight" / f"{src}.v").read_text())
        fns = cache[src]
        if f not in fns:
            print(f"make_l0: {f} has no Clight definition in clight/{src}.v", file=sys.stderr)
            return 1
        ft = features(fns[f])
        print(f"{f}\t{source}\t{ft['goto']}\t{ft['switch']}\t{ft['fptr_calls']}\t"
              f"{','.join(ft['vararg_calls'])}\t{','.join(ft['calls'])}")
        if only_table:
            continue
        rec = HERE / "results" / f"{f}.toml"
        l0 = HERE / "fn" / f / "L0.v"
        if not l0.exists():
            l0.parent.mkdir(parents=True, exist_ok=True)
            l0.write_text(f"""(** L0 for [{f}] (upstream/{source}): its formal object is
    [Bzip2VST.Clight.{src}.f_{f}], in the Clight that clightgen makes of the unmodified
    upstream/{src}.c (tools/clightgen.sh). Written by the track's setup. *)
From compcert Require Import Maps AST Ctypes Clight.
Require Bzip2VST.Clight.{src}.

(** The program clightgen made of {src}.c defines [{f}] as exactly that Clight function. *)
Lemma ingested :
  (prog_defmap Bzip2VST.Clight.{src}.prog) ! Bzip2VST.Clight.{src}._{f} =
    Some (Gfun (Internal Bzip2VST.Clight.{src}.f_{f})).
Proof. vm_compute. reflexivity. Qed.
""")
        if rec.exists():
            continue
        blocked = ""
        if ft["goto"]:
            why = (", most made by -funstructured-switch from the case labels inside loops"
                   if f == "BZ2_decompress" else "")
            blocked = GOTO_BLOCK.format(n=ft["goto"], why=why)
        notes = [f"Clight: Bzip2VST.Clight.{src}.f_{f} (clight/{src}.v), from upstream/{source}."]
        if f in VARARG_BLOCK:
            blocked = VARARG_BLOCK[f]
        elif ft["vararg_calls"]:
            notes.append(f"Calls variable-argument {', '.join(ft['vararg_calls'])} (VPrintf, at a "
                         "verbosity level). VST 2.17 cannot verify a call that passes variadic "
                         "arguments (typecheck_exprlist gives `typecheck_error wrong_signature`), "
                         "so L1 needs a verbosity precondition that makes those calls unreachable; "
                         "VPrintf0 calls (no variadic argument) can be verified.")
        if ft["fptr_calls"]:
            notes.append(f"{ft['fptr_calls']} call(s) through a function pointer.")
        rec.write_text(f"""function = "{f}"
level = "L0"
theorems = ["Bzip2VST.Fn.{f}.L0.ingested"]
oracle = ""
preconditions = []
uses = []
blocked = {toml_str(blocked)}
notes = {toml_str(' '.join(notes))}
""")
    return 0


def toml_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    sys.exit(main())
