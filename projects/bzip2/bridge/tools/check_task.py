#!/usr/bin/env python3
"""The bridge's per-function check (trial/CONTRACT.md §5): `bridge/check-task.sh <function>`.

Run in the image, from any directory. Exits 0 only if all of these hold, from a clean build of
the function's directory:
* bridge/results/<f>.toml parses and has every field of the contract, with a known level;
* the C sources are upstream's (bridge/upstream.sha256);
* bridge/fn/<f>/Lifted.lean is what bridge/tools/lift_llvm.py generates now;
* every module under bridge/fn/<f>/ builds (its build outputs are deleted first);
* there is no `sorry`, `admit` or `axiom` under bridge/fn/<f>/;
* each theorem in `theorems` exists, is a theorem, rests only on propext, Classical.choice and
  Quot.sound, and its statement mentions the lifted function (`Bzip2.Bridge.Fn.<f>.lifted` or
  `.entry`);
* quirks (`Bzip2/Bridge/Quirks.lean`, bridge/README.md "Quirks"): the optional `quirks` list of
  the record has only fields of `Quirks`, and is exactly the set of quirks the statements of the
  theorems mention, a statement mentioning one when its constant `Bzip2.Bridge.Quirks.<name>`
  occurs in it. Applications of `lifted` or `entry` take a quantified `Env`. A theorem states
  each quirk exactly once as `E.quirks.<name> = true` on the environment used by the calls.
  The theorems that
  mention no quirk, the strict ones, come first in `theorems`;
* from L1 up there is at least one strict theorem; from L2 up one of them also mentions the
  `oracle`; at L4 one of them also mentions a `Bzip2.Spec` constant: the level is the strict
  theorems', a theorem under a quirk is extra and never a substitute; from L3 up each function in
  `uses` has a results record at L2 or above (L1 for a callee that oracle-map.tsv gives no Oracle
  function);
* the stack (bridge/README.md, "The stack"): from L1 up the record has `stack = X` (bytes) and
  lists `<f>_stack`, a theorem about the lifted function that mentions `Stop.stack` and
  `Mem.stackUse`, whose statement takes exactly one `StackRoom E m X` with the numeral `X` and no
  other hypothesis, except one `Env.CallsFit` for functions making calls. Its literal list must
  cover exactly the lifted calls, with the library callees' recorded bounds, zero for externals
  and one assumed bound for indirect calls. The frame plus the largest bound must equal `X`.
  Each of the record's theorems takes `StackRoom E m X` with that
  `X`: once for every conclusion it states (every conjunct, once the statement's binders are
  opened, a `Spec` it names included).
Each failure is printed on a line starting with `check-task: FAIL`.

Options, for the tests of this check (bridge/tests/run-checks.sh): `--results DIR` reads the
records from DIR instead of bridge/results, and `--no-rebuild` skips deleting and rebuilding the
function's modules (it still checks every theorem against the built ones).
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[2]
BRIDGE = PROJECT / "bridge"
RESULTS = BRIDGE / "results"  # --results DIR overrides it
QUIRKS = "Bzip2.Bridge.Quirks"  # the structure of quirks; the constants `Quirks.<name>` are its fields
LEVELS = ["L0", "L1", "L2", "L3", "L4"]
TRIAL_DIR = PROJECT / "trial"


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
OPTIONAL = {"terminates": bool, "quirks": list, "stack": int}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Lean source, put before the `#eval` of the theorems. A statement
# is a telescope of binders. Open it to distinguish quantified environments from expressions
# that build or modify an environment, including definitions with hidden quirk settings.
LEAN_QUIRK_SHAPE = """
open Lean in
def isQuirkConst (c : Name) : Bool :=
  (`%(Q)s).isPrefixOf c || c == `Bzip2.Bridge.Env.quirks

open Lean in
def quirkHyp? (fields : Array Name) (d : Expr) : Option (Name × Expr) :=
  match d.eq? with
  | some (_, lhs, rhs) =>
    if rhs.isConstOf ``Bool.true then
      match lhs with
      | .app (.const q _) (.app (.const e _) env) =>
        if e == `Bzip2.Bridge.Env.quirks && fields.contains (q.replacePrefix `%(Q)s .anonymous)
        then some (q.replacePrefix `%(Q)s .anonymous, env) else none
      | _ => none
    else none
  | none => none

open Lean Meta in
def quirkShape (fields calls : Array Name) (type : Expr) : MetaM (List Name × Nat × Bool) :=
  forallTelescope type fun xs body => do
    let types ← xs.mapM inferType
    let envs := (xs.zip types).filterMap fun (x, t) =>
      if t.isConstOf `Bzip2.Bridge.Env then some x else none
    let hasCall (p : Expr → Bool) := (types.push body).any fun part =>
      (part.find? fun
        | .app (.const n _) env => calls.contains n && p env
        | _ => false).isSome
    let mut hyps := []
    let mut other := 0
    for d in types do
      match quirkHyp? fields d with
      | some (q, env) =>
        if envs.contains env && hasCall (· == env) && !hasCall (· != env) && !hyps.contains q then
          hyps := q :: hyps
        else other := other + 1
      | none =>
        if d.getUsedConstants.any isQuirkConst then other := other + 1
    if body.getUsedConstants.any isQuirkConst then other := other + 1
    return (hyps, other, hasCall (fun _ => true) && !hasCall fun env => !envs.contains env)
""" % {"Q": QUIRKS}

# Lean source, put before the `#eval` of the theorems: the `StackRoom` hypotheses of a statement.
LEAN_STACK_SHAPE = """
open Lean in
def stackNum (e : Expr) : String :=
  match e.nat? with
  | some n => toString n
  | none => match e.rawNatLit? with
    | some n => toString n
    | none => "?"

open Lean Meta in
def stackRooms (xs : Array Expr) : MetaM (List String) := do
  let mut r := []
  for x in xs do
    let t ← instantiateMVars (← inferType x)
    if t.getAppFn.isConstOf `Bzip2.Bridge.StackRoom && t.getAppNumArgs == 3 then
      r := r ++ [stackNum (t.getArg! 2)]
  return r

-- The conclusions of a statement, each with the numerals of the `StackRoom` hypotheses that
-- bind it: the binders are opened (a definition at the head, as `Spec`, is unfolded), and a
-- conjunction gives one conclusion for each conjunct.
open Lean Meta in
partial def stackLeaves (acc : List String) (type : Expr) : MetaM (List (List String)) :=
  forallTelescopeReducing type fun xs body => do
    let here := acc ++ (← stackRooms xs)
    let body ← whnf body
    if body.isAppOfArity ``And 2 then
      return (← stackLeaves here (body.getArg! 0)) ++ (← stackLeaves here (body.getArg! 1))
    else
      return [here]

-- Read the literal pairs of a CallsFit list from the elaborated statement. Do not
-- reduce arbitrary expressions or accept a variable budget in place of a numeral.
open Lean in
partial def callBounds? (e : Expr) : Option (List (String × Nat)) := do
  if e.isAppOfArity ``List.nil 1 then return []
  guard (e.isAppOfArity ``List.cons 3)
  let pair := e.getArg! 1
  guard (pair.isAppOfArity ``Prod.mk 4)
  let .lit (.strVal f) := pair.getArg! 2 | none
  let some y := (stackNum (pair.getArg! 3)).toNat? | none
  return (f, y) :: (← callBounds? (e.getArg! 2))

-- Check that the stack theorem's two resource assumptions use its quantified Env.
open Lean Meta in
def stackBinders (type : Expr) :
    MetaM (List String × List (Option (List (String × Nat))) × Nat) :=
  forallTelescope type fun xs _ => do
    let mut rooms := []
    let mut fits := []
    let mut other := 0
    let mut env := none
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if t.isConstOf `Bzip2.Bridge.Env then
        if env.isSome then other := other + 1
        env := some x
      else if ← isProp t then
        if t.isAppOfArity `Bzip2.Bridge.StackRoom 3 && env == some (t.getArg! 0) then
          rooms := rooms ++ [stackNum (t.getArg! 2)]
        else if t.isAppOfArity `Bzip2.Bridge.Env.CallsFit 2 && env == some (t.getArg! 0) then
          fits := fits ++ [callBounds? (t.getArg! 1)]
        else
          other := other + 1
    return (rooms, fits, other)
"""

failures: list[str] = []


def fail(msg: str) -> None:
    failures.append(msg)
    print(f"check-task: FAIL {msg}", flush=True)


def run(cmd: list[str], log: Path) -> bool:
    with open(log, "w") as fh:
        p = subprocess.run(cmd, cwd=PROJECT, stdout=fh, stderr=subprocess.STDOUT)
    return p.returncode == 0


def record(f: str) -> dict | None:
    path = RESULTS / f"{f}.toml"
    if not path.exists():
        fail(f"no results record {path}")
        return None
    try:
        rec = tomllib.loads(path.read_text())
    except tomllib.TOMLDecodeError as e:
        fail(f"{path} does not parse: {e}")
        return None
    for k, t in FIELDS.items():
        if k not in rec:
            fail(f"{path.name}: no field `{k}`")
        elif not isinstance(rec[k], t):
            fail(f"{path.name}: `{k}` is not a {t.__name__}")
    for k, t in OPTIONAL.items():  # optional: `terminates` is trial/CONTRACT.md section 8's
        if k in rec and not isinstance(rec[k], t):
            fail(f"{path.name}: `{k}` is not a {t.__name__}")
    if "stack" in rec and isinstance(rec["stack"], int) and (
            isinstance(rec["stack"], bool) or rec["stack"] < 0):
        fail(f"{path.name}: `stack` is not a number of bytes (a natural number)")
    if isinstance(rec.get("quirks"), list) and not all(isinstance(q, str) for q in rec["quirks"]):
        fail(f"{path.name}: `quirks` is not a list of strings")
    if rec.get("function") != f:
        fail(f"{path.name}: function = {rec.get('function')!r}, not {f!r}")
    if rec.get("level") not in LEVELS:
        fail(f"{path.name}: level {rec.get('level')!r} is not one of {', '.join(LEVELS)}")
    return rec


def level(rec: dict) -> int:
    return LEVELS.index(rec["level"]) if rec.get("level") in LEVELS else -1


Bounds = list[tuple[str, int]]
StackTheorem = tuple[str, set[str], list[str], list[Bounds | None], int, set[str]]


def lifted_stack(f: str) -> tuple[int, set[str], set[str], bool]:
    """Read the lifter's operations, skipping the IR header and block documentation."""
    src = (BRIDGE / "fn" / f / "Lifted.lean").read_text()
    code = re.sub(r"/-.*?-/", "", src, flags=re.S)
    frame = sum(16 * (int(n) // 16 + 1) for n in re.findall(r"\balloca\s+E\s+(\d+)", code))
    library = set(re.findall(r'\bE\.call\s+"(\w+)"', code))
    external = set(re.findall(r'\bcallExt\s+E\s+"(\w+)"', code))
    indirect = bool(re.search(r"\bcallInd\s+E\b", code))
    return frame, library, external, indirect


def check_calls(f: str, x: int | None, fits: list[Bounds | None]) -> None:
    """Match the elaborated CallsFit list against the generated code and callee records."""
    frame, library, external, indirect = lifted_stack(f)
    names = library | external | ({"*"} if indirect else set())
    stk = stack_theorem(f)
    if len(fits) != int(bool(names)):
        fail(f"{stk}: expected {int(bool(names))} Env.CallsFit hypotheses, got {len(fits)}")
        return
    pairs = fits[0] if fits else []
    if pairs is None:
        fail(f"{stk}: CallsFit requires a literal list of (name, numeral) pairs")
        return
    budgets = dict(pairs)
    if len(budgets) != len(pairs) or set(budgets) != names:
        fail(f"{stk}: CallsFit must name each lifted callee exactly once: expected "
             f"{sorted(names)}, got {[name for name, _ in pairs]}")
        return
    for name in sorted(library):
        callee = record(name)
        if callee is None:
            continue
        y = callee.get("stack")
        if (level(callee) < 1 or type(y) is not int
                or not isinstance(callee.get("theorems"), list)
                or stack_theorem(name) not in callee["theorems"]):
            fail(f"{stk}: library callee {name} has no recorded stack theorem and bound")
        elif budgets[name] != y:
            fail(f"{stk}: CallsFit gives {name} {budgets[name]} bytes, its record says {y}")
    for name in sorted(external):
        if budgets[name] != 0:
            fail(f"{stk}: external call {name} must have bound 0")
    largest = max(budgets.values(), default=0)
    if x is not None and x != frame + largest:
        fail(f"{stk}: stack {x} differs from frame {frame} + largest callee bound {largest}")


# A C name with "__" cannot be a declaration name (Mathlib's naming linter warns, and the build must
# have no warning), so the theorems of such a function use a stem of their own in place of `<f>`.
STEMS = {"BZ2_bz__AssertH__fail": "assertHFail"}


def stack_theorem(f: str) -> str:
    """The full name of the `<f>_stack` theorem of f (bridge/README.md, "The stack")."""
    return f"Bzip2.Bridge.Fn.{f}.{STEMS.get(f, f)}_stack"


def check_stack(f: str, rec: dict, thms: list[str], lifted: list[str],
                leaves: dict[str, list[list[str]]],
                stackthm: StackTheorem | None) -> None:
    """The stack bound (bridge/README.md, "The stack"): the record's `stack`, the theorem
    `<f>_stack`, and the `StackRoom` hypothesis of each of the record's theorems."""
    stk = stack_theorem(f)
    x = rec.get("stack")
    if not isinstance(x, int) or isinstance(x, bool):
        fail(f"level {rec['level']} with no `stack` (the bytes of stack objects the function "
             "needs: the numeral in its `<f>_stack` theorem)")
        x = None
    if stk not in thms:
        fail(f"theorems: the record does not list {stk} (a function with a results record proves "
             "its stack bound)")
    if stackthm is None or stackthm[0] == "missing":
        fail(f"{stk}: missing")
    else:
        kind, axs, rooms, fits, other, used = stackthm
        if kind != "theorem":
            fail(f"{stk}: {kind}")
        else:
            if axs - AXIOMS:
                fail(f"{stk} rests on {', '.join(sorted(axs - AXIOMS))}")
            if not used.intersection(lifted):
                fail(f"{stk}: its statement is not about the lifted {f} "
                     f"(Bzip2.Bridge.Fn.{f}.lifted or .entry)")
            for c in ("Bzip2.Bridge.Stop.stack", "Bzip2.Bridge.Mem.stackUse",
                      "Bzip2.Bridge.Mem.Same"):
                if c not in used:
                    fail(f"{stk}: its statement does not mention {c}: it must say that the run "
                         "never stops with `Stop.stack` and restores the live stack and its size")
            if len(rooms) != 1:
                fail(f"{stk}: it must take exactly one `StackRoom E m X` (it takes {len(rooms)})")
            elif x is not None and rooms[0] != str(x):
                fail(f"{stk}: its StackRoom is for {rooms[0]} bytes, the record's `stack` is {x}")
            if other:
                fail(f"{stk}: {other} hypothesis(es) other than `StackRoom` and `Env.CallsFit`")
            check_calls(f, x, fits)
    for t in thms:
        for conclusion in leaves.get(t, []):
            if x is None:
                break
            if conclusion != [str(x)]:
                fail(f"{t}: every conclusion it states must take exactly one `StackRoom` for the "
                     f"record's `stack` = {x} bytes (one takes {conclusion or 'none'})")
                break


def check(f: str, rebuild: bool = True) -> None:
    if not re.fullmatch(r"\w+", f):
        fail(f"bad function name {f!r}")
        return
    rec = record(f)
    build = BRIDGE / "build" / "check" / f
    shutil.rmtree(build, ignore_errors=True)
    build.mkdir(parents=True)

    # The C sources.
    if not run(["sha256sum", "--quiet", "-c", "bridge/upstream.sha256"], build / "sources.log"):
        fail("the C sources differ from upstream's (bridge/upstream.sha256): "
             + (build / "sources.log").read_text().strip().replace("\n", "; "))

    # The lifted form.
    if not run(["python3", "bridge/tools/lift_llvm.py", f, "--check"], build / "lift.log"):
        fail("bridge/fn/%s/Lifted.lean is not what the lifter generates: %s"
             % (f, (build / "lift.log").read_text().strip()))

    fdir = BRIDGE / "fn" / f
    files = sorted(fdir.rglob("*.lean")) if fdir.exists() else []
    if not files:
        fail(f"nothing under bridge/fn/{f}/")
        return

    # No holes.
    holes = subprocess.run(["python3", "tools/lean_holes.py", *map(str, files)], cwd=PROJECT,
                           capture_output=True, text=True).stdout.strip()
    if holes:
        fail("sorry/admit/axiom under bridge/fn/%s/: %s" % (f, holes.replace("\n", "; ")))

    # A clean build of the function's directory.
    for d in (PROJECT / ".lake/build/lib/lean/fn" / f, PROJECT / ".lake/build/ir/fn" / f):
        if rebuild:
            shutil.rmtree(d, ignore_errors=True)
    mods = [".".join(p.relative_to(BRIDGE).with_suffix("").parts) for p in files]
    if not run(["lake", "build"] + [f"+{m}" for m in mods], build / "build.log"):
        errs = [ln for ln in (build / "build.log").read_text().splitlines() if ln.startswith("error")]
        fail(f"bridge/fn/{f}/ does not build (bridge/build/check/{f}/build.log): "
             + "; ".join(errs[:5]))
        return

    if rec is None:
        return
    lv = level(rec)
    thms = [t for t in rec.get("theorems", []) if isinstance(t, str)]
    quirks = rec.get("quirks", [])
    listed = [q for q in quirks if isinstance(q, str)] if isinstance(quirks, list) else []
    if lv >= 1 and not thms:
        fail(f"level {rec['level']} with no theorems")
    if not thms and not listed:
        return

    # The theorems: kind, axioms, the constants their statements mention.
    lean = build / "Theorems.lean"
    names = ", ".join(f"`{t}" for t in thms)
    lifted = [f"Bzip2.Bridge.Fn.{f}.{name}" for name in ("lifted", "entry")]
    calls = ", ".join(f"`{n}" for n in lifted)
    stk = stack_theorem(f)
    lean.write_text("\n".join(["import Lean", f"import {QUIRKS}"] + [f"import {m}" for m in mods] +
                              [LEAN_QUIRK_SHAPE, LEAN_STACK_SHAPE, "",
        "open Lean Elab Command in",
        "#eval show CommandElabM Unit from do",
        "  let env ← getEnv",
        f"  let fields := getStructureFields env `{QUIRKS}",
        '  IO.println s!"check-task-quirk-fields {fields.toList}"',
        f"  for n in [{names}] do",
        "    match env.find? n with",
        '    | none => IO.println s!"check-task-thm {n} missing"',
        "    | some ci =>",
        '      let kind := if ci matches .thmInfo _ then "theorem" else "not-a-theorem"',
        "      let axs ← liftCoreM (Lean.collectAxioms n)",
        f"      let (hyps, other, quantified) ← liftTermElabM <| quirkShape fields #[{calls}] ci.type",
        '      IO.println s!"check-task-thm {n} {kind} axioms {axs.toList} uses {ci.type.getUsedConstants.toList}"',
        '      IO.println s!"check-task-quirks {n} hyps {hyps} other {other} quantified {quantified}"',
        "      let leaves ← liftTermElabM <| stackLeaves [] ci.type",
        '      IO.println s!"check-task-stack {n} leaves {leaves}"',
        f"  match env.find? `{stk} with",
        f'  | none => IO.println s!"check-task-stackthm {stk} missing"',
        "  | some ci =>",
        '    let kind := if ci matches .thmInfo _ then "theorem" else "not-a-theorem"',
        f"    let axs ← liftCoreM (Lean.collectAxioms `{stk})",
        "    let (rooms, fits, other) ← liftTermElabM <| stackBinders ci.type",
        f'    IO.println s!"check-task-stackthm {stk} {{kind}} axioms {{axs.toList}} rooms {{rooms}} '
        'fits {(Lean.toJson fits).compress} other {other} uses {ci.type.getUsedConstants.toList}"',
        "",
    ]))
    if not run(["lake", "env", "lean", str(lean)], build / "theorems.log"):
        fail(f"checking the theorems failed: {(build / 'theorems.log').read_text().strip()[:500]}")
        return
    info: dict[str, tuple[str, set[str], set[str]]] = {}

    def user_name(n: str) -> str:
        """A private constant's user-facing name: `_private.<Module>.<k>.<name>` gives `<name>`, so
        a record can name a `private def` oracle as it is written (or by its full name)."""
        m = re.match(r"_private\.(?:[^.]+\.)*?\d+\.(.+)$", n)
        return m.group(1) if m else n

    for ln in (build / "theorems.log").read_text().splitlines():
        m = re.match(r"check-task-thm (\S+) (missing|theorem|not-a-theorem)"
                     r"(?: axioms \[(.*?)\] uses \[(.*)\])?$", ln)
        if m:
            # a private constant counts under both its name and its user-facing one
            split = lambda s: {n for x in (s or "").split(",") if x.strip()
                               for n in (x.strip(), user_name(x.strip()))}
            info[m.group(1)] = (m.group(2), split(m.group(3)), split(m.group(4)))
    fields: set[str] = set()
    states: dict[str, tuple[list[str], int, bool]] = {}
    for ln in (build / "theorems.log").read_text().splitlines():
        m = re.match(r"check-task-quirk-fields \[(.*)\]$", ln)
        if m:
            fields = {x.strip() for x in m.group(1).split(",") if x.strip()}
        m = re.match(r"check-task-quirks (\S+) hyps \[(.*?)\] other (\d+) quantified (true|false)$", ln)
        if m:
            states[m.group(1)] = ([x.strip() for x in m.group(2).split(",") if x.strip()],
                                  int(m.group(3)), m.group(4) == "true")
    leaves: dict[str, list[list[str]]] = {}  # theorem -> the StackRoom numerals of each conclusion
    stackthm: StackTheorem | None = None
    for ln in (build / "theorems.log").read_text().splitlines():
        m = re.match(r"check-task-stack (\S+) leaves \[(.*)\]$", ln)
        if m:
            leaves[m.group(1)] = [[x.strip() for x in g.split(",") if x.strip()]
                                  for g in re.findall(r"\[([^\[\]]*)\]", m.group(2))]
        m = re.match(r"check-task-stackthm (\S+) (missing|theorem|not-a-theorem)"
                     r"(?: axioms \[(.*?)\] rooms \[(.*?)\] fits (\[.*\]) other (\d+) "
                     r"uses \[(.*)\])?$", ln)
        if m:
            stackthm = (m.group(2), {x.strip() for x in (m.group(3) or "").split(",") if x.strip()},
                        [x.strip() for x in (m.group(4) or "").split(",") if x.strip()],
                        json.loads(m.group(5) or "[]"), int(m.group(6) or 0),
                        {x.strip() for x in (m.group(7) or "").split(",") if x.strip()})
    oracle = rec.get("oracle", "")
    strict = []   # (theorem, constants) of the theorems that mention no quirk
    needed: dict[str, list[str]] = {}  # quirk -> the theorems whose statements mention it
    seen_quirk = ""  # the first theorem that mentions a quirk, once there is one
    for t in thms:
        kind, axs, used = info.get(t, ("missing", set(), set()))
        if kind != "theorem":
            fail(f"{t}: {kind}")
            continue
        if axs - AXIOMS:
            fail(f"{t} rests on {', '.join(sorted(axs - AXIOMS))}")
        if not used.intersection(lifted):
            fail(f"{t}: its statement is not about the lifted {f} (Bzip2.Bridge.Fn.{f}.lifted)")
            continue
        if t != stk and "Bzip2.Bridge.Env.CallsFit" in used:
            fail(f"{t}: only the stack theorem may assume Env.CallsFit")
        mentions = {q for q in fields if f"{QUIRKS}.{q}" in used}
        stated, other, quantified = states.get(t, ([], 0, False))
        if not quantified:
            fail(f"{t}: calls to lifted and entry must use a quantified Env")
        for q in sorted(mentions):
            needed.setdefault(q, []).append(t)
        if other or sorted(stated) != sorted(mentions):
            fail(f"{t}: its statement may mention a quirk only as a hypothesis "
                 f"`E.quirks.<name> = true`, once per quirk on the Env used by the call "
                 f"(it states {sorted(stated) or 'none'}, mentions {sorted(mentions) or 'none'}, "
                 f"{other} other place(s))")
        if mentions:
            seen_quirk = seen_quirk or t
        else:
            if t != stk:  # resource bounds alone cannot establish safety or refinement
                strict.append((t, used))
            if seen_quirk:
                fail(f"{t} holds without a quirk but is listed after {seen_quirk}, which needs "
                     "one: list the strict theorems first")
    # the quirks of the record are exactly those the statements mention, and are fields of Quirks
    for q in listed:
        if q not in fields:
            fail(f"quirks: {q} is not a field of Quirks ({QUIRKS}): {sorted(fields)}")
        elif q not in needed:
            fail(f"quirks: the record lists {q}, which no theorem's statement mentions")
    for q, ts in sorted(needed.items()):
        if q not in listed:
            fail(f"quirks: {ts[0]} needs the quirk {q}, which the record does not list")
    if len(set(listed)) != len(listed):
        fail("quirks: a quirk is listed twice")
    if lv >= 1:
        check_stack(f, rec, thms, lifted, leaves, stackthm)
    # the level is the strict theorems': a theorem under a quirk is extra, never a substitute
    if lv >= 1 and thms and not strict:
        fail(f"level {rec['level']} with no theorem that holds without a quirk")
    if lv >= 2:
        if not oracle:
            fail(f"level {rec['level']} with no `oracle`")
        elif not any(oracle in used for _, used in strict):
            fail(f"level {rec['level']}: no strict theorem's statement mentions the oracle {oracle}")
    if lv >= 4 and not any(any(c.startswith("Bzip2.Spec.") for c in used) for _, used in strict):
        fail("level L4: no strict theorem's statement mentions a Bzip2.Spec constant")
    if lv >= 3:
        for u in rec.get("uses", []):
            path = RESULTS / f"{u}.toml"
            try:
                ur = tomllib.loads(path.read_text())
            except (OSError, tomllib.TOMLDecodeError):
                fail(f"uses {u}, which has no readable results record")
                continue
            # CONTRACT.md section 8: L2, or L1 for a callee with no Oracle function (oracle-map.tsv)
            need = 1 if oracleless(u) else 2
            if level(ur) < need:
                fail(f"uses {u}, whose results record is at {ur.get('level')}, below L{need}")


def main() -> int:
    global RESULTS
    args = sys.argv[1:]
    rebuild = "--no-rebuild" not in args
    args = [a for a in args if a != "--no-rebuild"]
    if len(args) >= 2 and args[0] == "--results":
        RESULTS = Path(args[1]).resolve()
        args = args[2:]
    if len(args) != 1:
        print("usage: bridge/check-task.sh [--results DIR] [--no-rebuild] <function>")
        return 2
    f = args[0]
    check(f, rebuild)
    if failures:
        print(f"check-task: {f}: FAILED ({len(failures)} failure(s))")
        return 1
    rec = tomllib.loads((RESULTS / f"{f}.toml").read_text())
    print(f"check-task: {f}: ok ({rec['level']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
