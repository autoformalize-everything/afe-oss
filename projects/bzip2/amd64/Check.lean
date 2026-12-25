import Lake.Toml
import Lake.Util.Message
import Lean

/-!
# The record and theorem checks of `check-task.sh`

    lake env lean --run Check.lean FUNCTION
    lake env lean --run Check.lean --level FUNCTION     (only print the record's level)

Prints a line `check-task: FAIL ...` for each failure. It reads results/FUNCTION.toml, and the built
modules under fn/FUNCTION/.
-/

open Lean

def axiomsAllowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def readRecord (path : System.FilePath) : IO Lake.Toml.Table := do
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  match ← (Lake.Toml.loadToml ctx).toBaseIO with
  | .ok t => return t
  | .error log => throw (.userError ("\n".intercalate (← log.toList.mapM (·.toString))))

/-- The level in FUNCTION's record, so that check-task.sh does not parse TOML itself. -/
def printLevel (f : String) : IO UInt32 := do
  try
    match (← readRecord ("results" / s!"{f}.toml")).find? `level with
    | some (.string _ s) => IO.println s; return 0
    | _ => IO.eprintln "no text `level`"; return 1
  catch e => IO.eprintln e; return 1

unsafe def main (args : List String) : IO UInt32 := do
  if let ["--level", f] := args then return ← printLevel f
  let [f] := args | IO.eprintln "usage: Check FUNCTION"; return 2
  let failures ← IO.mkRef 0
  let fail (msg : String) : IO Unit := do
    failures.modify (· + 1)
    IO.println s!"check-task: FAIL {f}: {msg}"
  let record ← try readRecord ("results" / s!"{f}.toml") catch e => fail s!"record: {e}"; return 1
  let text (key : Name) : IO String := do
    match record.find? key with
    | some (.string _ s) => return s
    | _ => fail s!"record: no text `{key}`"; return ""
  let list (key : Name) : IO (List String) := do
    match record.find? key with
    | some (.array _ xs) => xs.toList.filterMapM fun
      | .string _ s => return some s
      | _ => do fail s!"record: `{key}` holds more than text"; return none
    | _ => fail s!"record: no list `{key}`"; return []
  unless (← text `function) == f do fail "record: `function` is another function"
  let level ← text `level
  let theorems ← list `theorems
  let _ ← text `oracle; let _ ← list `preconditions; let _ ← list `uses; let _ ← text `notes
  let blocked ← text `blocked
  match level with
  | "none" =>
    if blocked.isEmpty then fail "record: level none needs `blocked`"
    unless theorems.isEmpty do fail "record: level none has no theorems"
    if ← ("fn" / f / "Code.lean" : System.FilePath).pathExists then fail "level none, but it has a listing"
  | "L0" =>
    let ok := s!"Bzip2Amd64.Fn.{f}.ok"
    unless theorems.contains ok do fail s!"L0 needs the theorem {ok}"
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := (`fn).str f |>.str "Code" }] {}
    for t in theorems do
      let name := t.toName
      let some info := env.find? name | fail s!"{t}: no such declaration"; continue
      unless info matches .thmInfo _ do fail s!"{t}: not a theorem"
      let (axioms, _) ← (collectAxioms name : CoreM (Array Name)).toIO
        { fileName := "Check.lean", fileMap := default } { env }
      for a in axioms do unless axiomsAllowed.contains a do fail s!"{t}: rests on {a}"
    if let some info := env.find? ok.toName then
      let ns := (`Bzip2Amd64.Fn).str f
      let want := mkApp2 (mkConst `Bzip2Amd64.Ok) (mkConst (ns.str "size")) (mkConst (ns.str "lines"))
      unless info.type == want do fail s!"{ok}: does not state Ok size lines"
  | _ =>
    fail s!"record: level {level}: this track has no call contract yet, so nothing above L0 can be \
      checked (AGENTS.md, Gaps)"
  return if (← failures.get) == 0 then 0 else 1
