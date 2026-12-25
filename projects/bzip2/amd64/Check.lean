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

/-- Oracle names in the trial map omit Lean's private-name prefix. -/
def oracleFor (f : String) : IO String := do
  for row in (← IO.FS.readFile "../trial/oracle-map.tsv").splitOn "\n" do
    if let name :: oracle :: _ := row.splitOn "\t" then
      if name == f then return oracle
  throw (.userError s!"no oracle-map.tsv entry for {f}")

/-- Look in the result relation of the Post constructor, including private Oracle definitions. -/
def appliesOracle (env : Environment) (post : Expr) (oracle : Name) : Bool := Id.run do
  unless post.isAppOfArity `Bzip2Amd64.Post.mk 2 do return false
  return (post.appArg!.find? fun e => Id.run do
    let some n := e.getAppFn.constName? | return false
    unless privateToUserName n == oracle do return false
    let some info := env.find? n | return false
    unless e.getAppNumArgs >= info.type.getForallArity do return false
    let some idx := env.getModuleIdxFor? n | return false
    return (`Bzip2.Oracle).isPrefixOf env.header.moduleNames[idx.toNat]!).isSome

/-- Check a callee against the map even if its record currently leaves oracle blank. -/
def calleeReady (g : String) : IO Bool := do
  let oracle ← oracleFor g
  let record ← readRecord ("results" / s!"{g}.toml")
  let some (.string _ name) := record.find? `function | return false
  let some (.string _ level) := record.find? `level | return false
  return name == g && (["L2", "L3", "L4"].contains level || (oracle.isEmpty && level == "L1"))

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
  let oracle ← text `oracle
  let _ ← list `preconditions
  let uses ← list `uses
  let _ ← text `notes
  let blocked ← text `blocked
  match level with
  | "none" =>
    if blocked.isEmpty then fail "record: level none needs `blocked`"
    unless theorems.isEmpty do fail "record: level none has no theorems"
    if ← ("fn" / f / "Code.lean" : System.FilePath).pathExists then
      fail "level none, but it has a listing"
  | "L0" | "L1" | "L2" | "L3" | "L4" =>
    let ns := (`Bzip2Amd64.Fn).str f
    let ok := ns.str "ok"
    let lines := mkConst (ns.str "lines")
    let functional := ["L2", "L3", "L4"].contains level
    if level == "L0" then
      unless theorems.contains ok.toString do fail s!"L0 needs the theorem {ok}"
    else
      if theorems.isEmpty then fail s!"level {level} needs a CallOk theorem"
      unless record.find? `terminates matches some (.boolean _ true) do
        fail s!"level {level} needs terminates = true"
    if functional then
      try
        let expected ← oracleFor f
        if expected.isEmpty || expected != oracle then
          fail s!"level {level} needs the Oracle from oracle-map.tsv ({expected})"
      catch e => fail s!"Oracle map: {e}"
    if level == "L3" || level == "L4" then
      for g in uses do
        try
          unless ← calleeReady g do fail s!"callee {g} below required level"
        catch e => fail s!"callee {g}: {e}"
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let mut modules := #[{ module := (`fn).str f |>.str "Code" : Import }]
    if level != "L0" then
      modules := modules.push { module := `Bzip2Amd64.Call }
      for path in ← ("fn" / f : System.FilePath).walkDir do
        if path.extension == some "lean" && path != "fn" / f / "Code.lean" then
          modules := modules.push { module :=
            ((path.withExtension "").toString.replace "/" ".").toName }
    let env ← try importModules modules {} catch e => fail s!"import: {e}"; return 1
    let check (name : Name) : IO (Option Expr) := do
      let some info := env.find? name | fail s!"{name}: no such declaration"; return none
      unless info matches .thmInfo _ do fail s!"{name}: not a theorem"
      let (axioms, _) ← (collectAxioms name : CoreM (Array Name)).toIO
        { fileName := "Check.lean", fileMap := default } { env }
      for a in axioms do unless axiomsAllowed.contains a do fail s!"{name}: rests on {a}"
      return some info.type
    let want := mkApp2 (mkConst `Bzip2Amd64.Ok) (mkConst (ns.str "size")) lines
    unless (← check ok) == some want do fail s!"{ok}: does not state Ok size lines"
    for t in theorems do
      if level == "L0" && t == ok.toString then continue
      let some type ← check t.toName | continue
      if level == "L0" then continue
      unless type.isAppOfArity `Bzip2Amd64.CallOk 4 do
        fail s!"level {level}: {t} does not state CallOk"
        continue
      unless type.getAppArgs[0]! == lines do
        fail s!"{t}: CallOk must use {ns}.lines"
      if functional && !appliesOracle env type.appArg! oracle.toName then
        fail s!"{t}: postcondition must apply {oracle}"
  | _ => fail s!"record: unknown level {level}"
  return if (← failures.get) == 0 then 0 else 1
