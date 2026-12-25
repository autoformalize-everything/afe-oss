#!/bin/bash
# check-task.sh <f>: the check that says a prooflib task for function <f> is done
# (trial/CONTRACT.md §5). Exits 0 only if all of these hold, starting from a clean build of <f>:
#
#   1. results/<f>.toml parses and has every field; its level is L0..L4 (or "none" with `blocked`);
#   2. the upstream C sources match objects/SOURCES.sha256;
#   3. <f>'s object recompiles (objects/build.sh, the pinned clang) to the bytes in objects/SHA256SUMS;
#   4. its object's atoms (Bzip2ProofLib/Atoms/<Obj>.lean) and <f>'s decompiled blocks
#      (fn/<f>/Decomp.lean, from fn/<f>/decompile.toml) regenerate to what is committed;
#   5. every module under fn/<f>/ builds (its old build outputs are deleted first);
#   6. no `sorry`, `admit` or `axiom` declaration under fn/<f>/;
#   7. each theorem in `theorems` is declared under fn/<f>/, depends only on propext,
#      Classical.choice and Quot.sound, and mentions <f>'s code atom; from L1 its conclusion is
#      an `AbiCallOk`, `FnSpecAt` or `StrictAbiCallOk` statement; from L2 it involves `oracle`;
#      from L3 each of `uses` has a record at L2 or above, or at L1 if oracle-map.tsv gives it
#      no Oracle function.
#
# Each failure is printed on a line starting with `check-task: FAIL`. Run it in the
# afe-bzip2-prooflib image (or anywhere with clang 22.1.8, the engine's tools and vendor/).
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
f="${1:?usage: check-task.sh <function>}"
status=0
fail() { echo "check-task: FAIL $f: $*"; status=1; }

# 0. The prebuilt engine, if this is the image.
[ -x scripts/use-image-packages.sh ] && scripts/use-image-packages.sh

# 1. The record.
tmpd="$(mktemp -d)"
trap 'rm -rf "$tmpd"' EXIT
python3 scripts/prooflib.py record "$f" 2> "$tmpd/vars" || status=1
level=; object=; oracle=; theorems=; atom=
eval "$(grep -E '^(level|object|oracle|theorems|atom)=' "$tmpd/vars")"
[ -n "$object" ] || { echo "check-task: $f: FAILED"; exit 1; }

# 2. Upstream sources.
# Compared with a fresh list of the nine inputs, not read by `sha256sum -c`: that skips comments,
# malformed lines and files the list leaves out.
sources=(blocksort.c huffman.c crctable.c randtable.c compress.c decompress.c bzlib.c bzlib.h bzlib_private.h)
if ! fresh=$(cd ../upstream && sha256sum "${sources[@]}" 2>&1); then
  fail "cannot hash the upstream C sources: $fresh"
elif ! d=$(diff <(printf '%s\n' "$fresh") objects/SOURCES.sha256 2>&1); then
  fail "upstream C sources differ from objects/SOURCES.sha256: $(printf '%s\n' "$d" | grep '^[<>d]' | tr '\n' ' ')"
fi

# 3 and 4 hold a lock: checks running in parallel (verify.sh -j) share objects/build/.
mkdir -p objects/build
exec 9> objects/build/.lock
flock 9

# 3. The object.
rm -f "objects/build/$object.o"
objects/build.sh "$object" || fail "objects/build/$object.o does not match objects/SHA256SUMS"

# 4. Generated Lean.
if [ -f "objects/build/$object.o" ]; then
  python3 scripts/prooflib.py regen-check "$f" || status=1
fi
flock -u 9
if [ "$level" != none ] && [ ! -f "fn/$f/Decomp.lean" ]; then
  fail "level $level but no fn/$f/Decomp.lean (decompiled blocks)"
fi

# 5. Build, from clean.
# The search starts at fn/, so that an unreadable directory is an error and only a missing one is not.
files=(); mods=()
if ! found=$(find -L fn -path "fn/$f/*" -name '*.lean' 2>&1); then
  fail "cannot list the Lean files of fn/$f: $found"
elif [ -n "$found" ]; then
  mapfile -t files <<< "$found"
  mods=("${files[@]%.lean}"); mods=("${mods[@]//\//.}")
fi
rm -rf ".lake/build/lib/lean/fn/$f" ".lake/build/ir/fn/$f"
if [ ${#mods[@]} -gt 0 ]; then
  lake build "${mods[@]}" || fail "lake build of fn/$f failed"
elif [ "$level" != none ]; then
  fail "no Lean modules under fn/$f/"
fi

# 6. Holes.
if [ ${#files[@]} -gt 0 ]; then
  # lean_holes.py exits 1 for a hole, and so does Python when the script itself fails.
  holes=$(python3 ../tools/lean_holes.py "${files[@]}" 2>&1) \
    || fail "sorry/admit/axiom under fn/$f, or the scan failed: $holes"
fi

# 7. The theorems.
if [ "$level" != none ] && [ -n "$theorems" ] && [ $status -eq 0 ]; then
  n=${level#L}
  chk="$tmpd/CheckTheorems.lean"
  {
    for m in "${mods[@]}"; do echo "import $m"; done
    cat <<EOF
open Lean Meta

/-- Constants reachable from \`roots\` through the definitions of this project and the Oracle. -/
partial def ourClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let ours (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      (\`Bzip2ProofLib).isPrefixOf m || (\`fn).isPrefixOf m || (\`Bzip2).isPrefixOf m
    | none => false
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if ours n then
      if let some ci := env.find? n then
        todo := ci.type.getUsedConstants.toList ++ todo
        if let some v := ci.value? (allowOpaque := true) then
          if !ci.isTheorem then todo := v.getUsedConstants.toList ++ todo
  return seen

#eval show MetaM Unit from do
  let env ← getEnv
  let f := "$f"
  let level := $n
  let atom := "$atom"
  let oracle := "$oracle"
  for t in "$theorems".splitOn " " do
    let thm := t.toName
    let fail (msg : String) : MetaM Unit := IO.println s!"check-task: FAIL {f}: {t}: {msg}"
    let some ci := env.find? thm | fail "no such declaration"; continue
    let modOk := match env.getModuleIdxFor? thm with
      | some i => (Name.mkStr \`fn f).isPrefixOf env.header.moduleNames[i.toNat]!
      | none => false
    unless modOk do fail s!"not declared in a module under fn/{f}/"
    unless ci.isTheorem do fail "not a theorem"
    let axs ← collectAxioms thm
    let bad := axs.filter (· ∉ [\`propext, \`Classical.choice, \`Quot.sound])
    unless bad.isEmpty do fail s!"depends on axioms {bad}"
    let reach := ourClosure env #[thm]
    let atomOk := atom != "" && reach.toList.any (fun c => c.toString.endsWith s!".{atom}Atom")
    unless atomOk do fail s!"its statement does not mention {f}'s code atom ({atom}Atom)"
    if level ≥ 1 then
      let concl ← forallTelescope ci.type fun _ b => pure b
      let heads := concl.getUsedConstants.map (·.components.getLast!.toString)
      let strict := concl.getAppFn.isConstOf \`Bzip2ProofLib.StrictAbiCallOk
      unless heads.contains "AbiCallOk" || heads.contains "FnSpecAt" || strict do
        fail "from L1 the conclusion must be an AbiCallOk, FnSpecAt or StrictAbiCallOk statement"
    if level ≥ 2 then
      -- a private oracle (\`private def\`) is matched by its user-facing name
      let o := oracle.toName
      unless reach.toList.any (fun c => c == o || c.toString == oracle || privateToUserName? c == some o) do fail s!"its statement does not involve the oracle {oracle}"
EOF
  } > "$chk"
  # `lake lean`, not `lake env lean`: the engine's packages prooflib-core and prooflib-arm64 both
  # build modules under `ProofLib/`, and Lean's search through LEAN_PATH stops at the first of
  # them (`object file .../ProofLib/Core/.lake/build/lib/lean/ProofLib.olean ... does not exist`);
  # `lake lean` gives Lean each imported module's own file. It also replays the warnings of
  # building the imports, hence the error lines first in the message.
  out=$(lake lean "$chk" 2>&1) \
    || fail "the theorem check did not elaborate: $({ printf '%s\n' "$out" | grep -m5 'error' || printf '%s\n' "$out" | head -5; } | tr '\n' ' ')"
  printf '%s\n' "$out" | grep '^check-task: FAIL' && status=1
fi

if [ $status -eq 0 ]; then echo "check-task: $f: ok ($level)"; else echo "check-task: $f: FAILED"; fi
exit $status
