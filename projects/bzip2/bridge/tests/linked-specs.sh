#!/bin/sh
# Discover, build and audit every linked specification. Run from projects/bzip2.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/linked-specs
mkdir -p "$out"
if ! lake build bridge/Bzip2/Bridge/Linked/*.lean > "$out/build.log" 2>&1; then
  tail -60 "$out/build.log"
  exit 1
fi
if grep -F 'warning: bridge/Bzip2/Bridge/Linked/' "$out/build.log"; then
  echo 'linked-specs: warning in a linked module'
  exit 1
fi
python3 - "$out/Audit.lean" <<'PY'
from pathlib import Path
import sys
modules = sorted(p.stem for p in Path('bridge/Bzip2/Bridge/Linked').glob('*.lean') if p.stem != 'Basic')
if not modules:
    raise SystemExit('linked-specs: no modules found')
source = 'import Lean\n' + ''.join(f'import Bzip2.Bridge.Linked.{name}\n' for name in modules)
source += '''\nopen Lean Elab Command in
#eval show CommandElabM Unit from do
  let theorems := [
'''
source += ',\n'.join(f'    `Bzip2.Bridge.Linked.{name}.linked_spec' for name in modules) + '\n'
source += '''  ]
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in theorems do
    let info ← getConstInfo thm
    unless info.isTheorem do
      throwError "{thm} must be a theorem"
    let some idx := env.getModuleIdxFor? thm
      | throwError "no defining module for {thm}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == thm.getPrefix do
      throwError "{thm} is declared in {owner}, expected {thm.getPrefix}"
    let axioms ← liftCoreM (Lean.collectAxioms thm)
    IO.println s!"{thm} axioms: {axioms.toList}"
    let extra := axioms.filter (fun ax => !allowed.contains ax)
    unless extra.isEmpty do
      logError m!"{thm} depends on unexpected axioms: {extra.toList}"
'''
Path(sys.argv[1]).write_text(source)
PY
if ! lake env lean "$out/Audit.lean" > "$out/audit.log" 2>&1; then
  cat "$out/audit.log"
  exit 1
fi
if grep -F 'warning:' "$out/audit.log"; then
  echo 'linked-specs: warning in axiom audit'
  exit 1
fi
cat "$out/audit.log"
