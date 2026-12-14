#!/bin/sh
# The C bridge's checks (WS6), from projects/bzip2 in the project's image:
#   1. every lifted module is what bridge/tools/lift_llvm.py generates from the vendored source
#      with this compiler (the source, the compiler or the lifter did not change under it);
#   2. the Bzip2Bridge library builds, with no warning in bridge/;
#   3. the theorems in bridge/axioms.lean rest on propext, Classical.choice and Quot.sound only.
set -eu
cd "$(dirname "$0")/.."
mkdir -p bridge/build
fail=0

# The lifted modules: source file, functions, module name.
python3 bridge/tools/lift_llvm.py huffman.c BZ2_hbAssignCodes --module Huffman --check || fail=1

log=bridge/build/lake.log
if lake build Bzip2Bridge > "$log" 2>&1; then
  if grep -E "^warning: bridge/" "$log" | grep -vq "module system"; then
    grep -A6 -E "^warning: bridge/" "$log" | head -80
    echo "bridge: warnings in bridge/"; fail=1
  fi
else
  grep -E "^(error|warning)" -A12 "$log" | head -80; echo "bridge: build failed"; exit 1
fi

lake env lean bridge/axioms.lean > bridge/build/axioms.log 2>&1 || { cat bridge/build/axioms.log; exit 1; }
python3 - bridge/build/axioms.log <<'PY' || fail=1
import re, sys
text = open(sys.argv[1]).read()
ok = {"propext", "Classical.choice", "Quot.sound"}
found = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
if not found:
    sys.exit(f"bridge: no axiom report in {sys.argv[1]}:\n{text}")
bad = [(t, a) for t, a in found if set(x.strip() for x in a.split(",") if x.strip()) - ok]
for t, a in bad:
    print(f"bridge: {t} rests on {a}")
print(f"bridge: axioms: {len(found) - len(bad)} of {len(found)} theorems on the standard axioms only")
sys.exit(1 if bad else 0)
PY

[ "$fail" = 0 ] && echo "bridge: ok" || { echo "bridge: FAILED"; exit 1; }
