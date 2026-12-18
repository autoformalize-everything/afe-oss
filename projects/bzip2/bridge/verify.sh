#!/bin/sh
# The bridge's whole-library check, in the image (afe-bzip2-bridge:dev), from any directory:
#   1. the shared library (Semantics, Link, Proofs/) builds with no warning;
#   2. the globals and the linked library (Lifted/) are what the lifter generates now, and build;
#   3. bridge/check-task.sh passes for every function that has a results record;
#   4. the tests of that check's rules about quirks: a record that needs a quirk it does not list,
#      lists one no theorem needs, or one that is not a field of `Quirks`, fails
#      (tests/run-checks.sh);
#   5. the tests of the semantics' rules: for each rule of the strict memory model, a case where
#      it fires and the nearest case where it does not, and the quirks on and off
#      (tests/run-rules.sh);
#   6. the differential test: the lifted library, run in Lean, compresses and decompresses like
#      the C library, with no UB and fully defined output (tests/run-library.sh; skipped with
#      BRIDGE_SKIP_RUN=1).
set -eu
cd "$(dirname "$0")/.."
mkdir -p bridge/build
fail=0

log=bridge/build/shared.log
shared=$(cd bridge && find Bzip2/Bridge -name '*.lean' ! -path '*/Lifted/*' | sed 's/\.lean$//; s#/#.#g; s/^/+/')
if lake build $shared > "$log" 2>&1; then
  if grep -E "^warning: bridge/" "$log" | grep -vq "module system"; then
    grep -A6 -E "^warning: bridge/" "$log" | grep -v "module system" | head -40
    echo "bridge: warnings in the shared library"; fail=1
  fi
else
  grep -E "^error" -A8 "$log" | head -60; echo "bridge: the shared library does not build"; exit 1
fi

python3 bridge/tools/lift_llvm.py --all --check > bridge/build/lift.log 2>&1 \
  || { grep -v ": ok$" bridge/build/lift.log; fail=1; }
lake build +Bzip2.Bridge.Lifted.Library > bridge/build/library.log 2>&1 \
  || { grep -E "^error" -A8 bridge/build/library.log | head -40; echo "bridge: the library does not build"; fail=1; }

n=0; bad=""
for rec in bridge/results/*.toml; do
  f=$(basename "$rec" .toml)
  n=$((n + 1))
  if ! bridge/check-task.sh "$f" > "bridge/build/check-$f.log" 2>&1; then
    grep "check-task: FAIL" "bridge/build/check-$f.log"; bad="$bad $f"; fail=1
  fi
done
echo "bridge: check-task: $n functions${bad:+, failed:$bad}"
grep -h '^level' bridge/results/*.toml | sort | uniq -c | sed 's/^/bridge: /'

sh bridge/tests/run-checks.sh > bridge/build/run-checks.log 2>&1 \
  || { cat bridge/build/run-checks.log; fail=1; }
tail -1 bridge/build/run-checks.log

sh bridge/tests/run-rules.sh > bridge/build/run-rules.log 2>&1 \
  || { cat bridge/build/run-rules.log; fail=1; }

if [ "${BRIDGE_SKIP_RUN:-0}" != 1 ]; then
  sh bridge/tests/run-library.sh > bridge/build/run-library.log 2>&1 \
    || { cat bridge/build/run-library.log; fail=1; }
fi

[ "$fail" = 0 ] && echo "bridge: ok" || { echo "bridge: FAILED"; exit 1; }
