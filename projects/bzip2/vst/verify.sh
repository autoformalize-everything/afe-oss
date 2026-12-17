#!/bin/sh
# Run check-task.sh for every function that has a results record; exit 1 if any fails.
#   ./verify.sh
# One container for the whole run on a host (re-runs itself through vst.sh), so that the shared
# Clight is compiled once. Prints one summary line per function, then the totals.
set -u
here=$(cd "$(dirname "$0")" && pwd)
# Inside the image the switch is at /home/opam/.opam/4.14; a host may have its own, other coqc.
if [ ! -x /home/opam/.opam/4.14/bin/coqc ]; then
  exec "$here/vst.sh" ./verify.sh "$@"
fi
cd "$here"
ok=0; bad=0; failed=""
mkdir -p _build
for r in results/*.toml; do
  f=$(basename "$r" .toml)
  if python3 tools/check_task.py "$f" > "_build/verify-$f.log" 2>&1; then
    ok=$((ok + 1)); tail -n 1 "_build/verify-$f.log"
  else
    bad=$((bad + 1)); failed="$failed $f"; grep '^check-task: FAIL' "_build/verify-$f.log" | head -n 5
  fi
done
echo "verify: $ok passed, $bad failed${failed:+:$failed}"
[ "$bad" -eq 0 ]
