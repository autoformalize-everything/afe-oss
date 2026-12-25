#!/bin/bash
# verify.sh [-j N]: the whole track from clean: the objects, every listing, and check-task.sh for
# every target, N at once (default 8). Exits 0 only if the build succeeds and every target's check
# ran and passed: a target counts as passed only by the mark its successful check leaves.
set -uo pipefail
cd "$(dirname "$0")"
status=0
jobs=8; [ "${1:-}" = -j ] && jobs="$2"
scripts/use-image-packages.sh || exit 1
rm -rf objects/build .lake/build/lib/lean/fn .lake/build/ir/fn
objects/build.sh || { echo "verify: FAIL: objects"; exit 1; }
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$jobs}" lake build Bzip2Amd64 Fn > objects/build/lake.log 2>&1 \
  || { echo "verify: FAIL: lake build"; grep -m20 -E "^error" objects/build/lake.log; status=1; }
logs=$(mktemp -d); trap 'rm -rf "$logs"' EXIT
list=$(tail -n +2 ../trial/targets.tsv | cut -f2) || { echo "verify: FAIL: cannot read the targets"; exit 1; }
[ -n "$list" ] || { echo "verify: FAIL: no targets"; exit 1; }
mapfile -t targets <<< "$list"
printf '%s\n' "${targets[@]}" \
  | NO_REBUILD=1 xargs -P "$jobs" -I{} sh -c './check-task.sh "$1" > "$2/$1.log" 2>&1 && touch "$2/$1.ok"; exit 0' _ {} "$logs" \
  || { echo "verify: FAIL: the checks did not all run"; status=1; }
bad=0
for f in "${targets[@]}"; do
  [ -e "$logs/$f.ok" ] && continue
  bad=$((bad + 1))
  grep -h 'check-task: FAIL' "$logs/$f.log" 2>/dev/null || echo "verify: FAIL: $f: its check did not finish"
done
grep -hoE 'ok \([^)]*\)$' "$logs"/*.log | sort | uniq -c
echo "verify: ${#targets[@]} functions, $bad failing"
[ "$bad" -eq 0 ] && [ "$status" -eq 0 ]
