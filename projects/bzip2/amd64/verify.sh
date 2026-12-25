#!/bin/bash
# verify.sh [-j N]: the whole track from clean: the objects, every listing, and check-task.sh for
# every record, N at once (default 8). Exit 1 if any check fails or a target has no record.
set -uo pipefail
cd "$(dirname "$0")"
jobs=8; [ "${1:-}" = -j ] && jobs="$2"
scripts/use-image-packages.sh || exit 1
rm -rf objects/build .lake/build/lib/lean/fn .lake/build/ir/fn
objects/build.sh || { echo "verify: FAIL: objects"; exit 1; }
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$jobs}" lake build Bzip2Amd64 Fn > objects/build/lake.log 2>&1 \
  || { echo "verify: FAIL: lake build"; grep -m20 -E "^error" objects/build/lake.log; }
logs=$(mktemp -d); trap 'rm -rf "$logs"' EXIT
tail -n +2 ../trial/targets.tsv | cut -f2 \
  | NO_REBUILD=1 xargs -P "$jobs" -I{} sh -c './check-task.sh "$1" > "$2/$1" 2>&1 || touch "$2/$1.bad"' _ {} "$logs"
bad=$(find "$logs" -name '*.bad' | wc -l)
grep -h 'check-task: FAIL' "$logs"/* | sort -u
grep -h '^level' results/*.toml | sort | uniq -c
echo "verify: $(tail -n +2 ../trial/targets.tsv | wc -l) functions, $bad failing"
[ "$bad" -eq 0 ]
