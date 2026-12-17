#!/bin/bash
# verify.sh: check-task.sh for every function with a results record (trial/CONTRACT.md §5),
# then a summary: functions per level, and the failures. Exit 1 if any check fails.
#   verify.sh [-j N]     (N checks at once, default 1; each `lake build` is itself parallel)
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
jobs=1
[ "${1:-}" = -j ] && jobs="$2"
[ -x scripts/use-image-packages.sh ] && scripts/use-image-packages.sh
# The shared modules first, so that parallel checks do not build them twice.
lake build Bzip2ProofLib || { echo "verify: FAIL: lake build Bzip2ProofLib"; exit 1; }
logs="$(mktemp -d)"
trap 'rm -rf "$logs"' EXIT
ls results/*.toml | sed 's|results/||; s|\.toml$||' \
  | xargs -P "$jobs" -I{} sh -c './check-task.sh "$1" > "$2/$1.log" 2>&1; echo $? > "$2/$1.rc"' _ {} "$logs"
fails=0
for rc in "$logs"/*.rc; do
  f="$(basename "$rc" .rc)"
  if [ "$(cat "$rc")" != 0 ]; then
    fails=$((fails + 1))
    grep -h '^check-task: FAIL' "$logs/$f.log" || echo "check-task: FAIL $f: (see its log)"
  fi
done
echo "verify: levels:"
grep -h '^level' results/*.toml | sort | uniq -c
echo "verify: $(ls results/*.toml | wc -l) records, $fails failing"
[ $fails -eq 0 ]
