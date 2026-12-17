#!/bin/sh
# Run check-task.sh for every function that has a results record (trial/CONTRACT.md §5):
#
#   refinedc/verify.sh [-j N]           # N checks at a time (default 2)
#
# Each check builds in its own _build_check/<f>, so checks can run in parallel. Prints one line
# per function and a summary; the full output of each is in _build_check/<f>.out. Exits 1 if any
# check fails. Inside the toolchain image it runs directly; elsewhere it runs itself in the image
# (one container for all checks, memory-capped). Works from any directory.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
jobs=2
if [ "${1:-}" = "-j" ]; then jobs=$2; shift 2; fi
if ! command -v refinedc >/dev/null 2>&1; then
  top=$(cd "$here/../../.." && pwd)
  exec docker run --rm --init --user "$(id -u):$(id -g)" --network none \
    --memory="${RC_MEMORY:-12g}" --memory-swap="${RC_MEMORY:-12g}" -e HOME=/tmp \
    -v "$top:$top" -w "$here" "${RC_IMAGE:-afe-bzip2-refinedc:dev}" sh "$here/verify.sh" -j "$jobs"
fi
cd "$here"
mkdir -p _build_check
ls results/*.toml | sed 's|results/||; s|\.toml$||' | \
  xargs -P "$jobs" -I{} sh -c \
    'if sh ./check-task.sh {} > _build_check/{}.out 2>&1; then echo "ok   {}"; else echo "FAIL {}"; fi' \
  | tee _build_check/verify.summary
total=$(wc -l < _build_check/verify.summary)
failed=$(grep -c '^FAIL' _build_check/verify.summary || true)
echo "verify: $((total - failed)) of $total functions pass check-task.sh"
[ "$failed" -eq 0 ]
