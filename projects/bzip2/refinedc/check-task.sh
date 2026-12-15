#!/bin/sh
# The fleet's check of one function of the RefinedC track (trial/CONTRACT.md §5):
#
#   refinedc/check-task.sh <f>          # <f> as in trial/targets.tsv
#
# Exits 0 only if results/<f>.toml is complete, fn/<f>/<f>.c is upstream's text plus annotation
# lines, and, from a clean state, RefinedC regenerates and Rocq builds everything for <f>, with the
# level's checks (tools/check_task.py lists them). Failures are printed on lines starting with
# `check-task: FAIL`. Inside the toolchain image (afe-bzip2-refinedc:dev) it runs directly;
# elsewhere it runs itself in that image, memory-capped. Works from any directory.
set -eu
[ $# -eq 1 ] || { echo "usage: $0 <function>" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
if command -v refinedc >/dev/null 2>&1; then
  exec python3 "$here/tools/check_task.py" "$1"
fi
top=$(cd "$here/../../.." && pwd)
exec docker run --rm --init --user "$(id -u):$(id -g)" --network none \
  --memory="${RC_MEMORY:-12g}" --memory-swap="${RC_MEMORY:-12g}" -e HOME=/tmp \
  -v "$top:$top" -w "$here" "${RC_IMAGE:-afe-bzip2-refinedc:dev}" \
  python3 "$here/tools/check_task.py" "$1"
