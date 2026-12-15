#!/bin/sh
# The check that says a function's task is done (trial/CONTRACT.md section 5):
#   ./check-task.sh BZ2_hbAssignCodes
# Exits 0 only if results/<f>.toml is complete, the C is upstream's, the committed Clight
# regenerates, fn/<f>/ builds from clean with no holes, and each theorem rests only on the
# allowed axioms and states the recorded level (tools/check_task.py lists every check).
# Failures are printed on lines starting with `check-task: FAIL`.
# In the fleet's container it runs directly; on a host without coqc it re-runs itself in the
# afe-bzip2-vst:dev image through vst.sh (memory-capped).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
[ $# -eq 1 ] || { echo "usage: $0 <function>"; exit 2; }
# Inside the image the switch is at /home/opam/.opam/4.14; a host may have its own, other coqc.
if [ ! -x /home/opam/.opam/4.14/bin/coqc ]; then
  exec "$here/vst.sh" ./check-task.sh "$@"
fi
exec python3 "$here/tools/check_task.py" "$1"
