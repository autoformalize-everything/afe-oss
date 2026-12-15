#!/bin/sh
# Build Rocq files and everything they import, recompiling only what is out of date:
#   ./build.sh fn/bsW/Verif.v
# For one file by hand: coqc $(python3 tools/check_task.py --coqargs) fn/bsW/Verif.v
# In the fleet's container it runs directly; on a host it re-runs itself through vst.sh.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
# Inside the image the switch is at /home/opam/.opam/4.14; a host may have its own, other coqc.
if [ ! -x /home/opam/.opam/4.14/bin/coqc ]; then
  exec "$here/vst.sh" ./build.sh "$@"
fi
exec python3 "$here/tools/check_task.py" --build "$@"
