#!/bin/sh
# Run a command in the toolchain image afe-bzip2-refinedc:dev (images/bzip2-refinedc/Dockerfile),
# memory-capped, as you, in this directory, with the repository mounted at its own path:
#   ./rc.sh refinedc check fn/BZ2_hbAssignCodes/BZ2_hbAssignCodes.c
# Fleet agents do not need it: their commands already run in that image.
here=$(cd "$(dirname "$0")" && pwd)
top=$(cd "$here/../../.." && pwd)
exec docker run --rm --init --user "$(id -u):$(id -g)" --network none \
  --memory="${RC_MEMORY:-12g}" --memory-swap="${RC_MEMORY:-12g}" -e HOME=/tmp \
  -v "$top:$top" -w "$here" "${RC_IMAGE:-afe-bzip2-refinedc:dev}" bash -lc '"$@"' rc "$@"
