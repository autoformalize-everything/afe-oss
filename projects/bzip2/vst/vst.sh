#!/bin/sh
# Run a command in the VST toolchain image, memory-capped, from this directory, on a host:
#   ./vst.sh coqc --version
#   ./vst.sh ./check-task.sh BZ2_hbAssignCodes      (check-task.sh does this by itself)
# projects/bzip2 is mounted at its own path, as afe-fleet mounts a worktree, so paths agree
# inside and out. Fleet agents do not need this: their commands already run in the image.
# The image is afe-bzip2-vst:dev (images/bzip2-vst/Dockerfile); VST_IMAGE overrides it.
here=$(cd "$(dirname "$0")" && pwd)
proj=$(cd "$here/.." && pwd)
exec docker run --rm --memory="${VST_MEMORY:-12g}" --memory-swap="${VST_MEMORY:-12g}" \
  --network=none --user "$(id -u):$(id -g)" -e HOME=/tmp \
  -v "$proj:$proj" -w "$here" "${VST_IMAGE:-afe-bzip2-vst:dev}" \
  bash -lc '"$@"' vst "$@"
