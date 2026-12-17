#!/bin/sh
# In the afe-bzip2-prooflib image: point vendor/code-verification at the image's prebuilt,
# read-only checkout of google-deepmind/code-verification (/opt/code-verification: Arm64,
# ProofLib and VDec built) instead of cloning and building it here (13 minutes, 2.6 GB). The
# fleet runs it at the start of every attempt (`prepare`); check-task.sh and verify.sh run it too.
# Outside the image it does nothing: scripts/rebuild.sh makes vendor/ there.
set -eu
cd "$(dirname "$0")/.."
image=/opt/code-verification
commit=72cffaefbd014bdc9dea1765251eb851cf02914a
[ -d "$image" ] || exit 0
if [ "$(git -C "$image" rev-parse HEAD)" != "$commit" ]; then
  echo "use-image-packages: $image is not at $commit; rebuild the image" >&2
  exit 1
fi
mkdir -p vendor
if [ -L vendor/code-verification ] || [ ! -e vendor/code-verification ]; then
  ln -sfn "$image" vendor/code-verification
fi
