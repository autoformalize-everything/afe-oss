#!/bin/sh
# In the afe-bzip2-prooflib image: point vendor/code-verification at the image's prebuilt,
# read-only checkout of code-verification (/opt/code-verification, from our fork
# autoformalize-everything/code-verification, branch `afe`: the Lean packages asm-core, arm64,
# prooflib-core and prooflib-arm64 with VDec built) instead of cloning and building it here
# (scripts/rebuild.sh; 2.4 GB). The fleet runs it at the start of every attempt (`prepare`);
# check-task.sh and verify.sh run it too. Outside the image it does nothing: scripts/rebuild.sh
# makes vendor/ there.
set -eu
cd "$(dirname "$0")/.."
image=/opt/code-verification
commit=d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979
[ -d "$image" ] || exit 0
if [ "$(git -C "$image" rev-parse HEAD)" != "$commit" ]; then
  echo "use-image-packages: $image is not at $commit; rebuild the image" >&2
  exit 1
fi
mkdir -p vendor
if [ -L vendor/code-verification ] || [ ! -e vendor/code-verification ]; then
  ln -sfn "$image" vendor/code-verification
fi
