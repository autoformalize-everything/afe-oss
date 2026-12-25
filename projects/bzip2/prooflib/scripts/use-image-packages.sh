#!/bin/sh
# In the afe-bzip2-prooflib image: point vendor/code-verification at the image's prebuilt,
# read-only checkout of code-verification (/opt/code-verification, from our fork
# autoformalize-everything/code-verification, branch `afe`: the Lean packages asm-core, arm64,
# prooflib-core and prooflib-arm64 with VDec built) instead of cloning and building it here
# (scripts/rebuild.sh; 2.4 GB). The fleet runs it at the start of every attempt (`prepare`);
# check-task.sh and verify.sh run it too. Outside the image it does nothing: scripts/rebuild.sh
# makes vendor/ there.
#
# With PROOFLIB_ENGINE set (scripts/engine-check.sh), vendor/code-verification points at that
# checkout of code-verification instead, whatever its commit.
set -eu
cd "$(dirname "$0")/.."
if [ -n "${PROOFLIB_ENGINE:-}" ]; then
  mkdir -p vendor
  ln -sfn "$PROOFLIB_ENGINE" vendor/code-verification
  exit 0
fi
image=/opt/code-verification
commit=48b00ab3053da848c7e93f90d643757b3cb93936
[ -d "$image" ] || exit 0
if [ "$(git -C "$image" rev-parse HEAD)" != "$commit" ]; then
  echo "use-image-packages: $image is not at $commit; rebuild the image" >&2
  exit 1
fi
mkdir -p vendor
if [ -L vendor/code-verification ] || [ ! -e vendor/code-verification ]; then
  ln -sfn "$image" vendor/code-verification
fi
