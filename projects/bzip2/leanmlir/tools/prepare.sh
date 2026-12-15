#!/bin/sh
# Link this checkout to a built, patched Lean-MLIR: .lean-mlir (the Lake path dependency `SSA`)
# and .lake/packages (Mathlib and the rest). In the image (afe-bzip2-leanmlir:dev) that is the
# read-only /opt/lean-mlir; outside it, build/lean-mlir, which `verify.sh --setup` clones, patches
# and builds. The fleet runs this at the start of every attempt (project.toml `prepare`); so do
# check-task.sh and verify.sh. Works from any directory.
set -eu
cd "$(dirname "$0")/.."
if [ -d /opt/lean-mlir ]; then
  target=/opt/lean-mlir
  # The image must carry exactly this checkout's patches.
  a=$(cd patches && ls *.patch | sort); b=$(cd /opt/lean-mlir/.bzip2-patches && ls *.patch | sort)
  [ "$a" = "$b" ] || { echo "prepare: patches/ differs from the image's patches: rebuild afe-bzip2-leanmlir:dev" >&2; exit 1; }
  for p in patches/*.patch; do
    cmp -s "$p" "/opt/lean-mlir/.bzip2-patches/$(basename "$p")" \
      || { echo "prepare: $p differs from the image's: rebuild afe-bzip2-leanmlir:dev" >&2; exit 1; }
  done
elif [ -d build/lean-mlir/.lake/packages ]; then
  target=$(pwd)/build/lean-mlir
else
  echo "prepare: no /opt/lean-mlir (not in the image) and no build/lean-mlir: run ./verify.sh --setup" >&2
  exit 1
fi
ln -sfn "$target" .lean-mlir
mkdir -p .lake
if [ -L .lake/packages ] || [ ! -e .lake/packages ]; then
  ln -sfn "$target/.lake/packages" .lake/packages
fi
