#!/bin/bash
# Rebuild and check everything in projects/bzip2/prooflib from scratch, outside the image (the
# image, images/bzip2-prooflib/Dockerfile, does steps 1 and 2 once and keeps the result):
#
#   1. check out google-deepmind/code-verification at $COMMIT (into vendor/, or use the
#      checkout at $CODE_VERIFICATION) and build its Lean libraries (Arm64, ProofLib, VDec) and
#      the Rust tools (rust-obj2lean, arm64-decompile, bv-smt);
#   2. compile the seven objects (objects/build.sh: needs clang 22.1.8, as $CLANG) and check them
#      against objects/SHA256SUMS;
#   3. verify.sh: for every function with a record, check-task.sh (regenerates the atoms and the
#      decompiled blocks and compares them with what is committed, builds, checks the theorems).
#
# Needs git, clang 22.1.8 with the AArch64 glibc headers, cargo/rustup (the repo pins its
# toolchain), elan. Every heavy step runs under a 12 GB memory cap (systemd-run, if present) and
# is timed.
# Usage: scripts/rebuild.sh            (from anywhere)
set -euo pipefail
COMMIT=72cffaefbd014bdc9dea1765251eb851cf02914a
here="$(cd "$(dirname "$0")/.." && pwd)"
cd "$here"
cv="${CODE_VERIFICATION:-$here/vendor/code-verification}"

run() {  # run LABEL CMD...: under the memory cap, timed
  local label=$1; shift
  local cap=()
  if command -v systemd-run > /dev/null && [ -z "${NO_MEMORY_CAP:-}" ]; then
    cap=(systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0)
  fi
  echo "== $label"
  "${cap[@]}" /usr/bin/time -f "== $label: %e s wall, peak RSS %M KB" "$@"
}

# 1. code-verification
if [ ! -d "$cv/.git" ]; then
  git clone https://github.com/google-deepmind/code-verification "$cv"
fi
git -C "$cv" checkout -q --detach "$COMMIT"
[ "$(git -C "$cv" rev-parse HEAD)" = "$COMMIT" ]
if [ "$cv" != "$here/vendor/code-verification" ]; then
  mkdir -p vendor
  ln -sfn "$cv" vendor/code-verification
fi
run "ProofLib (and Arm64)" lake -d "$cv/arm64-semantics/ProofLib" build
run "VDec" lake -d "$cv/arm64-semantics/ProofLib" build VDec
run "Rust tools" cargo build --release --locked \
  --manifest-path "$cv/arm64-semantics/tools/Cargo.toml" \
  --bin rust-obj2lean --bin arm64-decompile --bin bv-smt

# 2. the machine code
objects/build.sh

# 3. everything else
run "verify" ./verify.sh -j 4
echo "rebuild: ok"
