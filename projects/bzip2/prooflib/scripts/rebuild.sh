#!/bin/bash
# Rebuild and check everything in projects/bzip2/prooflib from scratch, outside the image (the
# image, images/bzip2-prooflib/Dockerfile, does steps 1 and 2 once and keeps the result):
#
#   1. check out code-verification at $COMMIT from our fork $REPO (branch `afe`, upstream
#      google-deepmind/code-verification plus ours) into vendor/, or use the checkout at
#      $CODE_VERIFICATION, and build its Lean packages (asm-core, arm64, prooflib-core,
#      prooflib-arm64 and its VDec library, on the engine's own lean-toolchain, which
#      ../lean-toolchain copies) and the Rust tools (elf2lean, arm64-decompile, bv-smt);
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
REPO=https://github.com/autoformalize-everything/code-verification
COMMIT=d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979   # on the fork's branch `afe`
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
  git clone "$REPO" "$cv"
fi
git -C "$cv" cat-file -e "$COMMIT^{commit}" 2> /dev/null || git -C "$cv" fetch -q "$REPO" afe
git -C "$cv" checkout -q --detach "$COMMIT"
[ "$(git -C "$cv" rev-parse HEAD)" = "$COMMIT" ]
if [ "$cv" != "$here/vendor/code-verification" ]; then
  mkdir -p vendor
  ln -sfn "$cv" vendor/code-verification
fi
cmp -s "$cv/lean-toolchain" lean-toolchain \
  || { echo "rebuild: lean-toolchain is not the engine's ($cv/lean-toolchain)" >&2; exit 1; }
run "ProofLib (prooflib-arm64, and what it requires)" lake -d "$cv/arm64-semantics/ProofLib/Arm64" build
run "VDec" lake -d "$cv/arm64-semantics/ProofLib/Arm64" build VDec
run "Rust tools" cargo build --release --locked \
  --manifest-path "$cv/arm64-semantics/tools/Cargo.toml" \
  --bin elf2lean --bin arm64-decompile --bin bv-smt

# 2. the machine code
objects/build.sh

# 3. everything else
run "verify" ./verify.sh -j 4
echo "rebuild: ok"
