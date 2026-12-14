#!/bin/bash
# Rebuild and check everything in projects/bzip2/prooflib from scratch:
#
#   1. check out google-deepmind/code-verification at $COMMIT (into vendor/, or use the
#      checkout at $CODE_VERIFICATION) and build its Lean libraries (Arm64, ProofLib) and the
#      Rust tools (rust-obj2lean, arm64-decompile);
#   2. compile upstream huffman.c for AArch64 (Implementation/build.sh) and check the object
#      against the pinned SHA-256 (Implementation/huffman.o.sha256);
#   3. regenerate Bzip2ProofLib/Generated/ from the object and check it matches the committed
#      files (the module doc headers, which record local paths and tool versions, are skipped);
#   4. build the proofs and check that the main theorem rests on the three standard axioms only.
#
# Needs git, clang (with the AArch64 target), cargo/rustup (the repo pins its toolchain), elan.
# Every heavy step runs under a 24 GB memory cap (systemd-run, if present) and is timed.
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
    cap=(systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0)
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
run "Rust tools" cargo build --release --locked \
  --manifest-path "$cv/arm64-semantics/tools/Cargo.toml" \
  --bin rust-obj2lean --bin arm64-decompile
bin="$cv/arm64-semantics/tools/target/release"

# 2. the machine code
sh Implementation/build.sh
(cd Implementation/build && sha256sum -c ../huffman.o.sha256)

# 3. the generated Lean
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"$bin/rust-obj2lean" --config Implementation/translation.toml \
  --module-prefix Bzip2ProofLib.Generated --out-dir "$tmp"
"$bin/arm64-decompile" --config Build/decompile.toml --base-dir "$tmp"
body() { sed '/^\/-!$/,/^-\/$/d' "$1"; }
for f in HuffmanAtoms HbAssignCodesDecomp; do
  diff <(body "$tmp/Bzip2ProofLib/Generated/$f.lean") <(body "Bzip2ProofLib/Generated/$f.lean")
  echo "Bzip2ProofLib/Generated/$f.lean: matches"
done

# 4. the proofs
run "Bzip2ProofLib" lake build
run "axioms" lake env lean Bzip2ProofLib/Axioms.lean > "$tmp/axioms.txt"
cat "$tmp/axioms.txt"
grep -qx "'Bzip2ProofLib.HbAssignCodes.hbAssignCodes_refines' depends on axioms: \[propext, Classical.choice, Quot.sound\]" \
  "$tmp/axioms.txt"
! grep -rnwE 'sorry|admit|axiom|native_decide' Bzip2ProofLib --include='*.lean' \
  | grep -v '^Bzip2ProofLib/Axioms.lean'
echo "rebuild: ok"
