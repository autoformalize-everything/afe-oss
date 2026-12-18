#!/bin/sh
# Check a checkout of code-verification (a change to the engine, such as one in our fork
# autoformalize-everything/code-verification) against this track: it must still lift every
# function as committed, and every certificate and proof here must still check against it.
#
#   scripts/engine-check.sh ENGINE [NEW...]
#   scripts/engine-check.sh --seed-only ENGINE
#
# 1. In the afe-bzip2-prooflib image, start ENGINE's builds from the image's prebuilt engine
#    (/opt/code-verification): copy each Lake package's .lake where ENGINE has none (Lake then
#    rebuilds only the modules ENGINE changed and what imports them), and the Cargo registry to
#    $HOME/.cargo-engine when $CARGO_HOME is read-only. --seed-only stops here.
# 2. Build ENGINE's arm64-decompile (offline).
# 3. Point vendor/code-verification at ENGINE (PROOFLIB_ENGINE, which use-image-packages.sh and
#    prooflib.py follow).
# 4. Every function with blocks: regenerate them with ENGINE's decompiler and compare them with
#    the committed ones (prooflib.py regen-check --blocks-only).
# 5. NEW functions, which do not decompile at the pinned engine: write their decompile.toml
#    (prooflib.py init, from `arm64-decompile --inspect`) and their blocks, in this checkout.
# 6. lake build: the atoms, every function's blocks and certificate, and every proof, against
#    ENGINE's ProofLib.
#
# This changes this checkout (vendor/, and fn/<NEW>/, which a later run writes again): run it in
# a scratch clone.
set -eu
cd "$(dirname "$0")/.."
seed_only=false
[ "${1:-}" = --seed-only ] && { seed_only=true; shift; }
[ $# -ge 1 ] || { echo "usage: scripts/engine-check.sh [--seed-only] ENGINE [NEW...]" >&2; exit 2; }
engine=$(cd "$1" && pwd)
shift
[ -d "$engine/arm64-semantics/ProofLib/Arm64" ] || { echo "engine-check: $engine is not a checkout of code-verification" >&2; exit 2; }

image=/opt/code-verification
if [ -d "$image" ]; then
  for d in arm64-semantics/Arm64 arm64-semantics/AsmCore arm64-semantics/ProofLib/Core \
           arm64-semantics/ProofLib/Arm64; do
    if [ -d "$image/$d/.lake" ] && [ ! -e "$engine/$d/.lake" ]; then
      echo "engine-check: seed $d/.lake from $image"
      cp -a "$image/$d/.lake" "$engine/$d/.lake"
      chmod -R u+w "$engine/$d/.lake"
    fi
  done
fi
if [ -n "${CARGO_HOME:-}" ] && [ ! -w "$CARGO_HOME" ]; then
  if [ ! -e "$HOME/.cargo-engine" ]; then
    echo "engine-check: seed \$HOME/.cargo-engine from $CARGO_HOME"
    cp -a "$CARGO_HOME" "$HOME/.cargo-engine"
    chmod -R u+w "$HOME/.cargo-engine"
  fi
  export CARGO_HOME="$HOME/.cargo-engine"
fi
$seed_only && exit 0

echo "== engine-check: build arm64-decompile in $engine"
(cd "$engine/arm64-semantics/tools" && cargo build --release --offline --locked --bin arm64-decompile)
export PROOFLIB_ENGINE="$engine"
scripts/use-image-packages.sh

echo "== engine-check: regenerate every function's blocks and compare"
fails=0
for d in fn/*/; do
  f=$(basename "$d")
  [ -e "fn/$f/decompile.toml" ] || continue
  if python3 scripts/prooflib.py regen-check --blocks-only "$f" > /dev/null 2>&1; then
    echo "$f: same"
  else
    echo "$f: DIFFERS"
    python3 scripts/prooflib.py regen-check --blocks-only "$f" | head -20 || true
    fails=$((fails + 1))
  fi
done

for f in "$@"; do
  echo "== engine-check: $f: init and decompile"
  if git ls-files --error-unmatch "fn/$f/decompile.toml" > /dev/null 2>&1; then
    echo "engine-check: fn/$f/decompile.toml is committed; $f is not new" >&2
    fails=$((fails + 1))
    continue
  fi
  rm -rf "fn/$f"  # from an earlier run
  python3 scripts/prooflib.py init "$f" && python3 scripts/prooflib.py decomp "$f" \
    || { echo "$f: FAILED to decompile"; fails=$((fails + 1)); }
done

echo "== engine-check: lake build (atoms, blocks and certificates, proofs)"
lake build Bzip2ProofLib Fn || { echo "engine-check: FAIL: lake build"; exit 1; }
[ $fails -eq 0 ] || { echo "engine-check: FAIL: $fails function(s) differ or do not decompile"; exit 1; }
echo "engine-check: ok"
