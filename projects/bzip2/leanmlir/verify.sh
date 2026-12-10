#!/bin/sh
# Reproduce the Lean-MLIR experiment: clone Lean-MLIR at the pinned commit into build/lean-mlir,
# apply patches/, build the Bzip2LeanMLIR library (and the parts of Lean-MLIR and Mathlib it
# imports) under a 16 GB memory cap, check the Oracle copy, and print the axioms of the theorems.
# Run from anywhere; logs go to build/*.log.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
rev=b8c4a771319a044854a4bbb49b8821381ef86ff8
clone="$here/build/lean-mlir"
cap="systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0"

mkdir -p "$here/build"
if [ ! -d "$clone/.git" ]; then
  git clone -q https://github.com/opencompl/lean-mlir "$clone"
  git -C "$clone" checkout -q -b bzip2-local "$rev"
  git -C "$clone" -c user.name=verify -c user.email=verify@localhost am -q "$here"/patches/*.patch
fi
cd "$clone"
# Mathlib's cache for this toolchain may have expired; then Lake builds the needed part (~6 min).
lake exe cache get > "$here/build/cache.log" 2>&1 || echo "cache get failed: building Mathlib from source"
echo "building Bzip2LeanMLIR (log: build/build.log)"
/usr/bin/time -f 'PEAK_KB %M ELAPSED %e' $cap taskset -c 0-7 lake build Bzip2LeanMLIR \
  > "$here/build/build.log" 2>&1 || { tail -40 "$here/build/build.log"; exit 1; }
grep PEAK_KB "$here/build/build.log"
if grep -q "declaration uses 'sorry'" "$here/build/build.log"; then echo "sorry found"; exit 1; fi

cd "$here"
uv run --no-project python tools/check_oracle_copy.py
cd "$clone"
$cap lake env lean ../../axioms.lean > "$here/build/axioms.log" 2>&1
cat "$here/build/axioms.log"
if grep -q sorryAx "$here/build/axioms.log"; then echo "sorryAx found"; exit 1; fi
echo "verify.sh: OK"
