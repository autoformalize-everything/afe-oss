#!/bin/sh
# The leanmlir track's whole check: the shared library and the importer tests, then
# check-task.sh for every function that has a results record (results/*.toml).
#
#   ./verify.sh            in the image afe-bzip2-leanmlir:dev (or after --setup, outside it)
#   ./verify.sh --setup    outside the image: clone Lean-MLIR at the pin into build/lean-mlir,
#                          apply patches/, fetch Mathlib v4.36.0's cache, and build what the
#                          track imports under a 12 GB memory cap
#
# Prints a summary line per function and exits nonzero if any check fails. Logs: build/.
set -u
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
rev=b8c4a771319a044854a4bbb49b8821381ef86ff8
cap="systemd-run --user --scope -q -p MemoryMax=12G -p MemorySwapMax=0"
mkdir -p build

if [ "${1:-}" = "--setup" ]; then
  set -e
  clone=build/lean-mlir
  if [ ! -d "$clone/.git" ]; then
    git clone -q https://github.com/opencompl/lean-mlir "$clone"
    git -C "$clone" checkout -q -b bzip2-local "$rev"
    git -C "$clone" -c user.name=verify -c user.email=verify@localhost am -q "$here"/patches/*.patch
  fi
  (cd "$clone" && lake exe cache get && LEAN_NUM_THREADS=6 $cap lake build SSA.Projects.SLLVM.Dialect \
     SSA.Projects.SLLVM.Tactic SSA.Projects.SLLVM.Tests SSA.Projects.Scf.ScfFunctor) \
     > build/setup.log 2>&1 || { tail -30 build/setup.log; exit 1; }
  sh tools/prepare.sh
  echo "verify.sh --setup: OK"
  exit 0
fi

sh tools/prepare.sh || exit 1
fail=0
echo "building the shared library and the importer tests (log: build/library.log)"
if ! lake build Bzip2LeanMLIR Bzip2LeanMLIR.ImportTests > build/library.log 2>&1; then
  grep -E "error" build/library.log | head -20
  echo "verify.sh: FAIL library"
  fail=1
fi
n=0; bad=0
for r in results/*.toml; do
  f=$(basename "$r" .toml)
  n=$((n + 1))
  if ! ./check-task.sh "$f" > "build/verify-$f.log" 2>&1; then
    bad=$((bad + 1)); fail=1
    grep "check-task: FAIL" "build/verify-$f.log" | head -5
  else
    tail -1 "build/verify-$f.log"
  fi
done
echo "verify.sh: $((n - bad))/$n functions pass check-task"
[ $fail -eq 0 ] && echo "verify.sh: OK"
exit $fail
