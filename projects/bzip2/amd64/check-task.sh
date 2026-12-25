#!/bin/bash
# check-task.sh <f>: exits 0 only if, from a clean build of <f> (trial/CONTRACT.md section 5):
#   1. the upstream C sources match objects/SOURCES.sha256;
#   2. <f>'s object recompiles, with the pinned clang, to the bytes in objects/SHA256SUMS;
#   3. fn/<f>/Code.lean is what `ingest` (Lean) makes of that object;
#   4. every module under fn/<f>/ builds, with no sorry, admit or axiom;
#   5. the record parses, and its theorems exist, say what the level needs and rest only on
#      propext, Classical.choice and Quot.sound (Check.lean).
# Each failure is printed on a line starting with `check-task: FAIL`. Run it in the
# afe-bzip2-amd64 image. NO_REBUILD=1 keeps <f>'s build outputs and the objects (verify.sh, which
# has made both from clean).
set -uo pipefail
cd "$(dirname "$0")"
f="${1:?usage: check-task.sh <function>}"
status=0
fail() { echo "check-task: FAIL $f: $*"; status=1; }
[ -f "results/$f.toml" ] || { fail "no results/$f.toml"; exit 1; }
scripts/use-image-packages.sh || exit 1

# Compared with a fresh list of the nine inputs, not read by `sha256sum -c`: that skips comments,
# malformed lines and files the list leaves out.
sources=(blocksort.c huffman.c crctable.c randtable.c compress.c decompress.c bzlib.c bzlib.h bzlib_private.h)
if ! fresh=$(cd ../upstream && sha256sum "${sources[@]}" 2>&1); then
  fail "cannot hash the upstream C sources: $fresh"
elif ! d=$(diff <(printf '%s\n' "$fresh") objects/SOURCES.sha256 2>&1); then
  fail "the C sources differ from objects/SOURCES.sha256: $(printf '%s\n' "$d" | grep '^[<>d]' | tr '\n' ' ')"
fi
src=$(awk -F'\t' -v f="$f" '$2 == f { sub(/\.c:.*/, "", $3); print $3 }' ../trial/targets.tsv)
[ -n "$src" ] || { fail "not in trial/targets.tsv"; exit 1; }
mkdir -p objects/build
exec 9> objects/build/.lock
flock 9
if [ -z "${NO_REBUILD:-}" ]; then
  rm -f "objects/build/$src.o"
  objects/build.sh "$src" || fail "$src.o is not the pinned object"
fi
out=$(lake build Bzip2Amd64 2>&1) || fail "Bzip2Amd64 does not build: $(printf '%s\n' "$out" | grep -m3 error | tr '\n' ' ')"
flock -u 9

level=$(lake env lean --run Check.lean --level "$f" 2>&1) || { fail "record: $level"; exit 1; }
if [ "$level" = none ]; then
  # On its own, not in a pipe: a failed llvm-readelf must not look like "no such section".
  if ! sections=$(llvm-readelf -SW "objects/build/$src.o" 2>&1); then
    fail "llvm-readelf failed on $src.o: $sections"
  elif grep -qE "\.text\.(unlikely\.)?$f " <<< "$sections"; then
    fail "level none, but the object has code for it"
  fi
else
  lake env lean --run Ingest.lean --check "$f" "objects/build/$src.o" || fail "Code.lean does not match the object"
fi
# At every level, "none" included: whatever Lean files the function has must build, without holes.
if [ -z "${NO_REBUILD:-}" ]; then rm -rf ".lake/build/lib/lean/fn/$f" ".lake/build/ir/fn/$f"; fi
# The search starts at fn/, so that an unreadable directory is an error and only a missing one is not.
if ! found=$(find -L fn -path "fn/$f/*" -name '*.lean' 2>&1); then
  fail "cannot list the Lean files of fn/$f: $found"
elif [ -n "$found" ]; then
  mapfile -t files <<< "$found"
  mods=("${files[@]%.lean}"); mods=("${mods[@]//\//.}")
  out=$(lake build "${mods[@]}" 2>&1) || fail "fn/$f does not build: $(printf '%s\n' "$out" | grep -m3 'error' | tr '\n' ' ')"
  holes=$(grep -HnwE 'sorry|admit|axiom|native_decide' "${files[@]}" 2>&1)
  case $? in
    0) fail "sorry, admit, axiom or native_decide: $holes" ;;
    1) ;;  # none found
    *) fail "the scan for holes failed: $holes" ;;
  esac
fi
if [ $status -eq 0 ]; then lake env lean --run Check.lean "$f" || status=1; fi
if [ $status -eq 0 ]; then echo "check-task: $f: ok ($level)"
else echo "check-task: $f: FAILED"; fi
exit $status
