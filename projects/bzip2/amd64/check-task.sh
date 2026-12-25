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

(cd ../upstream && sha256sum -c --quiet ../amd64/objects/SOURCES.sha256) || fail "the C sources differ"
src=$(awk -F'\t' -v f="$f" '$2 == f { sub(/\.c:.*/, "", $3); print $3 }' ../trial/targets.tsv)
[ -n "$src" ] || { fail "not in trial/targets.tsv"; exit 1; }
[ "$(grep -c "[ /]$src\.c\$" objects/SOURCES.sha256)" -eq 1 ] || fail "SOURCES.sha256 must have exactly one line for $src.c"
mkdir -p objects/build
exec 9> objects/build/.lock
flock 9
if [ -z "${NO_REBUILD:-}" ]; then
  rm -f "objects/build/$src.o"
  objects/build.sh "$src" || fail "$src.o is not the pinned object"
fi
out=$(lake build Bzip2Amd64 2>&1) || fail "Bzip2Amd64 does not build: $(printf '%s\n' "$out" | grep -m3 error | tr '\n' ' ')"
flock -u 9

if grep -q '^level = "none"' "results/$f.toml"; then
  llvm-readelf -SW "objects/build/$src.o" | grep -qE "\.text\.(unlikely\.)?$f " \
    && fail "level none, but the object has code for it"
else
  lake env lean --run Ingest.lean --check "$f" "objects/build/$src.o" || fail "Code.lean does not match the object"
fi
# At every level, "none" included: whatever Lean files the function has must build, without holes.
if [ -z "${NO_REBUILD:-}" ]; then rm -rf ".lake/build/lib/lean/fn/$f" ".lake/build/ir/fn/$f"; fi
mods=()
if [ -d "fn/$f" ]; then mapfile -t mods < <(find "fn/$f" -name '*.lean' | sed 's|/|.|g; s|\.lean$||' | sort); fi
if [ ${#mods[@]} -gt 0 ]; then
  out=$(lake build "${mods[@]}" 2>&1) || fail "fn/$f does not build: $(printf '%s\n' "$out" | grep -m3 'error' | tr '\n' ' ')"
  holes=$(find "fn/$f" -name '*.lean' -print0 | xargs -0 grep -nwE 'sorry|admit|axiom|native_decide')
  [ -z "$holes" ] || fail "sorry, admit, axiom or native_decide: $holes"
fi
if [ $status -eq 0 ]; then lake env lean --run Check.lean "$f" || status=1; fi
if [ $status -eq 0 ]; then echo "check-task: $f: ok ($(sed -n 's/^level = "\(.*\)"/\1/p' "results/$f.toml"))"
else echo "check-task: $f: FAILED"; fi
exit $status
