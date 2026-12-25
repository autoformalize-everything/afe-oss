#!/bin/bash
# tests/run-checks.sh: the checksum checks of objects/build.sh and check-task.sh must accept good
# input and reject each of the errors below. Runs in the afe-bzip2-prooflib image, on scratch
# copies, so it changes nothing here. Exit 1 if any case fails.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/base/prooflib/objects"
cp -r "$here/../upstream" "$here/../trial" "$here/../tools" "$tmp/base/"
cp -r "$here/check-task.sh" "$here/scripts" "$here/results" "$tmp/base/prooflib/"
cp "$here"/objects/* "$tmp/base/prooflib/objects/" 2>/dev/null   # not build/

# try NAME pass|fail PATTERN SETUP COMMAND: in a fresh copy, SETUP then COMMAND must pass or fail,
# and its output must match PATTERN (so that it fails for the intended reason).
try() {
  local d="$tmp/$1" got=pass
  cp -r "$tmp/base" "$d"; cd "$d/prooflib" || exit 1
  bash -ec "$4" || { echo "BAD  $1: its setup failed"; touch "$tmp/bad"; return; }
  bash -c "$5" > "$d/out" 2>&1 || got=fail
  if [ $got = "$2" ] && grep -qE "$3" "$d/out"; then echo "ok   $1"
  else echo "BAD  $1: wanted $2 with /$3/, got $got:"; head -5 "$d/out"; touch "$tmp/bad"; fi
}

try objects-good pass '^done$' : 'objects/build.sh && echo done' &
try objects-missing-sum fail 'one line for huffman.o' 'sed -i "/huffman\.o$/d" objects/SHA256SUMS' 'objects/build.sh' &
try objects-double-sum fail 'one line for huffman.o' 'grep huffman objects/SHA256SUMS > x; cat x >> objects/SHA256SUMS' 'objects/build.sh' &
# The missing line must not hide a later object's mismatch.
try objects-missing-and-wrong fail 'bzlib.o: FAILED' 'sed -i "/huffman\.o$/d; /bzlib\.o$/s/^..../0000/" objects/SHA256SUMS' 'objects/build.sh' &
# The copy has no proofs, so check-task.sh fails on them; the pattern is what this tests.
try source-unlisted fail 'FAIL myfeof: .*one line for bzlib.c' 'sed -i "/bzlib\.c$/d" objects/SOURCES.sha256' './check-task.sh myfeof' &
wait
if [ -e "$tmp/bad" ]; then echo "run-checks: FAILED"; exit 1; fi
echo "run-checks: ok"
