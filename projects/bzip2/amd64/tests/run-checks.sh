#!/bin/bash
# tests/run-checks.sh: check-task.sh, verify.sh and objects/build.sh must accept good input and
# reject each of the errors below. Runs in the afe-bzip2-amd64 image, on a scratch copy with two
# targets (myfeof, L0; bz_config_ok, none), so it changes nothing here. Exit 1 if any case fails.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/base/amd64" "$tmp/base/trial"
cp -r "$here/../upstream" "$here/../oracle" "$tmp/base/"
(cd "$here" && tar cf - --exclude=./.lake --exclude=./vendor --exclude=./objects/build --exclude=./fn .) \
  | tar xf - -C "$tmp/base/amd64"
mkdir "$tmp/base/amd64/fn"; cp -r "$here/fn/myfeof" "$tmp/base/amd64/fn/"
awk -F'\t' 'NR == 1 || $2 == "myfeof" || $2 == "bz_config_ok"' "$here/../trial/targets.tsv" > "$tmp/base/trial/targets.tsv"

# try NAME pass|fail PATTERN SETUP COMMAND: in a fresh copy, SETUP then COMMAND must pass or fail,
# and its output must match PATTERN (so that it fails for the intended reason).
try() {
  local d="$tmp/$1" got=pass
  cp -r "$tmp/base" "$d"; cd "$d/amd64" || exit 1
  bash -ec "$4" || { echo "BAD  $1: its setup failed"; touch "$tmp/bad"; return; }
  bash -c "$5" > "$d/out" 2>&1 || got=fail
  if [ $got = "$2" ] && grep -qE "$3" "$d/out"; then echo "ok   $1"
  else echo "BAD  $1: wanted $2 with /$3/, got $got:"; grep -E 'FAIL|SHA256|error|verify:|: ok' "$d/out" | head -5; touch "$tmp/bad"; fi
}
hole='mkdir -p fn/bz_config_ok; echo "theorem incomplete : True := by sorry" > fn/bz_config_ok/Scratch.lean'
type='mkdir -p fn/bz_config_ok; echo "theorem wrong : 1 = 2 := rfl" > fn/bz_config_ok/Scratch.lean'
wait4() { while [ "$(jobs -rp | wc -l)" -ge 4 ]; do wait -n; done; }

try verify-good pass '2 functions, 0 failing' : './verify.sh -j 2' & wait4
try verify-type-error fail 'FAIL: lake build' "$type" './verify.sh -j 2' & wait4
# A build failure that no function's check sees must still fail the whole.
try verify-stray-module fail 'FAIL: lake build' 'mkdir fn/stray; echo "theorem wrong : 1 = 2 := rfl" > fn/stray/X.lean' './verify.sh -j 2' & wait4
try verify-no-record fail 'no results/myfeof' 'rm results/myfeof.toml' './verify.sh -j 2' & wait4
try verify-check-cannot-run fail 'myfeof: its check did not finish' 'chmod -x check-task.sh' './verify.sh -j 2' & wait4
try verify-no-targets fail 'no targets' 'sed -i 2,\$d ../trial/targets.tsv' './verify.sh -j 2' & wait4
try none-good pass 'bz_config_ok: ok \(none\)' : './check-task.sh bz_config_ok' & wait4
try none-hole fail 'FAIL bz_config_ok: sorry' "$hole" './check-task.sh bz_config_ok' & wait4
try none-type-error fail 'fn/bz_config_ok does not build' "$type" './check-task.sh bz_config_ok' & wait4
try L0-good pass 'myfeof: ok \(L0\)' : './check-task.sh myfeof' & wait4
try L0-edited-byte fail 'does not match the object' 'sed -i "0,/0x53\]/s//0x55]/" fn/myfeof/Code.lean' './check-task.sh myfeof' & wait4
try L0-axiom fail 'axiom cheat' 'echo "axiom cheat : False" > fn/myfeof/X.lean' './check-task.sh myfeof' & wait4
try L0-claims-L2 fail 'level L2' 'sed -i s/L0/L2/ results/myfeof.toml' './check-task.sh myfeof' & wait4
try source-changed fail 'the C sources differ' 'echo "int extra;" >> ../upstream/bzlib.c' './check-task.sh myfeof' & wait4
try source-unlisted fail 'one line for bzlib.c' 'sed -i "/bzlib\.c$/d" objects/SOURCES.sha256' './check-task.sh myfeof' & wait4
try objects-good pass '^done$' : 'objects/build.sh && echo done' & wait4
try objects-missing-sum fail 'one line for huffman.o' 'sed -i "/huffman\.o$/d" objects/SHA256SUMS' 'objects/build.sh' & wait4
try objects-double-sum fail 'one line for huffman.o' 'grep huffman objects/SHA256SUMS > x; cat x >> objects/SHA256SUMS' 'objects/build.sh' & wait4
# The missing line must not hide a later object's mismatch.
try objects-missing-and-wrong fail 'bzlib.o: FAILED' 'sed -i "/huffman\.o$/d; /bzlib\.o$/s/^..../0000/" objects/SHA256SUMS' 'objects/build.sh' & wait4
wait
if [ -e "$tmp/bad" ]; then echo "run-checks: FAILED"; exit 1; fi
echo "run-checks: ok"
