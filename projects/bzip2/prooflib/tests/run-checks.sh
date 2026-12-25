#!/bin/bash
# tests/run-checks.sh: objects/build.sh and check-task.sh must accept good input and reject each of
# the errors below: checksums, and Lean files that are not found or not scanned. Runs in the
# afe-bzip2-prooflib image, not as root (some cases take permissions away), on scratch copies, so
# it changes nothing here. Exit 1 if any case fails.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/base/prooflib/objects"
cp -r "$here/../upstream" "$here/../trial" "$here/../tools" "$tmp/base/"
cp -r "$here/check-task.sh" "$here/scripts" "$here/results" "$tmp/base/prooflib/"
cp "$here"/objects/* "$tmp/base/prooflib/objects/" 2>/dev/null   # not build/
cp -r "$here/../oracle" "$tmp/base/"
cp -r "$here"/Bzip2ProofLib* "$here"/lake* "$here/lean-toolchain" "$tmp/base/prooflib/"
mkdir "$tmp/base/prooflib/fn"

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
# The copies have no proofs, so check-task.sh fails on them anyway: source_stage runs it and
# succeeds unless the failure is about the C sources.
src='FAIL myfeof: upstream C sources differ'
source_stage='./check-task.sh myfeof 2>&1 | tee log; ! grep -qE "FAIL myfeof: .*C sources" log'
edit='echo "/* changed */" >> ../upstream'
try source-good pass 'check-task: myfeof' : "$source_stage" &
try source-changed fail "$src" "$edit/bzlib.c" "$source_stage" &
try source-commented fail "$src" "sed -i '/ bzlib\.c\$/s/^/# /' objects/SOURCES.sha256; $edit/bzlib.c" "$source_stage" &
try source-truncated fail "$src" "sed -i '/ bzlib\.c\$/s/^.//' objects/SOURCES.sha256; $edit/bzlib.c" "$source_stage" &
try source-double fail "$src" "sed -i '/ bzlib\.c\$/p' objects/SOURCES.sha256" "$source_stage" &
try source-missing-file fail 'cannot hash the upstream C sources' 'rm ../upstream/bzlib_private.h' "$source_stage" &
for x in bzlib.c bzlib.h bzlib_private.h crctable.c randtable.c; do
  try "source-unlisted-$x" fail "$src" "sed -i '/ $x\$/d' objects/SOURCES.sha256; $edit/$x" "$source_stage" &
done
# bz_config_ok (level none) has no Lean files, so in the copies its check can pass.
lean() { echo "mkdir fn/bz_config_ok; echo 'theorem t : True := $1' > fn/bz_config_ok/X.lean"; }
none='./check-task.sh bz_config_ok'
try none-good pass 'bz_config_ok: ok \(none\)' : "$none" &
try none-lean-good pass 'bz_config_ok: ok \(none\)' "$(lean trivial)" "$none" &
try none-hole fail 'X.lean:1: sorry' "$(lean 'by sorry')" "$none" &
try none-scan-fails fail 'the scan failed: broken' "$(lean trivial); echo 'raise SystemExit(\"broken\")' > ../tools/lean_holes.py" "$none" &
# A directory that cannot be listed must not count as one without Lean files.
try none-unlistable fail 'cannot list the Lean files' "$(lean 'by sorry'); chmod 111 fn/bz_config_ok" "$none; s=\$?; chmod 755 fn/bz_config_ok; exit \$s" &
try none-fn-unlistable fail 'cannot list the Lean files' "$(lean 'by sorry'); chmod 000 fn" "$none; s=\$?; chmod 755 fn; exit \$s" &
wait
if [ -e "$tmp/bad" ]; then echo "run-checks: FAILED"; exit 1; fi
echo "run-checks: ok"
