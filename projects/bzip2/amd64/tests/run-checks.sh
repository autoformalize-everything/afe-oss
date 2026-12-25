#!/bin/bash
# tests/run-checks.sh: check-task.sh, verify.sh and objects/build.sh must accept good input and
# reject each of the errors below. Runs in the afe-bzip2-amd64 image, not as root (some cases take
# permissions away), on a scratch copy with mmed3 (L2), myfeof (L0) and bz_config_ok (none), so it
# changes nothing here. Exit 1 if any case fails.
set -uo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/base/amd64" "$tmp/base/trial"
cp -r "$here/../upstream" "$here/../oracle" "$tmp/base/"
(cd "$here" && tar cf - --exclude=./.lake --exclude=./vendor --exclude=./objects/build --exclude=./fn .) \
  | tar xf - -C "$tmp/base/amd64"
mkdir "$tmp/base/amd64/fn"; cp -r "$here/fn/myfeof" "$here/fn/mmed3" "$tmp/base/amd64/fn/"
awk -F'\t' 'NR == 1 || $2 == "mmed3" || $2 == "myfeof" || $2 == "bz_config_ok"' "$here/../trial/targets.tsv" > "$tmp/base/trial/targets.tsv"

cp "$here/../trial/oracle-map.tsv" "$tmp/base/trial/"
# Share the setup cost. Each test still builds its own fn modules from source.
(cd "$tmp/base/amd64" && scripts/use-image-packages.sh && lake build Bzip2Amd64) \
  > "$tmp/setup.log" 2>&1 || { tail "$tmp/setup.log"; exit 1; }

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
# A record that wrongly says myfeof has no code, and a tool that always fails (first in PATH).
false_none='rm -r fn/myfeof; sed "s/bz_config_ok/myfeof/" results/bz_config_ok.toml > results/myfeof.toml'
broken() { echo "mkdir bin; printf '#!/bin/sh\nexit 1\n' > bin/$1; chmod +x bin/$1"; }
slot() { while [ "$(jobs -rp | wc -l)" -ge 8 ]; do wait -n; done; }

try verify-good pass '3 functions, 0 failing' : './verify.sh -j 2' & slot
try verify-type-error fail 'FAIL: lake build' "$type" './verify.sh -j 2' & slot
# A build failure that no function's check sees must still fail the whole.
try verify-stray-module fail 'FAIL: lake build' 'mkdir fn/stray; echo "theorem wrong : 1 = 2 := rfl" > fn/stray/X.lean' './verify.sh -j 2' & slot
try verify-no-record fail 'no results/myfeof' 'rm results/myfeof.toml' './verify.sh -j 2' & slot
try verify-check-cannot-run fail 'myfeof: its check did not finish' 'chmod -x check-task.sh' './verify.sh -j 2' & slot
try verify-no-targets fail 'no targets' 'sed -i 2,\$d ../trial/targets.tsv' './verify.sh -j 2' & slot
try none-good pass 'bz_config_ok: ok \(none\)' : './check-task.sh bz_config_ok' & slot
try none-hole fail 'FAIL bz_config_ok: sorry' "$hole" './check-task.sh bz_config_ok' & slot
# A directory that cannot be listed (mode 111 or 000) must not count as one without Lean files.
try none-unlistable fail 'cannot list the Lean files' "$hole; chmod 111 fn/bz_config_ok" './check-task.sh bz_config_ok; s=$?; chmod 755 fn/bz_config_ok; exit $s' & slot
try none-fn-unlistable fail 'cannot list the Lean files' "$hole; chmod 000 fn" './check-task.sh bz_config_ok; s=$?; chmod 755 fn; exit $s' & slot
try none-type-error fail 'fn/bz_config_ok does not build' "$type" './check-task.sh bz_config_ok' & slot
try none-other-spelling pass 'bz_config_ok: ok \(none\)' 'sed -i "s/^level = /level=/" results/bz_config_ok.toml' './check-task.sh bz_config_ok' & slot
try none-false fail 'the object has code' "$false_none" './check-task.sh myfeof' & slot
try none-readelf-fails fail 'llvm-readelf failed' "$false_none; $(broken llvm-readelf)" 'PATH=$PWD/bin:$PATH ./check-task.sh myfeof' & slot
try record-unreadable fail 'FAIL myfeof: record' 'echo "level = " >> results/myfeof.toml' './check-task.sh myfeof' & slot
try L0-other-spelling pass 'myfeof: ok \(L0\)' "sed -i \"s/^level = .*/level='L0'/\" results/myfeof.toml" './check-task.sh myfeof' & slot
try L0-scan-fails fail 'the scan for holes failed' 'mkdir bin; printf "#!/bin/sh\ncase \"\$*\" in *native_decide*) exit 2;; esac\nexec /usr/bin/grep \"\$@\"\n" > bin/grep; chmod +x bin/grep' 'PATH=$PWD/bin:$PATH ./check-task.sh myfeof' & slot
try L0-good pass 'myfeof: ok \(L0\)' : './check-task.sh myfeof' & slot
try L0-edited-byte fail 'does not match the object' 'sed -i "0,/0x53\]/s//0x55]/" fn/myfeof/Code.lean' './check-task.sh myfeof' & slot
try L0-axiom fail 'axiom cheat' 'echo "axiom cheat : False" > fn/myfeof/X.lean' './check-task.sh myfeof' & slot
try L0-claims-L2 fail 'level L2' 'sed -i s/L0/L2/ results/myfeof.toml' './check-task.sh myfeof' & slot
# Use a genuine L2 theorem on the wrong listing, then a
# genuine theorem on the right listing whose conclusion is just the L0 certificate.
wrong='sed -i -e s/L0/L1/ -e s/myfeof.ok/mmed3.correct/ results/myfeof.toml
echo "terminates = true" >> results/myfeof.toml
echo "import fn.mmed3.Proof" > fn/myfeof/Proof.lean'
try L1-other-listing fail 'CallOk must use Bzip2Amd64.Fn.myfeof.lines' "$wrong" './check-task.sh myfeof' & slot
try L1-no-contract fail 'does not state CallOk' 'sed -i "s/L2/L1/;s/mmed3.correct/mmed3.ok/" results/mmed3.toml' './check-task.sh mmed3' & slot
try L1-good pass 'mmed3: ok \(L1\)' 'sed -i s/L2/L1/ results/mmed3.toml' './check-task.sh mmed3' & slot
try L2-wrong-oracle fail 'postcondition must apply' 'sed -i s/MainSort.med3/MainSort.gt/ results/mmed3.toml' './check-task.sh mmed3' & slot
try L3-callee-below-level fail 'callee myfeof below required level' 'sed -i "s/L2/L3/;s/^uses = .*/uses = [\"myfeof\"]/" results/mmed3.toml' './check-task.sh mmed3' & slot
src='the C sources differ'
edit='echo "/* changed */" >> ../upstream'
try source-changed fail "$src" "$edit/bzlib.c" './check-task.sh myfeof' & slot
try source-commented fail "$src" "sed -i '/ bzlib\.c\$/s/^/# /' objects/SOURCES.sha256; $edit/bzlib.c" './check-task.sh myfeof' & slot
try source-truncated fail "$src" "sed -i '/ bzlib\.c\$/s/^.//' objects/SOURCES.sha256; $edit/bzlib.c" './check-task.sh myfeof' & slot
try source-double fail "$src" "sed -i '/ bzlib\.c\$/p' objects/SOURCES.sha256" './check-task.sh myfeof' & slot
for x in bzlib.c bzlib.h bzlib_private.h crctable.c randtable.c; do
  try "source-unlisted-$x" fail "$src" "sed -i '/ $x\$/d' objects/SOURCES.sha256; $edit/$x" './check-task.sh myfeof' & slot
done
try objects-good pass '^done$' : 'objects/build.sh && echo done' & slot
try objects-missing-sum fail 'one line for huffman.o' 'sed -i "/huffman\.o$/d" objects/SHA256SUMS' 'objects/build.sh' & slot
try objects-double-sum fail 'one line for huffman.o' 'grep huffman objects/SHA256SUMS > x; cat x >> objects/SHA256SUMS' 'objects/build.sh' & slot
# The missing line must not hide a later object's mismatch.
try objects-missing-and-wrong fail 'bzlib.o: FAILED' 'sed -i "/huffman\.o$/d; /bzlib\.o$/s/^..../0000/" objects/SHA256SUMS' 'objects/build.sh' & slot
wait
if [ -e "$tmp/bad" ]; then echo "run-checks: FAILED"; exit 1; fi
echo "run-checks: ok"
