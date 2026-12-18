#!/bin/sh
# Tests of the semantics' rules (tests/Rules.lean): for each rule of the strict memory model, a
# case where it fires and the nearest case where it does not; the quirk `cmpDeadPtr` off and on
# (what it defines, and the UB it leaves); and the placements that reuse addresses. Then the one
# UB the rules found in the library, on the four lifted functions that have it, with the quirk off
# and on (tests/DeadOwner.lean). Each is a `#guard`; one that fails is an error. From
# projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/rules
mkdir -p "$out"
lake build +Bzip2.Bridge.Link +fn.BZ2_bzCompress.Lifted +fn.BZ2_bzCompressEnd.Lifted \
  +fn.BZ2_bzDecompress.Lifted +fn.BZ2_bzDecompressEnd.Lifted > "$out/build.log" 2>&1 \
  || { tail -20 "$out/build.log"; echo "run-rules: FAILED"; exit 1; }
for t in Rules DeadOwner; do
  lake env lean "bridge/tests/$t.lean" > "$out/$t.txt" 2>&1 \
    || { cat "$out/$t.txt"; echo "run-rules: FAILED"; exit 1; }
  if grep -E "^(warning|error)" "$out/$t.txt" | grep -v "module system" | grep -q .; then
    cat "$out/$t.txt"; echo "run-rules: FAILED"; exit 1
  fi
done
echo "run-rules: ok ($(grep -c '^#guard' bridge/tests/Rules.lean) cases, $(grep -c '^#guard' bridge/tests/DeadOwner.lean) on the owner check)"
