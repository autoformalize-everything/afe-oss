#!/bin/sh
# Tests of the semantics' rules (tests/Rules.lean): for each rule of the strict memory model, a
# case where it fires and the nearest case where it does not. Each is a `#guard`; one that fails
# is an error. From projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/rules
mkdir -p "$out"
lake build +Bzip2.Bridge.Link > "$out/build.log" 2>&1 \
  || { tail -20 "$out/build.log"; echo "run-rules: FAILED"; exit 1; }
lake env lean bridge/tests/Rules.lean > "$out/lean.txt" 2>&1 \
  || { cat "$out/lean.txt"; echo "run-rules: FAILED"; exit 1; }
if grep -E "^(warning|error)" "$out/lean.txt" | grep -v "module system" | grep -q .; then
  cat "$out/lean.txt"; echo "run-rules: FAILED"; exit 1
fi
echo "run-rules: ok ($(grep -c '^#guard' bridge/tests/Rules.lean) cases)"
