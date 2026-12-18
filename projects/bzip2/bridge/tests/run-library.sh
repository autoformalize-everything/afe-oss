#!/bin/sh
# Differential test of the lifter and the semantics: the lifted library, run in Lean
# (RunLibrary.lean), must compress the test inputs to the same bytes as the C library compiled
# from upstream/, and decompress them back. From projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/run-library
mkdir -p "$out"
clang -O0 -w -Iupstream -o "$out/c" bridge/tests/run-library.c upstream/blocksort.c \
  upstream/huffman.c upstream/crctable.c upstream/randtable.c upstream/compress.c \
  upstream/decompress.c upstream/bzlib.c
"$out/c" > "$out/c.txt"
lake build +Bzip2.Bridge.Lifted.Library > "$out/build.log" 2>&1 || { tail -20 "$out/build.log"; exit 1; }
lake env lean bridge/tests/RunLibrary.lean > "$out/lean.txt" 2>&1 || { cat "$out/lean.txt"; exit 1; }
fail=0
while read -r name status hex; do
  if grep -qx "$name $status $hex" "$out/lean.txt"; then echo "run-library: $name: same stream"
  else echo "run-library: $name: the lifted library's stream differs"; fail=1; fi
  if grep -qx "$name decompress 0 same" "$out/lean.txt"; then echo "run-library: $name: round trip"
  else echo "run-library: $name: the lifted decompressor did not give the input back"; fail=1; fi
done < "$out/c.txt"
grep -E "UB|fuel|exit|stack" "$out/lean.txt" && fail=1
[ "$fail" = 0 ] && echo "run-library: ok" || { echo "run-library: FAILED"; exit 1; }
