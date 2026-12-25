#!/bin/sh
# FUNCTION OBJECT.o, for each function that has code (targets.tsv's, less bz_config_ok, which clang
# folds away).
cd "$(dirname "$0")/.."
for o in objects/build/*.o; do
  llvm-readelf -sW "$o" | awk -v o="$o" '$4 == "FUNC" && $7 != "UND" { print $8, o }'
done | sort
