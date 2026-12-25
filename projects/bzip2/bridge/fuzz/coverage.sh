#!/bin/sh
# coverage.sh HARNESS [CORPUS_DIR...]
#
# Which code of upstream/*.c the inputs of HARNESS reach: after build.sh, replays the seeds and the
# corpus of run.sh (or the directories named instead) through the harness without its lifted side,
# linked with a libbz2 that counts, and prints llvm-cov's report. crctable.c and randtable.c hold
# tables only. An input the harness leaves out for its size is not counted (block_size.c).
set -eu

if [ $# -lt 1 ]; then
    echo "usage: $0 HARNESS [CORPUS_DIR...]" >&2
    exit 2
fi
harness=$1
shift
fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
build="$fuzz/build"
upstream="$fuzz/../../upstream"
[ $# -gt 0 ] || set -- "$build/seeds/$harness" "$build/corpus/$harness"

cov="$build/coverage/$harness"
rm -rf "$cov"
mkdir -p "$cov"
sources=
for name in blocksort huffman crctable randtable compress decompress bzlib; do
    sources="$sources $upstream/$name.c"
done
# -O0 keeps the line mapping exact.
"${CC:-clang}" -std=gnu99 -g -O0 -DNATIVE_ONLY -I"$upstream" -fsanitize=fuzzer \
    -fprofile-instr-generate -fcoverage-mapping -o "$cov/$harness" \
    "$fuzz/$harness.c" "$build/block_size.o" $sources
LLVM_PROFILE_FILE="$cov/profraw" "$cov/$harness" -runs=0 -max_len=12004 "$@" \
    > "$cov/replay.log" 2>&1 || { cat "$cov/replay.log" >&2; exit 1; }
llvm-profdata merge -o "$cov/profdata" "$cov/profraw"
llvm-cov report "$cov/$harness" -instr-profile="$cov/profdata" $sources
