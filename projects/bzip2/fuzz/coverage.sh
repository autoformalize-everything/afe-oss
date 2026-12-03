#!/bin/sh
# coverage.sh TARGET [CORPUS_DIR...]
#
# Which lines and branches of libbz2 the harness TARGET reaches. TARGET is named as run.sh names
# it (decompress, compress, stream_vm, or a unit harness such as huffman). Builds libbz2 from
# ../upstream/*.c with -fprofile-instr-generate -fcoverage-mapping into build/coverage/ (only
# libbz2 is instrumented: not the harness, not the oracle), links the harness against it,
# replays once (-runs=0) the seed directories run.sh uses for TARGET and each CORPUS_DIR, merges
# the profiles and prints llvm-cov's per-file report for libbz2's source files (crctable.c and
# randtable.c hold tables only and have no lines to report).
# COVERAGE_WITHOUT_BZIP2_TESTS=1 leaves corpus/bzip2-tests/ out of decompress's seeds.
set -eu

if [ $# -lt 1 ]; then
    echo "usage: $0 TARGET [CORPUS_DIR...]" >&2
    exit 2
fi
target=$1
shift

fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(dirname -- "$fuzz")

# The harness source, as run.sh finds it (same names, same order).
defs=
if [ -f "$fuzz/${target}_diff.c" ]; then
    source="$fuzz/${target}_diff.c"
elif [ -f "$fuzz/${target}.c" ]; then
    source="$fuzz/${target}.c"
    # build.sh links stream_vm against the oracle's trace of the program.
    [ "$target" = stream_vm ] && defs=-DSTREAM_VM_ORACLE
elif [ -f "$fuzz/unit/${target}_diff.c" ]; then
    source="$fuzz/unit/${target}_diff.c"
else
    echo "coverage.sh: no harness $fuzz/${target}_diff.c, $fuzz/${target}.c or $fuzz/unit/${target}_diff.c" >&2
    exit 2
fi

# The seed directories run.sh gives TARGET, then the corpus directories named here (as absolute
# paths, since the script changes directory).
dirs="$fuzz/corpus/seed"
[ -d "$fuzz/corpus/${target}-seed" ] && dirs="$fuzz/corpus/${target}-seed"
set -- "$dirs" "$@"
# COVERAGE_WITHOUT_BZIP2_TESTS=1 leaves corpus/bzip2-tests out, to measure what it adds.
if [ "$target" = decompress ] && [ "${COVERAGE_WITHOUT_BZIP2_TESTS:-}" != 1 ]; then
    set -- "$@" "$fuzz/corpus/bzip2-tests"
fi
for d in "$@"; do
    if [ ! -d "$d" ]; then
        echo "coverage.sh: not a directory: $d" >&2
        exit 2
    fi
done
for d in "$@"; do
    # Absolute, and one shell word each: the corpus directories are passed through "$@" below.
    set -- "$@" "$(CDPATH= cd -- "$d" && pwd)"
    shift
done

cov="$fuzz/build/coverage"
rm -rf "$cov"
mkdir -p "$cov/raw"
cc=${CC:-clang}
libs="blocksort huffman crctable randtable compress decompress bzlib"

# libbz2, instrumented. -O0 keeps the line mapping exact.
objects=
sources=
for name in $libs; do
    "$cc" -std=gnu99 -O0 -g -fprofile-instr-generate -fcoverage-mapping \
        -I"$project/upstream" -c "$project/upstream/$name.c" -o "$cov/$name.o"
    objects="$objects $cov/$name.o"
    sources="$sources $project/upstream/$name.c"
done
ar rcs "$cov/libbz2.a" $objects

# The harness and the oracle, as build.sh builds them but without instrumentation.
cd "$project"
if ! lake build Bzip2Oracle:static Bzip2Ffi:static > "$cov/lake.log" 2>&1; then
    cat "$cov/lake.log" >&2
    exit 1
fi
lean_prefix=$(lean --print-prefix)
flags="-std=c11 -O1 -g -fno-omit-frame-pointer -I$fuzz/ffi -I$fuzz/unit -I$project/upstream -I$lean_prefix/include"
"$cc" $flags -c fuzz/ffi/bzip2_oracle.c -o "$cov/bzip2_oracle.o"
"$cc" $flags $defs -c "$source" -o "$cov/harness.o"
# -fprofile-instr-generate here too: it links the profile runtime, which writes the profile at exit.
"$cc" -no-pie -fsanitize=fuzzer -fprofile-instr-generate -o "$cov/harness" \
    -L"$lean_prefix/lib" -L"$lean_prefix/lib/lean" \
    -Wl,--start-group "$cov/harness.o" "$cov/bzip2_oracle.o" \
    .lake/build/lib/libbzip2_Bzip2Ffi.a .lake/build/lib/libbzip2_Bzip2Oracle.a "$cov/libbz2.a" \
    -lInit -lleanrt -lcadical -Wl,--end-group \
    -Wl,-Bstatic -lc++ -lc++abi -lunwind -Wl,-Bdynamic \
    -lgmp -luv -lpthread -ldl -lm

# One replay of every input in the directories. The harness aborts on a disagreement, and an
# aborted process writes no profile, so a failure is reported as it is.
if ! LLVM_PROFILE_FILE="$cov/raw/%p.profraw" "$cov/harness" -runs=0 -timeout=60 "$@" \
        > "$cov/replay.log" 2>&1; then
    cat "$cov/replay.log" >&2
    echo "coverage.sh: $target failed on its inputs" >&2
    exit 1
fi
grep -E '^(INFO: |Done )' "$cov/replay.log" || true
llvm-profdata merge -sparse "$cov"/raw/*.profraw -o "$cov/merged.profdata"
llvm-cov report "$cov/harness" -instr-profile="$cov/merged.profdata" -use-color=false $sources
