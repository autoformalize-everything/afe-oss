#!/bin/sh
# run.sh TARGET SECONDS [LIBFUZZER-OPTION...]
#
# Runs the harness TARGET_diff.c (or TARGET.c: stream_vm; or unit/TARGET_diff.c) for SECONDS
# seconds on corpus/TARGET/, which it creates and grows, seeded from corpus/TARGET-seed/ if
# there is one and corpus/seed/ otherwise; the decompress target is also seeded from
# corpus/bzip2-tests/ (README.md there). Builds first (build.sh) when the harness is missing
# or older than any source. Crashes go to build/artifacts/TARGET/. Exits non-zero when libFuzzer finds
# something. Further arguments go to libFuzzer, after the defaults, so they override them.
set -eu

if [ $# -lt 2 ]; then
    echo "usage: $0 TARGET SECONDS [LIBFUZZER-OPTION...]" >&2
    exit 2
fi
target=$1
seconds=$2
shift 2

fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(dirname -- "$fuzz")
if [ -f "$fuzz/${target}_diff.c" ]; then
    harness="$fuzz/build/${target}_diff"
elif [ -f "$fuzz/${target}.c" ]; then
    harness="$fuzz/build/${target}"
elif [ -f "$fuzz/unit/${target}_diff.c" ]; then
    harness="$fuzz/build/${target}_diff"
else
    echo "run.sh: no harness $fuzz/${target}_diff.c, $fuzz/${target}.c or $fuzz/unit/${target}_diff.c" >&2
    exit 2
fi
seeds="$fuzz/corpus/seed"
[ -d "$fuzz/corpus/${target}-seed" ] && seeds="$fuzz/corpus/${target}-seed"

stale=yes
if [ -x "$harness" ]; then
    stale=$(find "$fuzz"/*.c "$fuzz/unit" "$fuzz/build.sh" "$fuzz/ffi" "$project/oracle" \
                 "$project/upstream" "$project/lakefile.toml" \
                 -newer "$harness" -type f -print | head -n 1)
fi
if [ -n "$stale" ]; then
    "$fuzz/build.sh"
fi

corpus="$fuzz/corpus/$target"
artifacts="$fuzz/build/artifacts/$target"
mkdir -p "$corpus" "$artifacts"
# libFuzzer reads the seed directories recursively; the corpus is the first, the one it writes to.
set -- "$@" "$corpus" "$seeds"
[ "$target" = decompress ] && set -- "$@" "$fuzz/corpus/bzip2-tests"
exec "$harness" -max_total_time="$seconds" -timeout=60 -print_final_stats=1 \
    -artifact_prefix="$artifacts/" "$@"
