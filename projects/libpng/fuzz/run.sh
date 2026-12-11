#!/bin/sh
# run.sh TARGET SECONDS [LIBFUZZER-OPTION...]
#
# Runs the unit harness unit/TARGET_diff.c (build/TARGET_diff) for SECONDS seconds on
# corpus/TARGET/, which it creates and grows. The seeds are seeds/TARGET/ if there is such a
# directory, and corpus/seed/ (the PNG files of upstream/) with seeds/png/ otherwise. Builds first
# (build.sh) when the harness is missing or older than any source. Crashes go to
# build/artifacts/TARGET/. Exits non-zero when libFuzzer finds something. Further arguments go to
# libFuzzer, after the defaults, so they override them.
set -eu

if [ $# -lt 2 ]; then
    echo "usage: $0 TARGET SECONDS [LIBFUZZER-OPTION...]" >&2
    exit 2
fi
target=$1
seconds=$2
shift 2
case $target in
    '' | *[!A-Za-z0-9_]*)
        echo "run.sh: TARGET is the NAME of unit/NAME_diff.c: letters, digits and _" >&2
        exit 2
        ;;
esac
case $seconds in
    '' | *[!0-9]*)
        echo "run.sh: SECONDS is a number" >&2
        exit 2
        ;;
esac

fuzz=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(dirname -- "$fuzz")
if [ ! -f "$fuzz/unit/${target}_diff.c" ]; then
    echo "run.sh: no harness $fuzz/unit/${target}_diff.c" >&2
    exit 2
fi
harness="$fuzz/build/${target}_diff"

# Stale: no harness, or a file newer than it among what it is built from (the sources of libpng,
# of the Lean libraries it links, of fuzz/ and its build script). `build.sh` builds everything
# and is quick when nothing changed.
stale=yes
if [ -x "$harness" ]; then
    stale=
    for path in "$fuzz/build.sh" "$fuzz/ffi_smoke.c" "$fuzz/unit" "$fuzz/ffi" "$fuzz/vm" \
                "$project/upstream" "$project/spec" "$project/decoder" "$project/oracle" \
                "$project/lakefile.toml"; do
        [ -e "$path" ] || continue
        stale=$(find "$path" -newer "$harness" -type f -print | head -n 1)
        [ -z "$stale" ] || break
    done
fi
if [ -n "$stale" ]; then
    sh "$fuzz/build.sh"
fi

corpus="$fuzz/corpus/$target"
artifacts="$fuzz/build/artifacts/$target"
mkdir -p "$corpus" "$artifacts"
# libFuzzer reads the directories recursively and writes new inputs to the first: the corpus.
if [ -d "$fuzz/seeds/$target" ]; then
    set -- "$@" "$corpus" "$fuzz/seeds/$target"
else
    set -- "$@" "$corpus" "$fuzz/corpus/seed" "$fuzz/seeds/png"
fi
exec "$harness" -max_total_time="$seconds" -timeout=60 -print_final_stats=1 \
    -artifact_prefix="$artifacts/" "$@"
