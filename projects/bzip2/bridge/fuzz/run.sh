#!/bin/sh
# run.sh HARNESS SECONDS [LIBFUZZER-OPTION...]
#
# Runs HARNESS (decompress_lifted or compress_lifted) for SECONDS seconds, after build.sh. The
# corpus is build/corpus/HARNESS/, grown by each run and seeded by seeds.py; what libFuzzer finds
# goes to build/artifacts/HARNESS/, and the exit status is then not 0. The options come after the
# defaults, so they override them. CORPUS=DIR in the environment names another corpus directory.
set -eu

if [ $# -lt 2 ]; then
    echo "usage: $0 HARNESS SECONDS [LIBFUZZER-OPTION...]" >&2
    exit 2
fi
harness=$1
seconds=$2
shift 2
build=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)/build
if [ ! -x "$build/$harness" ]; then
    echo "run.sh: no $build/$harness; run build.sh" >&2
    exit 2
fi
case $harness in # the harness's MAX_SOURCE, and 4 bytes of header
    decompress_lifted) max_len=8196 ;;
    compress_lifted) max_len=12004 ;;
esac

corpus=${CORPUS:-$build/corpus/$harness}
mkdir -p "$corpus" "$build/artifacts/$harness"
[ -d "$build/seeds/$harness" ] || python3 "$build/../seeds.py" "$build/seeds"
# -timeout: 12000 bytes of `abcde` repeated, at work factor 250, take 40 s, and three times
# that on a busy machine.
exec "$build/$harness" -max_total_time="$seconds" -max_len=$max_len -timeout=300 \
    -report_slow_units=300 -rss_limit_mb=8192 -print_final_stats=1 \
    -artifact_prefix="$build/artifacts/$harness/" "$@" \
    "$corpus" "$build/seeds/$harness"
