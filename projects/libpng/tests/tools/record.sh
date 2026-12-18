#!/bin/sh
# Records libpng's behaviour for golden vectors (tests/vectors/README.md).
#
#   tests/tools/record.sh NAME...          rewrite NAME.out and NAME.trace from libpng
#   tests/tools/record.sh --check [NAME...] write nothing: compare with the files, exit 1 on a
#                                          difference
#   tests/tools/record.sh                  every vector of tests/vectors, pending/ included
#
# NAME is a vector's path without extension, relative to tests/vectors (`witness-ignoreIendCrc`,
# `pending/pngsuite-x`); a name with `.png` or `.vm` is taken without it. For NAME.png the outcome
# of libpng's reference application (fuzz/build/read_diff, whole input in one png_process_data
# call) is written to NAME.out; for NAME.vm libpng's trace of the stateful run
# (fuzz/build/push_vm_diff) to NAME.trace. Both are hex on one line, with a final newline.
#
# The harnesses write libpng's own result, not the Lean side's, when AFE_FUZZ_DUMP names a file
# (fuzz/README.md, "`AFE-FUZZ:` and `AFE_FUZZ_DUMP`"), so nothing here compares anything with the
# oracle. Needs the fuzz build: fuzz/build.sh (clang, zlib, Lean). An input the harness skips (more
# than 2^24 samples, or a .vm input shorter than its length byte says) writes nothing: an error.
set -eu
cd "$(dirname "$0")/.."
tests=$(pwd)
project=$(cd .. && pwd)
vectors=$tests/vectors
check=0
if [ "${1:-}" = "--check" ]; then
  check=1
  shift
fi

if [ $# -eq 0 ]; then
  set -- $(cd "$vectors" && find . -name '*.png' -o -name '*.vm' | sed 's|^\./||; s|\.[a-z]*$||' | sort)
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
status=0

# record HARNESS INPUT OUTPUT: libpng's bytes for INPUT, as hex, to OUTPUT (or compared with it).
record() {
  harness=$project/fuzz/build/$1
  input=$2
  output=$3
  if [ ! -x "$harness" ]; then
    echo "record.sh: $harness is missing: run fuzz/build.sh first" >&2
    exit 2
  fi
  rm -f "$tmp/dump"
  if ! AFE_FUZZ_DUMP=$tmp/dump "$harness" "$input" > "$tmp/log" 2>&1; then
    cat "$tmp/log" >&2
    echo "record.sh: $1 failed on $input" >&2
    status=1
    return
  fi
  if [ ! -f "$tmp/dump" ]; then
    echo "record.sh: $1 skipped $input: it wrote no result" >&2
    status=1
    return
  fi
  od -An -v -tx1 "$tmp/dump" | tr -d ' \n' > "$tmp/hex"
  echo >> "$tmp/hex"
  if [ $check -eq 1 ]; then
    if ! cmp -s "$tmp/hex" "$output"; then
      echo "record.sh: $output differs from libpng's result for $input" >&2
      status=1
    fi
  else
    cp "$tmp/hex" "$output"
  fi
}

for name in "$@"; do
  name=${name%.png}
  name=${name%.vm}
  found=0
  if [ -f "$vectors/$name.png" ]; then
    found=1
    record read_diff "$vectors/$name.png" "$vectors/$name.out"
  fi
  if [ -f "$vectors/$name.vm" ]; then
    found=1
    record push_vm_diff "$vectors/$name.vm" "$vectors/$name.trace"
  fi
  if [ $found -eq 0 ]; then
    echo "record.sh: no $name.png or $name.vm in tests/vectors" >&2
    status=1
  fi
done
if [ $check -eq 1 ] && [ $status -eq 0 ]; then
  echo "record.sh: $# vector name(s) reproduced"
fi
exit $status
