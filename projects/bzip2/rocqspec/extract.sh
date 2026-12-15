#!/bin/sh
# Builds the Rocq copies of the Oracle (theories/*.v, logical prefix Bzip2Spec) and extracts
# each to OCaml (extraction/<M>.v writes ocaml/<M>.ml and ocaml/<M>.mli).
#
#   rocqspec/extract.sh           build, and rewrite ocaml/ (commit the result)
#   rocqspec/extract.sh --check   build, extract into build/, and fail if ocaml/ differs
#
# Needs rocq and std++ (the afe-bzip2-difffuzz:dev image: Rocq 9.1.1, std++ 1.12.0). The
# extraction is generated text: commit what this writes, never edit it. Works from any directory.
set -eu
cd "$(dirname "$0")"
check=0
[ "${1:-}" = --check ] && check=1

mkdir -p build
# A generated Makefile over every theory, so that adding theories/<M>.v needs no list edited.
# (rocq makefile writes only into the current directory; the files are ignored by git.)
rocq makefile -f _CoqProject theories/*.v -o Makefile.rocq > /dev/null
make -s -f Makefile.rocq -j"${ROCQ_JOBS:-4}"

root=$(pwd)
out=ocaml
if [ "$check" = 1 ]; then
  out=build/ocaml
  rm -rf "$out"
fi
mkdir -p "$out"
for v in extraction/*.v; do
  # Extraction writes into the current directory: run each in $out. It also writes
  # extraction/<M>.vo and .glob, build products like the theories'.
  (cd "$out" && rocq compile -w -extraction-default-directory -Q "$root/theories" Bzip2Spec \
     "$root/$v")
done
if [ "$check" = 1 ]; then
  if ! diff -r ocaml "$out" > build/extract.diff; then
    cat build/extract.diff
    echo "extract.sh: FAILED: ocaml/ is not what extraction/ generates; run rocqspec/extract.sh and commit"
    exit 1
  fi
  echo "extract.sh: ok: ocaml/ matches the extraction"
fi
