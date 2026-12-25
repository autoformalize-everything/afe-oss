#!/bin/sh
# Compile the seven objects of libbz2.a from unmodified upstream sources (../../upstream) for
# x86-64, with the pinned clang, and check them against SHA256SUMS. The proofs are about these
# bytes: a different compiler or flag changes them, and then every proof needs review.
#
#   objects/build.sh [OBJ...]            (default: all seven; output in objects/build/)
#   UPDATE=1 objects/build.sh            rewrite SHA256SUMS instead of checking it
#
# The flags are the prooflib track's (../../prooflib/objects/build.sh says why each is there), so
# that the two binary tracks differ only in the target: baseline x86-64 (SSE2, no AVX), System V ABI.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
CLANG="${CLANG:-clang}"
CLANG_VERSION=22.1.8
if ! "$CLANG" --version | head -1 | grep -q "clang version $CLANG_VERSION\b"; then
  echo "objects/build.sh: need clang $CLANG_VERSION (the afe-bzip2-amd64 image has it), got:" >&2
  "$CLANG" --version | head -1 >&2
  exit 1
fi
# The C library's headers: Debian bookworm's glibc for x86-64 (libc6-dev), named explicitly.
LIBC_INCLUDE="${LIBC_INCLUDE:-/usr/include}"
up="$here/../../upstream"
mkdir -p "$here/build"
objs="${*:-blocksort huffman crctable randtable compress decompress bzlib}"
for o in $objs; do
  "$CLANG" --target=x86_64-linux-gnu -march=x86-64 -mtune=generic -O2 -fno-inline -g0 -fno-pic -fno-pie \
    -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables \
    -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -fcf-protection=none \
    -ffunction-sections -fdata-sections -fno-ident \
    -nostdlibinc -isystem "$LIBC_INCLUDE/x86_64-linux-gnu" -isystem "$LIBC_INCLUDE" \
    -ffile-prefix-map="$up=upstream" \
    -c "$up/$o.c" -o "$here/build/$o.o"
done
cd "$here/build"
if [ -n "${UPDATE:-}" ]; then
  sha256sum blocksort.o bzlib.o compress.o crctable.o decompress.o huffman.o randtable.o > ../SHA256SUMS
  exit 0
fi
bad=0
for o in $objs; do
  sum=$(grep " $o\.o\$" ../SHA256SUMS) || sum=
  if [ -z "$sum" ] || [ "$(printf '%s\n' "$sum" | wc -l)" -ne 1 ]; then
    echo "objects/build.sh: SHA256SUMS must have exactly one line for $o.o" >&2
    bad=1
  elif ! printf '%s\n' "$sum" | sha256sum -c --quiet -; then
    bad=1
  fi
done
exit $bad
