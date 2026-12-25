#!/bin/sh
# Compile the seven objects of libbz2.a from unmodified upstream sources (../../upstream) for
# AArch64, with the pinned clang, and check them against SHA256SUMS. The proofs are about these
# bytes: a different compiler or flag changes them, and then every proof needs review.
#
#   objects/build.sh [OBJ...]       (default: all seven; output in objects/build/)
#
# Flags: the code-verification engine's verification-friendly C flags (`NATIVE_CFLAGS` in its
# tools/elf2lean/src/untrusted_driver/config.rs: no vectorization, no jump tables, function
# and data sections, no unwind tables, no stack protector, no PIC), with the target
# aarch64-linux-gnu (clang + Debian's glibc headers) instead of aarch64-linux-musl (zig cc), and
# two additions: -nostdlibinc with the AArch64 glibc headers (below), and -fno-inline: at plain -O2 clang inlines 22 of the 64 functions of targets.tsv
# into their callers, and the trial verifies each function on its own. -fno-inline leaves
# BZ2_hbAssignCodes (round 0) byte for byte the same. Even so, bz_config_ok has no code: clang
# folds its sizeof checks into the constant 1 at the call sites.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
CLANG="${CLANG:-clang}"
CLANG_VERSION=22.1.8
if ! "$CLANG" --version | head -1 | grep -q "clang version $CLANG_VERSION\b"; then
  echo "objects/build.sh: need clang $CLANG_VERSION (the afe-bzip2-prooflib image has it), got:" >&2
  "$CLANG" --version | head -1 >&2
  exit 1
fi
# The C library's headers: Debian's glibc for AArch64 (libc6-dev-arm64-cross), named explicitly
# so that clang never falls back to the host's own /usr/include.
LIBC_INCLUDE="${LIBC_INCLUDE:-/usr/aarch64-linux-gnu/include}"
up="$here/../../upstream"
mkdir -p "$here/build"
objs="${*:-blocksort huffman crctable randtable compress decompress bzlib}"
for o in $objs; do
  "$CLANG" --target=aarch64-linux-gnu -mcpu=generic -O2 -fno-inline -g0 -fno-pic -fno-pie \
    -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables \
    -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common \
    -ffunction-sections -fdata-sections -fno-ident \
    -nostdlibinc -isystem "$LIBC_INCLUDE" \
    -ffile-prefix-map="$up=upstream" \
    -c "$up/$o.c" -o "$here/build/$o.o"
done
cd "$here/build"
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
