#!/bin/sh
# Compile upstream bzip2 `huffman.c` (unmodified) for AArch64 with clang, using the
# code-verification engine's verification-friendly C flags (`NATIVE_CFLAGS` in
# `tools/rust-obj2lean/src/untrusted_driver/config.rs`), except that the target is
# `aarch64-linux-gnu` (clang) instead of `aarch64-linux-musl` (zig cc). Output:
# `build/huffman.o`, whose SHA-256 is pinned in `huffman.o.sha256`.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
CLANG="${CLANG:-clang}"
mkdir -p "$here/build"
"$CLANG" --target=aarch64-linux-gnu -mcpu=generic -O2 -g0 -fno-pic -fno-pie \
  -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables \
  -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common \
  -ffunction-sections -fdata-sections -fno-ident \
  -ffile-prefix-map="$here/../../upstream=upstream" \
  -c "$here/../../upstream/huffman.c" -o "$here/build/huffman.o"
