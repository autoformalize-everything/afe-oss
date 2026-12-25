#!/bin/sh
# build.sh: build the two harnesses into bridge/fuzz/build/ (ignored by git), from any directory,
# in the image afe-bzip2-bridge:dev. Everything is taken from the project this file is in, so
# self-test.sh builds a changed copy of the project with the copy's own build.sh.
set -eu

project=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
cd "$project"
build=bridge/fuzz/build
mkdir -p "$build"

# The lifted library and the semantics, compiled by Lean's compiler: every module that
# Bzip2.Bridge.Lifted.Library imports, and it. Only these: the static archive of the lake library
# Bzip2Bridge would hold the proofs too, and need Mathlib.
modules=$( { echo Bzip2.Bridge.Quirks; echo Bzip2.Bridge.Semantics; echo Bzip2.Bridge.Lifted.Library
             sed -n 's/^import //p' bridge/Bzip2/Bridge/Lifted/Library.lean; } | sort -u)
lake build Bzip2BridgeFfi:static $(printf '+%s:c.o\n' $modules) > "$build/lake.log" 2>&1 \
    || { grep -A20 -i '^error' "$build/lake.log" >&2 || cat "$build/lake.log" >&2; exit 1; }
rm -f "$build/liblifted.a"
ar rcs "$build/liblifted.a" \
    $(for m in $modules; do echo ".lake/build/ir/$(echo "$m" | tr . /).c.o.export"; done)

# The native side: upstream/ with ASan and UBSan. A UBSan report must stop the run.
cc=${CC:-clang}
flags='-g -O1 -fno-omit-frame-pointer -fno-sanitize-recover=undefined'
objects=
for name in blocksort huffman crctable randtable compress decompress bzlib; do
    "$cc" -std=gnu99 $flags -fsanitize=address,undefined,fuzzer-no-link -Iupstream \
        -c "upstream/$name.c" -o "$build/$name.o"
    objects="$objects $build/$name.o"
done
rm -f "$build/libbz2.a"
ar rcs "$build/libbz2.a" $objects

# block_size.c with its own libbz2: no instrumentation, and one global name.
objects=
for source in upstream/blocksort upstream/huffman upstream/crctable upstream/randtable \
        upstream/compress upstream/decompress upstream/bzlib bridge/fuzz/block_size; do
    object="$build/plain-$(basename "$source").o"
    "$cc" -std=gnu99 -O2 -Iupstream -c "$source.c" -o "$object"
    objects="$objects $object"
done
ld -r -o "$build/block_size.o" $objects
objcopy --keep-global-symbol=last_block_size "$build/block_size.o"

# The harnesses. -no-pie: clang 14's ASan crashes at startup in some position-independent
# executables (../../fuzz/build.sh). The harness code itself is not instrumented for coverage: only
# libbz2 guides the fuzzer. lifted.c serves the lifted side, which ASan does not watch.
lean_prefix=$(lean --print-prefix)
"$cc" -std=c11 -Wall -Wextra -g -O2 -isystem "$lean_prefix/include" \
    -c bridge/fuzz/lifted.c -o "$build/lifted.o"
for source in decompress_lifted compress_lifted; do
    "$cc" -std=c11 -Wall -Wextra $flags -fsanitize=address,undefined -Iupstream \
        -isystem "$lean_prefix/include" -c "bridge/fuzz/$source.c" -o "$build/$source.o"
done
for harness in decompress_lifted compress_lifted; do
    "$cc" -no-pie -fsanitize=address,undefined,fuzzer -o "$build/$harness" \
        -L"$lean_prefix/lib" -L"$lean_prefix/lib/lean" \
        -Wl,--start-group "$build/$harness.o" "$build/lifted.o" "$build/block_size.o" \
        .lake/build/lib/libbzip2_Bzip2BridgeFfi.a "$build/liblifted.a" "$build/libbz2.a" \
        -lInit -lleanrt -lcadical -Wl,--end-group \
        -Wl,-Bstatic -lc++ -lc++abi -lunwind -Wl,-Bdynamic \
        -lgmp -luv -lpthread -ldl -lm
done
echo "build: ok"
