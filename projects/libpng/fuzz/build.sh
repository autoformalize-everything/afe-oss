#!/bin/sh
# Builds everything the harnesses of fuzz/ need into fuzz/build/ (README.md says what each part is):
#
#   libpng 1.6.59 from ../upstream, copied to build/upstream/ (upstream/ is read-only), in its
#   default configuration (scripts/pnglibconf.h.prebuilt as pnglibconf.h), with the sanitizers, the
#   portable C filters (no SIMD) and the system zlib;
#   the Lean libraries (lake build PngFfi:static PngOracle:static PngDecoder:static PngSpec:static);
#   every fuzz/ffi/*.c and fuzz/vm/*.c, which are linked into every program;
#   build/ffi_smoke, from fuzz/ffi_smoke.c;
#   build/NAME_diff, from each fuzz/unit/NAME_diff.c.
#
# Works from any directory. CC (default clang) is the compiler.
set -eu

project=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
build="$project/fuzz/build"
mkdir -p "$build/upstream"
cp "$project/upstream/"*.c "$project/upstream/"*.h "$build/upstream/"
cp "$project/upstream/scripts/pnglibconf.h.prebuilt" "$build/upstream/pnglibconf.h"

cc=${CC:-clang}
sanitizers='-fsanitize=address,undefined,fuzzer-no-link'

# Build only the portable C filters. NEON, MSA, VSX and LSX can be enabled by target features
# (pngpriv.h:138-144, pngpriv.h:173-180, pngpriv.h:195-209). RVV defaults to zero
# (pngpriv.h:146-158), while MMI and SSE also require PNG_MIPS_MMI and PNG_INTEL_SSE
# respectively (pngpriv.h:182-193, pngpriv.h:211-227). Disable all seven explicitly.
# The library is the sources of the top-level directory, less the test program and the example.
set --
for source in png pngerror pngget pngmem pngpread pngread pngrio pngrtran pngrutil pngset \
              pngtrans pngwio pngwrite pngwtran pngwutil; do
    "$cc" -std=gnu99 -O1 -g -fno-omit-frame-pointer "$sanitizers" \
        -DPNG_ARM_NEON_OPT=0 -DPNG_MIPS_MSA_OPT=0 -DPNG_MIPS_MMI_OPT=0 -DPNG_POWERPC_VSX_OPT=0 \
        -DPNG_RISCV_RVV_OPT=0 -DPNG_LOONGARCH_LSX_OPT=0 -DPNG_INTEL_SSE_OPT=0 \
        -I"$build/upstream" -c "$build/upstream/$source.c" -o "$build/$source.o"
    set -- "$@" "$build/$source.o"
done
rm -f "$build/libpng.a"
ar rcs "$build/libpng.a" "$@"

# The Lean libraries: PngFfi (fuzz/ffi/Png/Ffi/: zlib, the smoke test and the unit harnesses'
# modules), the oracle and the decoder it uses, and the spec library, of which the link needs
# the object of Png.Spec.Quirks only (the decoder's one import from it).
cd "$project"
lake build PngFfi:static PngOracle:static PngDecoder:static PngSpec:static
lean_prefix=$(lean --print-prefix)

# Our own C, compiled once and linked into every program: fuzz/ffi/*.c and fuzz/vm/*.c, by glob,
# so that a task adds its C files without editing this script.
compile() { # SOURCE OBJECT
    "$cc" -std=gnu11 -O1 -g -fno-omit-frame-pointer -Wall -Wextra "$sanitizers" \
        -I"$project/fuzz/unit" -I"$project/fuzz/ffi" -I"$build/upstream" -I"$lean_prefix/include" \
        -c "$1" -o "$2"
}
set --
mkdir -p "$build/obj/ffi" "$build/obj/vm" "$build/obj/unit"
for dir in ffi vm; do
    for source in fuzz/$dir/*.c; do
        [ -e "$source" ] || continue
        name=$(basename "$source" .c)
        compile "$source" "$build/obj/$dir/$name.o"
        set -- "$@" "$build/obj/$dir/$name.o"
    done
done

# clang 14's ASan crashes at startup in some position-independent executables when the kernel
# randomises mmap with 32 bits (vm.mmap_rnd_bits), so every program is linked -no-pie.
link() { # OUTPUT SANITIZERS OBJECT...
    out=$1
    sanitize=$2
    shift 2
    "$cc" -no-pie -o "$out" "$sanitize" \
        -L"$lean_prefix/lib" -L"$lean_prefix/lib/lean" \
        -Wl,--start-group "$@" \
        .lake/build/lib/liblibpng_PngFfi.a .lake/build/lib/liblibpng_PngOracle.a \
        .lake/build/lib/liblibpng_PngDecoder.a .lake/build/lib/liblibpng_PngSpec.a \
        "$build/libpng.a" \
        -lStd -lInit -lleanrt -lcadical -Wl,--end-group \
        -Wl,-Bstatic -lc++ -lc++abi -lunwind -Wl,-Bdynamic \
        -lz -lgmp -luv -lpthread -ldl -lm
}

compile fuzz/ffi_smoke.c "$build/obj/ffi_smoke.o"
link "$build/ffi_smoke" "$sanitizers" "$build/obj/ffi_smoke.o" "$@"

# Unit harnesses (README.md, "Unit harnesses"): every fuzz/unit/NAME_diff.c is built into
# build/NAME_diff, so a harness is added by adding its files, and no list here names them.
for source in fuzz/unit/*_diff.c; do
    [ -e "$source" ] || continue
    name=$(basename "$source" .c)
    compile "$source" "$build/obj/unit/$name.o"
    link "$build/$name" "-fsanitize=address,undefined,fuzzer" "$build/obj/unit/$name.o" "$@"
done
