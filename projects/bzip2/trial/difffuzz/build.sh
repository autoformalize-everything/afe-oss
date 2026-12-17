#!/bin/sh
# Builds every Rocq–Lean differential fuzzing harness (README.md) into trial/difffuzz/build/:
# for each <function>.c here, build/<function>, a libFuzzer program linking
#   - the harness, with ASan, UBSan and libFuzzer;
#   - the Lean Oracle and the module Bzip2.DiffFuzz.<function> (Lake's static archives);
#   - <function>.ml and the extracted Rocq copies it uses (rocqspec/ocaml/), compiled by ocamlopt
#     with the OCaml runtime into one object (-output-complete-obj).
# First it checks that rocqspec/ocaml/ is what the Rocq copies extract to today, and fails if not.
# Needs the afe-bzip2-difffuzz:dev image (Lean, clang, OCaml, Rocq). Works from any directory.
#
#   sh projects/bzip2/trial/difffuzz/build.sh            every harness
#   sh projects/bzip2/trial/difffuzz/build.sh FUNCTION   one
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
project=$(CDPATH= cd -- "$here/../.." && pwd)
build="$here/build"
mkdir -p "$build"

sh "$project/rocqspec/extract.sh" --check

cd "$project"
sh tools/use-image-packages.sh
lake build Bzip2Oracle:static Bzip2Ffi:static Bzip2DiffFuzz:static

cc=${CC:-clang}
lean_prefix=$(lean --print-prefix)
ocaml_where=$(ocamlfind ocamlopt -where)
cflags="-std=gnu11 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined,fuzzer-no-link"
includes="-I$here -I$project/fuzz/unit -I$project/fuzz/ffi -I$project/upstream -I$lean_prefix/include -I$ocaml_where"

# bzip2_ffi_init, which starts one Lean module per process.
"$cc" $cflags $includes -c fuzz/ffi/bzip2_oracle.c -o "$build/bzip2_oracle.o"

if [ $# -gt 0 ]; then
  harnesses=$*
else
  harnesses=$(cd "$here" && ls *.c | sed 's/\.c$//')
fi
for f in $harnesses; do
  [ -f "$here/$f.c" ] && [ -f "$here/$f.ml" ] || { echo "build.sh: $f: needs $f.c and $f.ml"; exit 1; }
  # OCaml: the glue and the extracted modules it names (ocamldep), compiled in a directory of
  # their own so that nothing is written beside the sources.
  ml="$build/ml/$f"
  rm -rf "$ml"
  mkdir -p "$ml"
  cp "$here/$f.ml" "$ml/"
  modules=""
  for m in $(ocamlfind ocamldep -modules "$ml/$f.ml" | cut -d: -f2); do
    if [ -f "$project/rocqspec/ocaml/$m.ml" ]; then
      cp "$project/rocqspec/ocaml/$m.mli" "$project/rocqspec/ocaml/$m.ml" "$ml/"
      modules="$modules $m"
    fi
  done
  [ -n "$modules" ] || { echo "build.sh: $f.ml uses no module of rocqspec/ocaml/"; exit 1; }
  (cd "$ml"
   for m in $modules; do
     ocamlfind ocamlopt -g -w -a -c "$m.mli" "$m.ml"
   done
   ocamlfind ocamlopt -g -c "$f.ml"
   cmx=$(for m in $modules; do printf '%s.cmx ' "$m"; done)
   ocamlfind ocamlopt -g -output-complete-obj -o "$build/${f}_ml.o" $cmx "$f.cmx")

  "$cc" $cflags $includes -c "$here/$f.c" -o "$build/$f.o"
  # -no-pie: see fuzz/README.md (clang 14's ASan and 32-bit mmap randomisation).
  "$cc" -no-pie -fsanitize=address,undefined,fuzzer -o "$build/$f" \
      -L"$lean_prefix/lib" -L"$lean_prefix/lib/lean" \
      "$build/$f.o" "$build/${f}_ml.o" "$build/bzip2_oracle.o" \
      -Wl,--start-group \
      .lake/build/lib/libbzip2_Bzip2DiffFuzz.a .lake/build/lib/libbzip2_Bzip2Ffi.a \
      .lake/build/lib/libbzip2_Bzip2Oracle.a \
      -lInit -lleanrt -lcadical -Wl,--end-group \
      -Wl,-Bstatic -lc++ -lc++abi -lunwind -Wl,-Bdynamic \
      -lgmp -luv -lpthread -ldl -lm
  echo "build.sh: built $build/$f"
done
