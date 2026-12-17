#!/bin/sh
# Generate the Clight of the seven library sources from the unmodified upstream/ files:
#   tools/clightgen.sh [-o DIR] [SOURCE...]      # SOURCE: huffman, compress, ... (default: all)
# writes DIR/<source>.v (default DIR: clight/, the committed copies). Runs in the toolchain image
# (afe-bzip2-vst:dev); on a host without clightgen it re-runs itself there through ../vst.sh.
#
# The flags, the same for every file:
#   -normalize              every memory load in its own temporary, the form VST's forward needs;
#   -funstructured-switch   decompress.c's BZ2_decompress puts `case` labels inside loops (the
#                           GET_BITS macros); CompCert rejects that without this flag, and with it
#                           its front end turns the switch into gotos. No other file changes;
#   -D_DEFAULT_SOURCE       clightgen preprocesses with `gcc -E -std=c99`, which hides POSIX
#                           declarations; gcc's default dialect (gnu17, what upstream's Makefile
#                           uses) shows them. Without it fdopen is undeclared and bzlib.c calls it
#                           as an implicit `int fdopen()`, truncating the FILE* (bzopen_or_bzdopen);
#   -D_FILE_OFFSET_BITS=64  as upstream's Makefile (CFLAGS); fopen becomes fopen64.
# clightgen runs from upstream/ on the bare file name, so Info.source_file is "huffman.c".
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
# Inside the image only: a host may have another clightgen (Coq Platform ships CompCert 3.15).
if [ ! -x /home/opam/.opam/4.14/bin/clightgen ]; then
  exec "$here/vst.sh" tools/clightgen.sh "$@"
fi
out="$here/clight"
if [ "${1:-}" = -o ]; then out=$(cd "$2" && pwd); shift 2; fi
[ $# -gt 0 ] || set -- blocksort huffman crctable randtable compress decompress bzlib
cd "$here/../upstream"
for s in "$@"; do
  clightgen -normalize -funstructured-switch -D_DEFAULT_SOURCE -D_FILE_OFFSET_BITS=64 \
    -o "$out/$s.v" "$s.c"
done
