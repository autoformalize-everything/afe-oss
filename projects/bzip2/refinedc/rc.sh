#!/bin/sh
# Run a command in the RefinedC toolchain image (memory-capped), in this directory:
#   ./rc.sh refinedc check src/hb_assign_codes.c
# The image is built as described in README.md (RefinedC e52b77f, Rocq 9.3, dune 3.23.1).
here=$(cd "$(dirname "$0")" && pwd)
exec docker run --rm --memory=16g --memory-swap=16g -v "$here:/proj" -w /proj afe-refinedc:e52b77f \
  bash -lc 'eval $(opam env) && "$@"' rc "$@"
