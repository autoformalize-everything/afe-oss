#!/bin/sh
# Run a command in the VST toolchain image (memory-capped), in this directory:
#   ./vst.sh clightgen -normalize src/hb_assign_codes.c
# The image is built by docker/build-image.sh (VST 2.17, CompCert 3.18, Rocq 9.1.1, std++ 1.12.0).
here=$(cd "$(dirname "$0")" && pwd)
exec docker run --rm --memory=16g --memory-swap=16g --user "$(id -u):$(id -g)" \
  -v "$here:/proj" -w /proj afe-vst:2.17 \
  bash -lc 'eval $(opam env) && "$@"' vst "$@"
