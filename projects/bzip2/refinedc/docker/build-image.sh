#!/bin/sh
# Build the toolchain base image afe-refinedc:e52b77f (images/bzip2-refinedc/Dockerfile builds the fleet image afe-bzip2-refinedc:dev on it): RefinedC e52b77f (2026-12-04), Rocq 9.3,
# Iris and Cerberus from RefinedC's pins. Installed in a memory-capped container, then committed
# (a memory limit on `docker build` is not enforced under BuildKit). Takes a while: it builds
# Rocq, Iris and RefinedC from source.
set -e
here=$(cd "$(dirname "$0")" && pwd)
docker rm -f afe-refinedc-build >/dev/null 2>&1 || true
docker run -d --name afe-refinedc-build --memory=16g --memory-swap=16g -v "$here:/work" \
  ocaml/opam:debian-12-ocaml-4.14 sleep infinity
docker exec afe-refinedc-build bash -l /work/install.sh
docker commit afe-refinedc-build afe-refinedc:e52b77f
docker rm -f afe-refinedc-build
