#!/bin/sh
# Build the afe-vst:2.17 image that vst.sh uses: VST 2.17, CompCert 3.18 (with clightgen),
# Rocq 9.1.1, std++ 1.12.0, all from the coq-released opam repository (versions pinned in
# install.sh). Installed in a memory-capped container, then committed (a memory limit on
# `docker build` is not enforced under BuildKit). Takes a while: it builds Rocq, CompCert and
# VST from source.
set -e
here=$(cd "$(dirname "$0")" && pwd)
docker rm -f afe-vst-build >/dev/null 2>&1 || true
docker run -d --name afe-vst-build --memory=16g --memory-swap=16g -v "$here:/work" \
  ocaml/opam:debian-12-ocaml-4.14 sleep infinity
docker exec afe-vst-build bash -l /work/install.sh
docker commit afe-vst-build afe-vst:2.17
docker rm -f afe-vst-build
