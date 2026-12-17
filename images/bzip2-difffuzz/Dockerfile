# Image for the bzip2 trial's Rocq–Lean differential fuzzer (projects/bzip2/trial/difffuzz/).
#
#   DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g \
#       -t afe-bzip2-difffuzz:dev images/bzip2-difffuzz
#
# For afe-fleet's fuzz runner and container runtime (commands run in here as the worker's uid,
# the worktree mounted at its own path, no network). Contents: everything in afe-bzip2-lean:dev
# (Lean at projects/bzip2/lean-toolchain, Mathlib's build, clang 14 with libFuzzer), plus an
# opam root in /opt/opam with one switch, `rocq`: OCaml 4.14 (native compiler, ocamlfind,
# zarith), Rocq 9.1.1, rocq-stdlib 9.0.0 and std++ 1.12.0, the versions of the VST track's
# image. That is what projects/bzip2/rocqspec/ needs to build the Rocq copies of the Oracle and
# to extract them to OCaml, and what trial/difffuzz/build.sh needs to link the extracted OCaml
# into a libFuzzer harness. Rocq's and OCaml's commands are linked into /usr/local/bin.
#
# Rebuild when afe-bzip2-lean:dev is rebuilt (lean-toolchain or lake-manifest.json changed) or
# when the Rocq or OCaml versions below change (then regenerate rocqspec/ocaml/ with
# rocqspec/extract.sh and commit the difference).
FROM afe-bzip2-lean:dev

ARG OCAML_VERSION=4.14.2
ARG ROCQ_VERSION=9.1.1
ARG ROCQ_STDLIB_VERSION=9.0.0
ARG STDPP_VERSION=1.12.0

RUN apt-get update && apt-get install -y --no-install-recommends \
      opam libgmp-dev m4 pkg-config patch unzip rsync \
  && rm -rf /var/lib/apt/lists/*

ENV OPAMROOT=/opt/opam OPAMYES=1 OPAMCONFIRMLEVEL=unsafe-yes OPAMJOBS=8 OPAMCOLOR=never
RUN opam init --bare --disable-sandboxing --no-setup \
  && opam switch create rocq "ocaml-base-compiler.$OCAML_VERSION" \
  && opam repo add --this-switch coq-released https://coq.inria.fr/opam/released \
  && opam install --switch=rocq ocamlfind zarith "rocq-core.$ROCQ_VERSION" \
       "rocq-stdlib.$ROCQ_STDLIB_VERSION" "coq-stdpp.$STDPP_VERSION" \
  && opam clean --all-switches --download-cache --logs --repo-cache --switch-cleanup \
  && rm -rf /opt/opam/rocq/.opam-switch/sources /opt/opam/download-cache \
  && chmod -R a+rX /opt/opam

# Non-login shells (the fuzz runner's `docker run`) take PATH from here; login shells (the
# agents' `bash -lc`) reset it, and find the commands through /usr/local/bin.
ENV OPAM_SWITCH_PREFIX=/opt/opam/rocq
ENV PATH=/opt/opam/rocq/bin:$PATH
RUN for b in rocq coqc coqdep coq_makefile rocqchk ocamlfind ocamlopt ocamlopt.opt ocamlc \
        ocamlc.opt ocaml ocamldep ocamlmklib; do \
      if [ -e "/opt/opam/rocq/bin/$b" ]; then ln -sf "/opt/opam/rocq/bin/$b" /usr/local/bin/; fi; done \
  && rocq --version && ocamlfind ocamlopt -version \
  && printf 'From stdpp Require Import prelude.\nFrom Stdlib Require Import Extraction.\n' > /tmp/t.v \
  && env -i PATH=/usr/local/bin:/usr/bin:/bin HOME=/tmp rocq compile /tmp/t.v && rm -f /tmp/t.*
