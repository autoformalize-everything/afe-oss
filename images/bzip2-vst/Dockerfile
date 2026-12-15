# Agent image for the bzip2 trial's VST track (projects/bzip2/vst; afe-tasks: image = "afe-bzip2-vst:dev").
#
#   DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g -t afe-bzip2-vst:dev \
#     -f images/bzip2-vst/Dockerfile projects/bzip2/vst/docker
#
# (The legacy builder, because BuildKit does not enforce --memory; the build compiles Rocq,
# CompCert and VST from source, about 20 minutes with 8 jobs.)
#
# For afe-fleet's container runtime: the agent CLI runs on the host; its commands run in here as
# the worker's uid, with the worktree mounted at the same path. Contents:
# - the round-0 toolchain (projects/bzip2/vst/docker/install.sh pins every version): Rocq 9.1.1,
#   rocq-stdlib 9.0.0, CompCert 3.18 (coq-compcert, with clightgen and ccomp), VST 2.17,
#   coq-vst-zlist 2.13, std++ 1.12.0, Flocq 4.2.2, OCaml 4.14.5, in the opam switch
#   /home/opam/.opam/4.14, owned by root: read-only for every task uid;
# - its commands (coqc, coqdep, coqtop, rocq, coqchk, coq_makefile, clightgen, ccomp, ocaml*)
#   linked into /usr/local/bin, so login shells find them without `opam env`;
# - libgmp-dev and pkg-config (opam depexts of zarith, installed here because the apt lists are
#   removed before opam runs);
# - gcc (clightgen preprocesses with `gcc -E`, so the generated Clight depends on this image's
#   glibc headers: Debian 12), bash, git (safe.directory '*'), python3 3.11 (tomllib), GNU time.
# Nothing is fetched while a task runs: every Rocq library a proof imports is in the switch.
# Rebuild when install.sh changes (a version bump), and then regenerate the committed Clight
# (projects/bzip2/vst/tools/clightgen.sh), because clightgen's output may change with it.
FROM ocaml/opam:debian-12-ocaml-4.14@sha256:88d71b75da47317e9761e66d8513a36aa99e2dacbaa89d43fa846ea3327638d0

USER root
RUN apt-get update && apt-get install -y --no-install-recommends \
      bash ca-certificates git less python3 time libgmp-dev pkg-config \
  && rm -rf /var/lib/apt/lists/* \
  && git config --system --add safe.directory '*'

USER opam
COPY install.sh /tmp/install.sh
# One layer: install, then hand the switch to root so that no task (whatever its uid, the
# image's own opam uid 1000 included) can change it. A chown or chmod in a later RUN would copy
# the whole switch into a second layer (1.7 GB).
RUN bash -l /tmp/install.sh \
  && rm -rf /home/opam/.opam/download-cache /home/opam/.opam/4.14/.opam-switch/sources \
  && sudo chown -R root:root /home/opam/.opam && sudo chmod -R a+rX,go-w /home/opam/.opam

USER root
RUN for b in coqc coqdep coqtop coqchk coqdoc coq_makefile coqnative rocq rocqchk \
              clightgen ccomp ocaml ocamlfind ocamlc ocamlopt ocamldep menhir; do \
       if [ -e /home/opam/.opam/4.14/bin/$b ]; then ln -sf /home/opam/.opam/4.14/bin/$b /usr/local/bin/$b; fi; \
     done \
  && clightgen -version && coqc --version
# For tools that ask opam where things are (not needed by coqc or clightgen).
ENV OPAM_SWITCH_PREFIX=/home/opam/.opam/4.14 OPAMROOT=/home/opam/.opam
# The base image runs everything through `opam exec --`; commands here need no opam.
ENTRYPOINT []
CMD ["bash"]
WORKDIR /
