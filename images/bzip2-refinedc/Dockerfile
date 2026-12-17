# Agent image for the bzip2 RefinedC track (afe-tasks tasks/bzip2: image = "afe-bzip2-refinedc:dev").
#
#   projects/bzip2/refinedc/docker/build-image.sh       # once: the toolchain, afe-refinedc:e52b77f
#   docker build -t afe-bzip2-refinedc:dev images/bzip2-refinedc
#
# For afe-fleet's container runtime: the agent CLI runs on the host; its commands run in here as
# the worker's uid, with HOME set to a per-attempt directory and the worktree mounted at its own
# path. Contents: the round-0 toolchain image afe-refinedc:e52b77f (RefinedC e52b77f of
# 2026-12-04 with its frontend, Cerberus f11e6b3, Rocq 9.3.0, Iris, std++, Lithium, dune 3.23.1,
# OCaml 4.14, gcc for Cerberus's preprocessor), all in the opam switch /home/opam/.opam/4.14,
# readable by every uid; plus GNU time, python3 and git with safe.directory '*'. The switch's
# commands (refinedc, rocq, coqc, dune, ...) have wrappers in /usr/local/bin, and its environment is
# set both for plain and for login shells, so no `opam env` and no network is needed. A task
# needs nothing from the network: all Rocq libraries are prebuilt in the switch. RefinedC's
# source tree, with its documentation (ANNOTATIONS.md), tutorial/, examples/ and theories/, is at
# /opt/refinedc for agents to read.
#
# Rebuild when the toolchain changes (RefinedC, Cerberus or Rocq pins in
# projects/bzip2/refinedc/docker/install.sh: rebuild the base first) or when this file changes.
# The base is built by a script rather than here because it compiles Rocq, Iris and RefinedC
# from source in a memory-capped container (BuildKit does not enforce a memory limit).
ARG BASE=afe-refinedc:e52b77f
FROM ${BASE}

USER root
RUN apt-get update && apt-get install -y --no-install-recommends time python3 less \
  && rm -rf /var/lib/apt/lists/* \
  && git config --system --add safe.directory '*'

# What `eval $(opam env)` sets, for any uid. The dune cache is off: HOME is per attempt, so a
# cache there would only fill the attempt's directory; _build in the worktree is the cache.
ENV OPAM_SWITCH_PREFIX=/home/opam/.opam/4.14 \
    CAML_LD_LIBRARY_PATH=/home/opam/.opam/4.14/lib/stublibs:/home/opam/.opam/4.14/lib/ocaml/stublibs:/home/opam/.opam/4.14/lib/ocaml \
    OCAML_TOPLEVEL_PATH=/home/opam/.opam/4.14/lib/toplevel \
    DUNE_CACHE=disabled \
    PATH=/home/opam/.opam/4.14/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

# Login shells (`bash -lc`) reset PATH from /etc/profile: /etc/profile.d puts the switch first
# again, and /usr/local/bin has a wrapper for each of its commands. Wrappers, not symlinks: rocq
# finds its standard library from the path it was started by, and fails as /usr/local/bin/rocq.
RUN for b in /home/opam/.opam/4.14/bin/*; do \
      printf '#!/bin/sh\nexec %s "$@"\n' "$b" > "/usr/local/bin/${b##*/}"; \
      chmod 755 "/usr/local/bin/${b##*/}"; done \
  && { echo 'export PATH=/home/opam/.opam/4.14/bin:$PATH'; \
       echo 'export OPAM_SWITCH_PREFIX=/home/opam/.opam/4.14'; \
       echo "export CAML_LD_LIBRARY_PATH=$CAML_LD_LIBRARY_PATH"; \
       echo "export OCAML_TOPLEVEL_PATH=$OCAML_TOPLEVEL_PATH"; \
       echo 'export DUNE_CACHE=disabled'; } > /etc/profile.d/refinedc.sh \
  && chmod 755 /home/opam /home/opam/.opam \
  && ln -s /home/opam/.opam/4.14/.opam-switch/build/refinedc.dev.2026-12-04.0.e52b77f6 /opt/refinedc \
  && ls /opt/refinedc/ANNOTATIONS.md /opt/refinedc/tutorial /opt/refinedc/examples >/dev/null \
  && refinedc --version && /usr/local/bin/rocq c --config >/dev/null && dune --version \
  && /usr/bin/time --version

# The base's ENTRYPOINT is `opam exec --`, which needs an opam root in HOME: run commands as they are.
ENTRYPOINT []
CMD ["bash"]
WORKDIR /
