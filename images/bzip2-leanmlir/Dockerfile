# Agent image for the bzip2 trial's `leanmlir` track (projects/bzip2/leanmlir).
#
#   docker build -t afe-bzip2-leanmlir:dev -f images/bzip2-leanmlir/Dockerfile projects/bzip2/leanmlir
#
# For afe-fleet's container runtime: the agent CLI runs on the host, its commands run in here as
# the worker's uid with the worktree mounted at the same path. Contents:
# - bash, git (safe.directory '*'), python3, coreutils, GNU time;
# - clang-19 and opt-19 (Debian trixie's LLVM 19.1.7), which tools/import_c.py uses to turn the
#   C into LLVM IR; the importer's output records their versions and check-task.sh regenerates it;
# - Lean (elan, toolchain leanprover/lean4:nightly-2025-12-01, Lean-MLIR's) in /opt/elan;
# - Lean-MLIR (opencompl/lean-mlir) at b8c4a7713 with leanmlir/patches/*.patch applied, in
#   /opt/lean-mlir, read-only, with its Lake packages (Mathlib, ...) and the modules the track
#   imports built. A checkout uses them through leanmlir/tools/prepare.sh, which links
#   leanmlir/.lake/packages -> /opt/lean-mlir/.lake/packages and leanmlir/.lean-mlir -> /opt/lean-mlir.
#
# Rebuild whenever leanmlir/patches/ changes (tools/prepare.sh refuses to run when the patches
# differ from the image's copy in /opt/lean-mlir/.bzip2-patches) or Lean-MLIR's pin moves.
# Mathlib is built in full, from source: its cache for this toolchain has expired. The Mathlib
# layer does not depend on the patches, so a change of patches rebuilds only the last layers.
# The build context is projects/bzip2/leanmlir; its .dockerignore keeps it to patches/. Build with
# the classic builder to cap memory: DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g ...
FROM debian:trixie-slim AS tools

RUN apt-get update && apt-get install -y --no-install-recommends \
      bash ca-certificates clang-19 llvm-19 coreutils curl git less python3 time xz-utils zstd \
  && rm -rf /var/lib/apt/lists/* \
  && git config --system --add safe.directory '*' \
  && ln -sf /usr/lib/llvm-19/bin/opt /usr/local/bin/opt-19 \
  && clang-19 --version && opt-19 --version

ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none \
  && elan toolchain install leanprover/lean4:nightly-2025-12-01 \
  && elan default leanprover/lean4:nightly-2025-12-01 \
  && lean --version \
  && chmod -R a+rX /opt/elan

# Lean-MLIR at the pin, and its Lake packages with Mathlib built in full. LEAN_NUM_THREADS bounds
# Lake's parallel `lean` processes (about 2 GB each).
FROM tools AS mathlib
ARG LEANMLIR_REV=b8c4a771319a044854a4bbb49b8821381ef86ff8
RUN git init -q /opt/lean-mlir && cd /opt/lean-mlir \
  && git remote add origin https://github.com/opencompl/lean-mlir \
  && git fetch -q --depth 1 origin "$LEANMLIR_REV" && git checkout -q FETCH_HEAD \
  && test "$(git rev-parse HEAD)" = "$LEANMLIR_REV"
RUN cd /opt/lean-mlir && LEAN_NUM_THREADS=5 lake build Mathlib

# The patches, and the Lean-MLIR modules the track imports, built. Then read-only: everything is
# root's, and the agents run as another uid. The chmod skips .lake/packages (Mathlib & co., from
# the layer above, already root's and not writable by others): a chmod there would copy all 9.8 GB
# of them into this layer.
FROM mathlib
COPY patches/ /opt/lean-mlir/.bzip2-patches/
RUN cd /opt/lean-mlir \
  && git -c user.name=image -c user.email=image@localhost am -q .bzip2-patches/*.patch \
  && LEAN_NUM_THREADS=5 lake build SSA.Projects.SLLVM.Dialect SSA.Projects.SLLVM.Tactic \
       SSA.Projects.SLLVM.Tests SSA.Projects.Scf.ScfFunctor \
  && find /opt/lean-mlir -path /opt/lean-mlir/.lake/packages -prune -o -exec chmod a+rX,a-w {} +

# Lake runs `git diff` in every package on every start; the agents (not root) cannot write the
# refreshed index back after the chmod above changed every ctime. Refresh each index now and
# compare only size and mtime (as images/bzip2-lean does).
RUN for p in /opt/lean-mlir /opt/lean-mlir/.lake/packages/*/; do \
      chmod u+w "$p/.git" "$p/.git/index" 2>/dev/null; \
      git -C "$p" config core.checkStat minimal && git -C "$p" config core.trustctime false \
      && git -C "$p" update-index -q --refresh; chmod a-w "$p/.git" "$p/.git/index" 2>/dev/null; \
    done; true

# Login shells reset PATH from /etc/profile: put the Lean commands where every shell finds them.
RUN ln -s /opt/elan/bin/* /usr/local/bin/
