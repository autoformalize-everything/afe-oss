# Agent image for the bzip2 trial's `leanmlir` track (projects/bzip2/leanmlir).
#
#   DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g \
#     -t afe-bzip2-leanmlir:dev -f images/bzip2-leanmlir/Dockerfile projects/bzip2/leanmlir
#
# Needs the local image afe-bzip2-lean:dev (images/bzip2-lean): Lean v4.36.0 and the Lake packages
# of projects/bzip2/lake-manifest.json, Mathlib v4.36.0 built. Nothing is built from Mathlib's
# sources here.
#
# For afe-fleet's container runtime: the agent CLI runs on the host, its commands run in here as
# the worker's uid with the worktree mounted at the same path. Contents:
# - bash, git (safe.directory '*'), python3, coreutils, GNU time;
# - clang-19 and opt-19 (Debian trixie's LLVM 19.1.7), which tools/import_c.py uses to turn the
#   C into LLVM IR; the importer's output records their versions and check-task.sh regenerates it;
# - Lean v4.36.0 (elan) in /opt/elan and Mathlib v4.36.0 & co. in /opt/bzip2-lake, from
#   afe-bzip2-lean:dev, read-only;
# - Lean-MLIR (opencompl/lean-mlir) at b8c4a7713 with leanmlir/patches/*.patch applied (0005-0006
#   port the subset the track uses to Lean v4.36.0), in /opt/lean-mlir, read-only, the modules the
#   track imports built. Its .lake/packages links to /opt/bzip2-lake's packages, except Cli, which
#   Lean-MLIR builds. A checkout uses it through leanmlir/tools/prepare.sh, which links
#   leanmlir/.lake/packages -> /opt/lean-mlir/.lake/packages and leanmlir/.lean-mlir -> /opt/lean-mlir.
#
# Rebuild whenever leanmlir/patches/ changes (tools/prepare.sh refuses to run when the patches
# differ from the image's copy in /opt/lean-mlir/.bzip2-patches), Lean-MLIR's pin moves, or
# afe-bzip2-lean:dev is rebuilt. The build context is projects/bzip2/leanmlir; its .dockerignore
# keeps it to patches/. Build with the classic builder to cap memory (command above).
FROM afe-bzip2-lean:dev AS lean

FROM debian:trixie-slim
RUN apt-get update && apt-get install -y --no-install-recommends \
      bash ca-certificates clang-19 llvm-19 coreutils curl git less python3 time xz-utils zstd \
  && rm -rf /var/lib/apt/lists/* \
  && git config --system --add safe.directory '*' \
  && ln -sf /usr/lib/llvm-19/bin/opt /usr/local/bin/opt-19 \
  && clang-19 --version && opt-19 --version

ENV ELAN_HOME=/opt/elan
ENV PATH=/opt/elan/bin:$PATH
COPY --from=lean /opt/elan /opt/elan
COPY --from=lean /opt/bzip2-lake /opt/bzip2-lake
RUN lean --version

# Lean-MLIR at the pin with the patches; its packages are afe-bzip2-lean's (Cli copied: Lean-MLIR
# needs it built, afe-bzip2-lean does not build it). LEAN_NUM_THREADS bounds Lake's parallel jobs.
ARG LEANMLIR_REV=b8c4a771319a044854a4bbb49b8821381ef86ff8
COPY patches/ /opt/lean-mlir/.bzip2-patches/
RUN cd /opt/lean-mlir && git init -q \
  && git remote add origin https://github.com/opencompl/lean-mlir \
  && git fetch -q --depth 1 origin "$LEANMLIR_REV" && git checkout -q FETCH_HEAD \
  && test "$(git rev-parse HEAD)" = "$LEANMLIR_REV" \
  && git -c user.name=image -c user.email=image@localhost am -q .bzip2-patches/*.patch \
  && mkdir -p .lake/packages \
  && for p in /opt/bzip2-lake/.lake/packages/*; do \
       n=$(basename "$p"); [ "$n" = Cli ] && cp -a "$p" .lake/packages/Cli || ln -s "$p" ".lake/packages/$n"; \
     done \
  && LEAN_NUM_THREADS=5 lake build SSA.Projects.SLLVM.Dialect SSA.Projects.SLLVM.Tactic \
       SSA.Projects.SLLVM.Tests SSA.Projects.Scf.ScfFunctor \
  && chmod -R a+rX,a-w /opt/lean-mlir \
  && git config core.checkStat minimal && git config core.trustctime false \
  && (git update-index -q --refresh || true) \
  && git -C .lake/packages/Cli config core.checkStat minimal \
  && git -C .lake/packages/Cli config core.trustctime false \
  && (git -C .lake/packages/Cli update-index -q --refresh || true)

# Login shells reset PATH from /etc/profile: put the Lean commands where every shell finds them.
RUN ln -s /opt/elan/bin/* /usr/local/bin/
