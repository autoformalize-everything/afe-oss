# Agent image for the bzip2 `amd64` track (projects/bzip2/amd64): libbz2's x86-64 machine code.
#
#   DOCKER_BUILDKIT=0 docker build --memory=24g --memory-swap=24g --cpuset-cpus=0-15 \
#     -t afe-bzip2-amd64:dev -f images/bzip2-amd64/Dockerfile projects/bzip2/amd64
#
# Needs the local image afe-bzip2-lean:dev (images/bzip2-lean): Lean v4.36.0 and Mathlib, so that
# the Oracle, the Spec and the machine-code proofs can share one environment.
#
# For afe-fleet's container runtime: the agent CLI runs on the host, its commands run in here as
# the worker's uid, with the worktree mounted at the same path. Added to afe-bzip2-lean, all pinned:
# - Anthropic's x86-model (github.com/anthropics/rattle, the folder x86-model only: nothing of the
#   Rattle language or AnTT) at RATTLE_REV with amd64/patches/*.patch, in /opt/rattle, read-only,
#   with the Lean packages x86 (processor), x86-user (Linux process) and x86-demo (the program
#   logic in X86Demo/ProofInfra) built. Their own audits (Proofs/Proved: every statement proved,
#   no axioms but Lean's three) run as part of the build.
# - clang 22.1.8, the official release (SHA-256 checked), only the binaries the track uses, with
#   Debian's glibc headers. amd64/objects/build.sh compiles the seven objects with it; their hashes
#   are pinned in amd64/objects/SHA256SUMS. Same compiler as images/bzip2-prooflib.
# - GNU time.
#
# A checkout uses the model through amd64/vendor/x86-model -> /opt/rattle/x86-model, made by
# amd64/scripts/use-image-packages.sh (the fleet's `prepare`). No network is needed afterwards.
# Rebuild when RATTLE_REV, the patches, the LLVM release or afe-bzip2-lean:dev changes.
FROM afe-bzip2-lean:dev

ARG RATTLE_REV=3237c1496bb7566637d2bacf51c67d8c984d4e56
ARG LLVM_VERSION=22.1.8
ARG LLVM_SHA256=df0e1ecf16caf3489a272a5eea4eec9b0d82878f6477fa309504f918a0006384

RUN apt-get update && apt-get install -y --no-install-recommends time libc6-dev \
  && rm -rf /var/lib/apt/lists/*

# clang, verified, and only what the track needs.
RUN cd /tmp \
  && curl -fsSL -o llvm.tar.xz \
       "https://github.com/llvm/llvm-project/releases/download/llvmorg-${LLVM_VERSION}/LLVM-${LLVM_VERSION}-Linux-X64.tar.xz" \
  && echo "${LLVM_SHA256}  llvm.tar.xz" | sha256sum -c - \
  && mkdir -p /opt/llvm \
  && tar -xJf llvm.tar.xz -C /opt/llvm --strip-components=1 --wildcards \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/clang" "LLVM-${LLVM_VERSION}-Linux-X64/bin/clang-[0-9]*" \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-objdump" "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-nm" \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-readobj" "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-readelf" \
       "LLVM-${LLVM_VERSION}-Linux-X64/lib/clang/*/include/*" \
  && rm llvm.tar.xz \
  && for b in /opt/llvm/bin/*; do ln -sf "$b" /usr/local/bin/; done \
  && clang --version | grep -q "clang version ${LLVM_VERSION}"

# The model, patched and built, then read-only in the same layer. The git index is refreshed and
# compared by size and mtime only, as in images/bzip2-lean.
COPY patches/ /opt/rattle-patches/
RUN mkdir -p /opt/rattle && cd /opt/rattle && git init -q \
  && git remote add origin https://github.com/anthropics/rattle \
  && git sparse-checkout set x86-model \
  && git fetch -q --depth 1 --filter=blob:none origin "${RATTLE_REV}" \
  && git checkout -q --detach FETCH_HEAD && test "$(git rev-parse HEAD)" = "${RATTLE_REV}" \
  && git -c user.name=image -c user.email=image@localhost am -q /opt/rattle-patches/*.patch \
  && cd x86-model && LEAN_NUM_THREADS=12 lake build @x86 @x86-user @x86-demo \
  && chmod -R a+rX,a-w /opt/rattle \
  && git -C /opt/rattle config core.checkStat minimal && git -C /opt/rattle config core.trustctime false \
  && (git -C /opt/rattle update-index -q --refresh || true)
