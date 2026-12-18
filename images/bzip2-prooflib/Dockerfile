# Agent image for the bzip2 trial's `prooflib` track (projects/bzip2/prooflib):
#
#   DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g \
#     -t afe-bzip2-prooflib:dev -f images/bzip2-prooflib/Dockerfile projects/bzip2/prooflib
#
# (Built first as afe-bzip2-prooflib:cv-d0650dd, with --cpuset-cpus=0-15 --memory=32g, for task
# bzip2/toolchain/prooflib-upgrade; retagged :dev once that task merges.)
#
# (The legacy builder because it takes --memory: ProofLib's build runs many Lean processes of up
# to 2 GB at once.) For afe-fleet's container runtime: the agent CLI runs on the host, its
# commands run in here as the worker's uid, with the worktree mounted at the same path.
#
# Contents, all pinned (the proofs are about the bytes the compiler emits, so the compiler is part
# of the pin):
# - clang 22.1.8, the official LLVM release build (SHA-256 checked), only the binaries the track
#   uses: clang, llvm-objdump, llvm-nm, llvm-readelf, llvm-objcopy; plus Debian's AArch64 glibc
#   headers (libc6-dev-arm64-cross). 22.1.8 reproduces round 0's huffman.o byte for byte; 23.1.7
#   does not (it hoists the `alphaSize < 1` test out of BZ2_hbAssignCodes' outer loop).
#   projects/bzip2/prooflib/objects/build.sh compiles the seven library objects with it, and
#   their SHA-256s are pinned in objects/SHA256SUMS.
# - code-verification at COMMIT, from our fork autoformalize-everything/code-verification (upstream
#   google-deepmind/code-verification plus our branch `afe`), in /opt/code-verification, read-only,
#   with its Lean packages built (asm-core, arm64, prooflib-core, prooflib-arm64 with its opt-in
#   VDec decompiler library; the Lean version is the engine's own lean-toolchain) and its Rust
#   tools elf2lean, arm64-decompile and bv-smt (rustc 1.98.1, the repo's pin) in /usr/local/bin.
#   ProofLib's `bv_smt` tactics call bv-smt; elf2lean wants rustc and cargo on the PATH, so the
#   (minimal) Rust toolchain stays. The crates the tools build from stay in /opt/cargo/registry,
#   so a task can rebuild a tool offline (`cargo build --offline`, with a writable CARGO_HOME
#   holding a copy of the registry).
# - bash, git (safe.directory '*'), python3, coreutils, GNU time.
#
# A checkout uses the prebuilt engine through the symlink
# projects/bzip2/prooflib/vendor/code-verification -> /opt/code-verification, made by
# projects/bzip2/prooflib/scripts/use-image-packages.sh (the fleet's `prepare`). No network is
# needed afterwards.
#
# 7.5 GB; about 20 minutes from scratch. Rebuild when COMMIT (and with it the engine's
# lean-toolchain, which prooflib/lean-toolchain copies), the LLVM release or the Rust pin changes.
# Changing the compiler changes the objects: the pinned hashes then fail and every proof needs
# review.
FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e

ARG REPO=https://github.com/autoformalize-everything/code-verification
ARG COMMIT=d0650dd3a2ec5f02e3fb75f21ecaca0e26ebc979
ARG LLVM_VERSION=22.1.8
ARG LLVM_SHA256=df0e1ecf16caf3489a272a5eea4eec9b0d82878f6477fa309504f918a0006384
ARG RUST_VERSION=1.98.1

RUN apt-get update && apt-get install -y --no-install-recommends \
      bash build-essential ca-certificates curl git less libc6-dev-arm64-cross python3 time \
      xz-utils zstd \
  && rm -rf /var/lib/apt/lists/* \
  && git config --system --add safe.directory '*'

# Rust, at the code-verification repository's pin.
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo
RUN curl -fsSL https://sh.rustup.rs | sh -s -- -y --no-modify-path --profile minimal \
      --default-toolchain "${RUST_VERSION}" \
  && ln -s /opt/cargo/bin/* /usr/local/bin/ && rustc --version

# code-verification at the pin, then Lean at its own lean-toolchain.
RUN mkdir -p /opt/code-verification && cd /opt/code-verification \
  && git init -q && git remote add origin "${REPO}" \
  && git fetch -q --depth 1 origin "${COMMIT}" && git checkout -q --detach FETCH_HEAD \
  && [ "$(git rev-parse HEAD)" = "${COMMIT}" ]
ENV ELAN_HOME=/opt/elan
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none \
  && /opt/elan/bin/elan toolchain install "$(cat /opt/code-verification/lean-toolchain)" \
  && /opt/elan/bin/elan default "$(cat /opt/code-verification/lean-toolchain)" \
  && ln -s /opt/elan/bin/* /usr/local/bin/ && lean --version

# The Rust tools. The registry stays (read-only like the rest), for offline rebuilds.
RUN cd /opt/code-verification/arm64-semantics/tools \
  && cargo build --release --locked --bin elf2lean --bin arm64-decompile --bin bv-smt \
  && cp target/release/elf2lean target/release/arm64-decompile target/release/bv-smt /usr/local/bin/ \
  && rm -rf target && chmod -R a+rX /opt/cargo

# A downstream package importing ProofLib and VDec (package prooflib-arm64) needs facets (`VDec:shared`, the roots' `c.o`)
# that `lake build` in ProofLib does not make: a throwaway package that imports them makes them.
# Then read-only for the agents, in the same layer (a chmod in a layer of its own would copy the
# 2 GB). Lake runs `git` in packages; see images/bzip2-lean for why the index is refreshed and
# compared by size and mtime only.
RUN cd /opt/code-verification/arm64-semantics/ProofLib/Arm64 \
  && (lake build || lake build) && (lake build VDec || lake build VDec) \
  && mkdir /tmp/warm && cd /tmp/warm && cp /opt/code-verification/lean-toolchain . \
  && printf '%s\n' 'import Lake' 'open Lake DSL' 'package warm' \
       'require «prooflib-arm64» from "/opt/code-verification/arm64-semantics/ProofLib/Arm64"' \
       '@[default_target] lean_lib Warm' > lakefile.lean \
  && printf '%s\n' 'import ProofLib' 'import ProofLib.IPM' 'import ProofLib.VDec' \
       'import ProofLib.VDec.V2' 'import ProofLib.VDec.Lift.FnSound' 'import ProofLib.VDec.Lift.FnCert' \
       'import ProofLib.Core.ObjUnit' > Warm.lean \
  && lake build && cd / && rm -rf /tmp/warm \
  && chmod -R a+rX,a-w /opt/code-verification \
  && git -C /opt/code-verification config core.checkStat minimal \
  && git -C /opt/code-verification config core.trustctime false \
  && (git -C /opt/code-verification update-index -q --refresh || true)

# clang: the official release tarball, verified, and only what the track needs. Last, so that a
# compiler change does not rebuild the layers above.
RUN cd /tmp \
  && curl -fsSL -o llvm.tar.xz \
       "https://github.com/llvm/llvm-project/releases/download/llvmorg-${LLVM_VERSION}/LLVM-${LLVM_VERSION}-Linux-X64.tar.xz" \
  && echo "${LLVM_SHA256}  llvm.tar.xz" | sha256sum -c - \
  && mkdir -p /opt/llvm \
  && tar -xJf llvm.tar.xz -C /opt/llvm --strip-components=1 --wildcards \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/clang" "LLVM-${LLVM_VERSION}-Linux-X64/bin/clang-[0-9]*" \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-objdump" "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-nm" \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-readobj" "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-readelf" \
       "LLVM-${LLVM_VERSION}-Linux-X64/bin/llvm-objcopy" \
       "LLVM-${LLVM_VERSION}-Linux-X64/lib/clang/*/include/*" \
  && rm llvm.tar.xz \
  && for b in /opt/llvm/bin/*; do ln -s "$b" /usr/local/bin/; done \
  && clang --version && clang --version | grep -q "clang version ${LLVM_VERSION}"
