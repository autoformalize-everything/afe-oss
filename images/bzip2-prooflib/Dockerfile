# Agent image for the bzip2 trial's `prooflib` track (projects/bzip2/prooflib):
#
#   DOCKER_BUILDKIT=0 docker build --memory=12g --memory-swap=12g \
#     -t afe-bzip2-prooflib:dev -f images/bzip2-prooflib/Dockerfile projects/bzip2/prooflib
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
# - google-deepmind/code-verification at COMMIT in /opt/code-verification, read-only, with its Lean
#   libraries built (Arm64, ProofLib and its VDec decompiler library, Lean 4.35 from lean-toolchain)
#   and its Rust tools rust-obj2lean, arm64-decompile and bv-smt (rustc 1.98.1, the repo's pin)
#   in /usr/local/bin. ProofLib's `bv_smt` tactics call bv-smt; rust-obj2lean wants rustc and
#   cargo on the PATH, so the (minimal) Rust toolchain stays.
# - bash, git (safe.directory '*'), python3, coreutils, GNU time.
#
# A checkout uses the prebuilt engine through the symlink
# projects/bzip2/prooflib/vendor/code-verification -> /opt/code-verification, made by
# projects/bzip2/prooflib/scripts/use-image-packages.sh (the fleet's `prepare`). No network is
# needed afterwards.
#
# 7.5 GB; about 20 minutes from scratch. Rebuild when COMMIT, the LLVM release, the Rust pin or
# prooflib/lean-toolchain changes. Changing the compiler changes the objects: the pinned hashes
# then fail and every proof needs review.
FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e

ARG COMMIT=72cffaefbd014bdc9dea1765251eb851cf02914a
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

# Lean, at prooflib/lean-toolchain (code-verification's own pin).
ENV ELAN_HOME=/opt/elan
COPY lean-toolchain /tmp/lean-toolchain
RUN curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --no-modify-path --default-toolchain none \
  && /opt/elan/bin/elan toolchain install "$(cat /tmp/lean-toolchain)" \
  && /opt/elan/bin/elan default "$(cat /tmp/lean-toolchain)" \
  && ln -s /opt/elan/bin/* /usr/local/bin/ && lean --version && rm /tmp/lean-toolchain

# code-verification at the pin: the Rust tools, then the Lean libraries. Lake runs out of
# memory now and then when many large modules build at once; a second `lake build` resumes.
RUN mkdir -p /opt/code-verification && cd /opt/code-verification \
  && git init -q && git remote add origin https://github.com/google-deepmind/code-verification \
  && git fetch -q --depth 1 origin "${COMMIT}" && git checkout -q --detach FETCH_HEAD \
  && [ "$(git rev-parse HEAD)" = "${COMMIT}" ]
RUN cd /opt/code-verification/arm64-semantics/tools \
  && cargo build --release --locked --bin rust-obj2lean --bin arm64-decompile --bin bv-smt \
  && cp target/release/rust-obj2lean target/release/arm64-decompile target/release/bv-smt /usr/local/bin/ \
  && rm -rf target /opt/cargo/registry /opt/cargo/git

# A downstream package importing ProofLib and VDec needs facets (`VDec:shared`, the roots' `c.o`)
# that `lake build` in ProofLib does not make: a throwaway package that imports them makes them.
# Then read-only for the agents, in the same layer (a chmod in a layer of its own would copy the
# 2 GB). Lake runs `git` in packages; see images/bzip2-lean for why the index is refreshed and
# compared by size and mtime only.
RUN cd /opt/code-verification/arm64-semantics/ProofLib \
  && (lake build || lake build) && (lake build VDec || lake build VDec) \
  && mkdir /tmp/warm && cd /tmp/warm && cp /opt/code-verification/lean-toolchain . \
  && printf '%s\n' 'import Lake' 'open Lake DSL' 'package warm' \
       'require prooflib from "/opt/code-verification/arm64-semantics/ProofLib"' \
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
