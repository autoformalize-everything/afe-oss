# Agent image for the bzip2 trial's `bridge` track (afe-tasks: image = "afe-bzip2-bridge:dev").
#
#   docker build -t afe-bzip2-bridge:dev -f images/bzip2-bridge/Dockerfile images/bzip2-bridge
#
# afe-bzip2-lean:dev (images/bzip2-lean/Dockerfile: Lean at projects/bzip2/lean-toolchain, the
# prebuilt Mathlib in /opt/bzip2-lake, clang and opt 14, python3, git with safe.directory '*')
# already holds the whole bridge toolchain: the lifter (bridge/tools/lift_llvm.py) runs clang 14
# and /usr/lib/llvm-14/bin/opt, the checks run python3 (tomllib) and Lean. This image only adds
# GNU time (/usr/bin/time), which trial/CONTRACT.md §1 asks of every track's image for measuring
# checks. Build afe-bzip2-lean:dev first; rebuild this whenever that one is rebuilt. If `time`
# moves into images/bzip2-lean, this image can go and the track can use afe-bzip2-lean:dev.
#
# For afe-fleet's container runtime (the agent CLI on the host, its commands in here as the
# worker's uid, the worktree mounted at the same path, no network). A checkout links the
# image's Lake packages with projects/bzip2/tools/use-image-packages.sh (the fleet's `prepare`).
FROM afe-bzip2-lean:dev

RUN apt-get update && apt-get install -y --no-install-recommends time \
  && rm -rf /var/lib/apt/lists/* \
  && /usr/bin/time -v true
