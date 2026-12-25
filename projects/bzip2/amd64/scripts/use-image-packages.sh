#!/bin/sh
# Point vendor/x86-model at the image's prebuilt, read-only model (/opt/rattle/x86-model: Anthropic's
# x86-model at the pin below, with patches/). The fleet runs it as `prepare`; check-task.sh and
# verify.sh run it too. Outside the image, set X86_MODEL to a checkout with patches/ applied.
set -eu
cd "$(dirname "$0")/.."
model="${X86_MODEL:-/opt/rattle/x86-model}"
if [ ! -d "$model" ]; then
  [ -e vendor/x86-model ] && exit 0
  echo "use-image-packages: no $model; use the afe-bzip2-amd64 image or set X86_MODEL" >&2; exit 1
fi
if [ -d /opt/rattle-patches ] && ! diff -rq patches /opt/rattle-patches >&2; then
  echo "use-image-packages: patches/ differ from the image's; rebuild the image" >&2; exit 1
fi
mkdir -p vendor && ln -sfn "$model" vendor/x86-model
