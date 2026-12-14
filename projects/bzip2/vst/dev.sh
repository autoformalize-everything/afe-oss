#!/bin/sh
# Development loop: regenerate and check only what changed since the last ./check.sh.
set -e
cd "$(dirname "$0")"
cp proof/*.v _build/
exec ./vst.sh sh -c 'cd _build && for f in "$@"; do coqc -Q . bzip2vst $f.v; done' dev "$@"
