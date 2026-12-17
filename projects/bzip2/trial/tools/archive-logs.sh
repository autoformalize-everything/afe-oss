#!/bin/sh
# Copy the trial's agent logs out of the fleet's home, into a dated archive (trial/README.md,
# "Agent logs"). Run it after each milestone:
#
#   projects/bzip2/trial/tools/archive-logs.sh [DEST]
#
# DEST defaults to /var/data/autoformalize-everything/trial-logs. The archive gets
# <DEST>/<UTC date>/:
#   logs/bzip2_verify_*/...   every attempt's directory: transcript.jsonl.gz, TASK.md, task.json, out/
#   events/*.jsonl.gz         the fleet's event logs, only the lines of trial tasks, gzipped
#   SHA256SUMS                over everything copied
# Copies are additive (cp --update=none): an earlier archive of the same day is completed, never overwritten.
set -eu
dest_root=${1:-/var/data/autoformalize-everything/trial-logs}
home=${AFE_FLEET_HOME:-${XDG_DATA_HOME:-$HOME/.local/share}/afe-fleet}/fleets/afe
day=$(date -u +%F)
dest="$dest_root/$day"
mkdir -p "$dest/logs" "$dest/events"

n=0
for d in "$home"/logs/bzip2_verify_*; do
  [ -d "$d" ] || continue
  cp -r --update=none "$d" "$dest/logs/"
  n=$((n + 1))
done

for f in "$home"/events/*.jsonl; do
  [ -f "$f" ] || continue
  out="$dest/events/$(basename "$f").gz"
  # only the trial's lines; skip logs with none
  if grep -Eq '"task": ?"bzip2/verify/' "$f"; then
    grep -E '"task": ?"bzip2/verify/' "$f" | gzip -9 > "$out.tmp" && mv "$out.tmp" "$out"
  fi
done

(cd "$dest" && find logs events -type f -print0 | sort -z | xargs -0 -r sha256sum > SHA256SUMS)
echo "archive-logs: $n task log directories and $(ls "$dest/events" | wc -l) event logs in $dest ($(du -sh "$dest" | cut -f1))"
