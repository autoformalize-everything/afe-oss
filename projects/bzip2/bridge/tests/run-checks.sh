#!/bin/sh
# Tests of the quirk checks of bridge/tools/check_task.py: a record whose theorems need a quirk it
# does not list, one that lists a quirk no theorem needs or a name that is not a field of `Quirks`,
# one with a theorem under a quirk before a strict one, one with only theorems under a quirk, and
# the control that passes (tests/check_quirks.py has the cases). Each case runs the real check on
# a changed copy of a record, against the built modules. From projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/check-quirks
mkdir -p "$out"
python3 bridge/tests/check_quirks.py "$out/cases" > "$out/run.log" 2>&1 \
  || { cat "$out/run.log"; echo "run-checks: FAILED"; exit 1; }
echo "run-checks: ok ($(grep -c ' as it should$' "$out/run.log") cases)"
