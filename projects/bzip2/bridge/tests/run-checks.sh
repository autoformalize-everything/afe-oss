#!/bin/sh
# Tests of the quirk and stack checks of bridge/tools/check_task.py: a record whose theorems need
# a quirk it does not list, one that lists a quirk no theorem needs or a name that is not a field
# of `Quirks`, one with a theorem under a quirk before a strict one, one with only theorems under
# a quirk, and the control that passes; and, for the stack, a record with no `stack`, a negative
# or non-numeric one, one that differs from the numeral of `<f>_stack`, one that does not list
# `<f>_stack`, one that lists a theorem without `StackRoom`, and two controls (a function that
# makes no call and one that does). The suite checks modified records and exercises the Lean
# checker on hypotheses and calls in theorem statements and on the `StackRoom` hypotheses of
# statements. From projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/check-quirks
mkdir -p "$out"
python3 bridge/tests/check_quirks.py "$out/cases" > "$out/run.log" 2>&1 \
  || { cat "$out/run.log"; echo "run-checks: FAILED"; exit 1; }
echo "run-checks: ok ($(grep -c ' as it should$' "$out/run.log") cases)"
