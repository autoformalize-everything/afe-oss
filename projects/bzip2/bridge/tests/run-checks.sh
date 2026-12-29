#!/bin/sh
# Tests of the quirk and stack checks of bridge/tools/check_task.py: a record whose theorems need
# a quirk it does not list, one that lists a quirk no theorem needs or a name that is not a field
# of `Quirks`, one with a theorem under a quirk before a strict one, one with only theorems under
# a quirk, and the control that passes; and, for the stack, a record with no `stack`, a negative
# or non-numeric one, one that differs from the numeral of `<f>_stack`, one that does not list
# `<f>_stack`, one that lists a theorem without `StackRoom`, and two controls (a function that
# makes no call and one that does). The suite checks modified records and exercises the Lean
# checker on hypotheses and calls in theorem statements and on the `StackRoom` hypotheses of
# statements. It checks the exact callee lists and budgets, then proves that the linked
# library supplies the budgets of sendMTFValues. It also audits the axioms of the linked
# specifications and the closed library theorems. From projects/bzip2, in the image.
set -eu
cd "$(dirname "$0")/../.."
out=bridge/build/check-quirks
mkdir -p "$out"
python3 bridge/tests/check_quirks.py "$out/cases" > "$out/run.log" 2>&1 \
  || { cat "$out/run.log"; echo "run-checks: FAILED"; exit 1; }
lake build +Bzip2.Bridge.Lifted.Library +fn.BZ2_bzlibVersion.Stack +fn.BZ2_bz__AssertH__fail.Stack \
  +fn.BZ2_hbMakeCodeLengths.Stack +fn.BZ2_hbAssignCodes.Stack +fn.bsW.Stack > "$out/link-build.log" 2>&1 \
  || { tail -20 "$out/link-build.log"; echo "run-checks: FAILED"; exit 1; }
lake env lean bridge/tests/StackLink.lean > "$out/link.log" 2>&1 \
  || { cat "$out/link.log"; echo "run-checks: FAILED"; exit 1; }
echo "run-checks: linked stack bounds ok"
if ! sh bridge/tests/linked-specs.sh > "$out/spec-axioms.log" 2>&1; then
  tail -60 "$out/spec-axioms.log"; echo "run-checks: FAILED"; exit 1
fi
cat "$out/spec-axioms.log"
echo "run-checks: linked specification axioms ok"
lake build +Bzip2.Bridge.Closed > "$out/closed-build.log" 2>&1 \
  || { tail -60 "$out/closed-build.log"; echo "run-checks: FAILED"; exit 1; }
lake env lean bridge/tests/Closed.lean > "$out/closed-axioms.log" 2>&1 \
  || { cat "$out/closed-axioms.log"; echo "run-checks: FAILED"; exit 1; }
cat "$out/closed-axioms.log"
echo "run-checks: closed theorem axioms ok"
echo "run-checks: ok ($(grep -c ' as it should$' "$out/run.log") cases)"
