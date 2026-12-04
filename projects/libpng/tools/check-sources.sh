#!/bin/sh
# Source rules lake build cannot check. Works from any directory.
set -eu
cd "$(dirname "$0")/.."
fail=0
lean_files() { find "$@" -name '*.lean' 2>/dev/null; }

# No proof holes or new axioms (comments and strings ignored).
holes=$(lean_files spec decoder oracle proofs tests fuzz | xargs -r python3 tools/lean_holes.py || true)
[ -z "$holes" ] || { echo "sorry/admit/axiom:"; echo "$holes"; fail=1; }

# The decoder and the oracle (libpng's mirror) stay independent of Mathlib, the spec and each
# other: their comparison means something only if neither is built from the other. The spec
# imports neither.
bad=$(lean_files oracle | xargs -r grep -nE '^import\s+(Mathlib|Png\.Spec|Png\.Proofs|Png\.Decoder)' || true)
[ -z "$bad" ] || { echo "the oracle imports Mathlib, the spec, the decoder or the proofs:"; echo "$bad"; fail=1; }
# The decoder may import one spec module, Png.Spec.Quirks (it decodes for every Quirks), which
# therefore imports no Mathlib.
bad=$(lean_files decoder | xargs -r grep -nE '^import\s+(Mathlib|Png\.Spec|Png\.Proofs|Png\.Oracle)' \
  | grep -vE ':import\s+Png\.Spec\.Quirks\s*$' || true)
[ -z "$bad" ] || { echo "the decoder imports Mathlib, the spec (but Png.Spec.Quirks), the oracle or the proofs:"; echo "$bad"; fail=1; }
bad=$(grep -nE '^import\s+' spec/Png/Spec/Quirks.lean 2>/dev/null || true)
[ -z "$bad" ] || { echo "spec/Png/Spec/Quirks.lean imports something (the decoder imports it; keep it free of Mathlib and other modules):"; echo "$bad"; fail=1; }
bad=$(lean_files spec | xargs -r grep -nE '^import\s+Png\.(Decoder|Oracle|Proofs|Cli)' || true)
[ -z "$bad" ] || { echo "the spec imports the decoder, the oracle or the proofs:"; echo "$bad"; fail=1; }

# The shared root modules list no parts and are not edited by tasks: every change to one
# conflicts with every other open change. (Compared with where this branch left origin/master.)
if [ "$(git rev-parse --abbrev-ref HEAD 2>/dev/null)" != master ] && base=$(git merge-base origin/master HEAD 2>/dev/null); then
  roots="spec/Png/Spec.lean decoder/Png/Decoder.lean oracle/Png/Oracle.lean proofs/Png/Proofs.lean"
  bad=$( { git diff --name-only "$base" HEAD -- $roots; git status --porcelain -- $roots | cut -c4-; } | sort -u)
  [ -z "$bad" ] || { echo "shared root modules must not be changed (add your own module instead):"; echo "$bad"; fail=1; }
fi

exit $fail
