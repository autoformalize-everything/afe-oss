#!/bin/sh
# Check the refutation: forward_exit_not_semax_body (Final.v) says that VST's semax_body is false
# for a function with a reachable goto. Checks that
#   - forward_exit.v is what tools/clightgen.sh's clightgen and flags make of forward_exit.c,
#   - no file has Admitted, admit, give_up, Axiom or Parameter,
#   - the files build, in order,
#   - the theorem rests on nothing beyond what VST's own semax_prog_sound rests on.
#   goto/refutation/refute.sh          (from projects/bzip2/vst; runs in the toolchain image)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
vst=$(cd "$here/../.." && pwd)
if [ ! -x /home/opam/.opam/4.14/bin/coqc ]; then
  exec "$vst/vst.sh" goto/refutation/refute.sh "$@"
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$here"
cp forward_exit.c "$tmp/"
(cd "$tmp" && clightgen -normalize -funstructured-switch -D_DEFAULT_SOURCE -D_FILE_OFFSET_BITS=64 \
  -o forward_exit.v forward_exit.c)
if ! cmp -s "$tmp/forward_exit.v" forward_exit.v; then
  echo "refute: forward_exit.v is not clightgen's output"; exit 1
fi
if grep -nE '\b(Admitted|admit|give_up|Axiom|Parameter)\b' *.v | grep -v '^forward_exit\.v:'; then
  echo "refute: a file above is not a proof"; exit 1
fi
for f in forward_exit Spec Pre Run Triple Refute; do
  coqc -Q "$vst/goto" Bzip2VST.Goto -w -all "$f.v"
done
coqc -Q "$vst/goto" Bzip2VST.Goto -w -all Final.v > "$tmp/final.out"
cat "$tmp/final.out"
# Two "Axioms:" lists: the theorem's, then semax_prog_sound's.
python3 - "$tmp/final.out" <<'PY'
import re, sys
text = open(sys.argv[1]).read()
parts = text.split("Axioms:")
if len(parts) != 3:
    sys.exit("refute: expected two Print Assumptions lists")
names = [set(re.findall(r"^([A-Za-z_][\w.']*) :", p, re.M)) for p in parts[1:]]
extra = names[0] - names[1]
if extra:
    sys.exit("refute: the theorem rests on more than VST's soundness: " + ", ".join(sorted(extra)))
print("refute: ok, forward_exit_not_semax_body rests only on what semax_prog_sound rests on")
PY
