#!/bin/sh
# Rebuild and check everything from scratch: the C is upstream's text, clightgen turns it into
# Clight, and Rocq checks the spec, the bridge lemmas and the VST proof, then prints the axioms
# and fails if any is not one of the six listed in README.md ("What is trusted").
#   ./docker/build-image.sh   # once: the afe-vst:2.17 image
#   ./check.sh
# Nothing is kept from an earlier run: _build/ is deleted first. The Clight file is generated
# here, never committed, so the proof is always about what clightgen makes of src/ today.
set -e
cd "$(dirname "$0")"
python3 tools/check_source.py
rm -rf _build
mkdir -p _build
cp proof/*.v _build/
./vst.sh bash -c '
  set -e
  cd _build
  clightgen -version
  coqc --version | head -1
  clightgen -normalize -o hb_assign_codes.v ../src/hb_assign_codes.c
  TIMEFORMAT="  %Rs"
  for f in hb_assign_codes assign_codes bridge verif_hb_assign_codes; do
    echo "coqc $f.v"
    time coqc -w -deprecated-from-Coq -Q . bzip2vst $f.v
  done
  coqc -Q . bzip2vst print_assumptions.v > axioms.txt
  cat axioms.txt'
# The axioms Print Assumptions may list; anything else (an Admitted lemma, say) fails the check.
allowed='ClassicalDedekindReals.sig_not_dec
ClassicalDedekindReals.sig_forall_dec
Axioms.prop_ext
FunctionalExtensionality.functional_extensionality_dep
Classical_Prop.classic
Ensembles.Extensionality_Ensembles'
found=$(grep -oE '^[A-Za-z_][A-Za-z0-9_.]* :' _build/axioms.txt | sed 's/ :$//')
bad=$(printf '%s\n' "$found" | grep -vxF "$allowed" || true)
if ! grep -q '^Axioms:' _build/axioms.txt || [ -n "$bad" ]; then
  echo "check: unexpected assumptions: ${bad:-(no Axioms: list)}"; exit 1
fi
echo "check: body_BZ2_hbAssignCodes proved; $(printf '%s\n' "$found" | wc -l) axioms, all expected"
