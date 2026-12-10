set -ex
export OPAMYES=1 OPAMJOBS=8
opam repo add coq-released "https://coq.inria.fr/opam/released"
opam update
# coq-vst 2.17 needs coq-compcert 3.18, which needs Rocq < 9.3; coq-stdpp 1.12.0 (for the
# spec copied from the RefinedC experiment) needs Rocq < 9.2. Hence Rocq 9.1.1.
opam install rocq-runtime.9.1.1 rocq-core.9.1.1 coq-core.9.1.1 coq.9.1.1 rocq-stdlib.9.0.0 \
  dune.3.23.1 menhir.20260209 coq-menhirlib.20260209 coq-flocq.4.2.2 \
  coq-compcert.3.18 coq-vst-zlist.2.13 coq-vst.2.17 coq-stdpp.1.12.0
opam list
opam clean -a -c -s --logs
