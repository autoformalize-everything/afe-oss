set -ex
export OPAMYES=1 OPAMJOBS=12
opam repo add coq-released "https://coq.inria.fr/opam/released"
opam repo add iris-dev "https://gitlab.mpi-sws.org/iris/opam.git"
opam update
# cerberus-lib at the commit RefinedC pins uses `(using coq 0.8)`, which dune 3.24 removed
opam pin add -n -y dune 3.23.1
opam pin add -n -y cerberus-lib "git+https://github.com/rems-project/cerberus.git#f11e6b335a687c1b77539f7e5695607d09dfc3ea"
opam pin add -y refinedc "git+https://gitlab.mpi-sws.org/iris/refinedc.git#e52b77f"
