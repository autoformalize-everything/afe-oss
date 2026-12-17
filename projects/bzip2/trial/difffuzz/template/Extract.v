(** Extraction of the Rocq copy [Bzip2Spec.TODO] to OCaml, for the differential fuzzer
    (trial/difffuzz/FUNCTION.c). Copy to rocqspec/extraction/TODO.v; rocqspec/extract.sh runs it
    and writes rocqspec/ocaml/TODO.ml(i): commit those, never edit them.

    No [Extract Inductive] or [Extract Constant] (rocqspec/README.md, "Extraction"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import TODO.

Extraction Language OCaml.
Extraction "TODO.ml" todo.
