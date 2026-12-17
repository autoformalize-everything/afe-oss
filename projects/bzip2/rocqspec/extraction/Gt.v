(** Extraction of the Rocq copy [Bzip2Spec.Gt] to OCaml, for the differential fuzzer
    (trial/difffuzz/mainGtU.c): [main_gt], the Oracle function. Run by extract.sh, which writes
    ocaml/Gt.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant]: [nat], [positive], [Z], [bool], [option],
    pairs and std++'s classes are extracted from their Rocq definitions, so the OCaml computes
    exactly what Rocq does, at the price of speed (README.md, "Integers"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import Gt.

Extraction Language OCaml.
Extraction "Gt.ml" main_gt.
