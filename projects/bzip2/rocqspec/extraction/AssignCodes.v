(** Extraction of the Rocq copy [Bzip2Spec.AssignCodes] to OCaml, for the differential fuzzer
    (trial/difffuzz/BZ2_hbAssignCodes.c). Run by extract.sh, which writes
    ocaml/AssignCodes.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant]: [nat], [positive], [Z] and std++'s classes are
    extracted from their Rocq definitions, so the OCaml computes exactly what Rocq does, at the
    price of speed (README.md, "Integers"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import AssignCodes.

Extraction Language OCaml.
Extraction "AssignCodes.ml" assign_codes ac_before.
