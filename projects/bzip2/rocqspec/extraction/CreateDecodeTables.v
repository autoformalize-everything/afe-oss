(** Extraction of the Rocq copy [Bzip2Spec.CreateDecodeTables] to OCaml, for the differential
    fuzzer (trial/difffuzz/BZ2_hbCreateDecodeTables.c). Run by extract.sh, which writes
    ocaml/CreateDecodeTables.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant]: [nat], [positive], [Z] and std++'s classes are
    extracted from their Rocq definitions, so the OCaml computes exactly what Rocq does, at the
    price of speed (README.md, "Integers"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import CreateDecodeTables.

Extraction Language OCaml.
Extraction "CreateDecodeTables.ml" create_decode_tables cdt_loops.
