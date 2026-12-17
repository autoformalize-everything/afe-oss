(** Extraction of the Rocq copy [Bzip2Spec.OutputRun] to OCaml, for the differential fuzzer
    (trial/difffuzz/unRLE_obuf_to_output_FAST.c): [output_run], the Oracle function, and
    [rand_nums], the table its randomisation mask reads. Run by extract.sh, which writes
    ocaml/OutputRun.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant]: [nat], [positive], [Z], [bool], [list] and
    std++'s classes are extracted from their Rocq definitions, so the OCaml computes exactly what
    Rocq does, at the price of speed (README.md, "Integers"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import OutputRun.

Extraction Language OCaml.
Extraction "OutputRun.ml" output_run rand_nums.
