(** Extraction of the Rocq copy [Bzip2Spec.MakeCodeLengths] to OCaml, for the differential
    fuzzer (trial/difffuzz/BZ2_hbMakeCodeLengths.c). Run by extract.sh, which writes
    ocaml/MakeCodeLengths.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant] (rocqspec/README.md, "Extraction"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import MakeCodeLengths.

Extraction Language OCaml.
Extraction "MakeCodeLengths.ml" make_code_lengths.
