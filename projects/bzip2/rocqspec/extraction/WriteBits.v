(** Extraction of the Rocq copy [Bzip2Spec.WriteBits] to OCaml, for the differential fuzzer
    (trial/difffuzz/bsW.c). Run by extract.sh, which writes ocaml/WriteBits.ml(i); do not edit
    those by hand.

    No [Extract Inductive] or [Extract Constant] (rocqspec/README.md, "Extraction"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import WriteBits.

Extraction Language OCaml.
Extraction "WriteBits.ml" write_bits bs_writer.
