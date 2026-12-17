(** Extraction of the Rocq copy [Bzip2Spec.AddPairToBlock] to OCaml, for the differential fuzzer
    (trial/difffuzz/add_pair_to_block.c): [add_pair_to_block], the Oracle function, and
    [crc_table], the table its CRC step reads. Run by extract.sh, which writes
    ocaml/AddPairToBlock.ml(i); do not edit those by hand.

    No [Extract Inductive] or [Extract Constant]: [nat], [positive], [Z], [bool], [option] and
    std++'s classes are extracted from their Rocq definitions, so the OCaml computes exactly what
    Rocq does, at the price of speed (README.md, "Integers"). *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import AddPairToBlock.

Extraction Language OCaml.
Extraction "AddPairToBlock.ml" add_pair_to_block crc_table.
