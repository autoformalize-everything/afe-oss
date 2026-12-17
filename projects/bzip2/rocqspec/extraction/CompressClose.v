(** Extraction of [Bzip2Spec.CompressClose] to OCaml for the differential fuzzer
    (trial/difffuzz/BZ2_bzCompressEnd.c). Run by extract.sh, which generates
    ocaml/CompressClose.ml and ocaml/CompressClose.mli. *)
From Stdlib Require Import Extraction.
From Bzip2Spec Require Import CompressClose.

Extraction Language OCaml.
Extraction "CompressClose.ml" compress_close.
