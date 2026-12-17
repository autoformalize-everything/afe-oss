(** What every proof about a function of upstream/randtable.c shares: the generated Clight
    ([Bzip2VST.Clight.randtable], re-exported), its composite environment [CompSpecs] and the types
    of its globals [Vprog]. Setup work: tasks import this file, they do not edit it. *)
Require Import VST.floyd.proofauto.
Require Export Bzip2VST.Clight.randtable.
#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.
