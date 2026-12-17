(** The table the funspec of [add_pair_to_block] (Spec.v) asks [BZ2_crc32Table] to hold, against
    the table the library defines. The funspec takes [data_at sht (tarray tuint 256)
    (ints crc_table) (gv _BZ2_crc32Table)]: [crc_table] is the Oracle's [Crc.table], copied in
    rocqspec/theories/AddPairToBlock.v, which computes its 256 entries as [Crc.entry] does.
    bzlib.c only declares the table (bzlib_private.h:155); crctable.c defines it, with the 256
    numbers written out (crctable.c:31-99). [crc32Table_init] says that the initializer clightgen
    makes of them ([Bzip2VST.Clight.crctable.v_BZ2_crc32Table], clight/crctable.v) is 256
    [Init_int32] entries holding exactly [crc_table], in order. *)
From Stdlib Require Import ZArith List.
From compcert Require Import Integers AST.
Require Bzip2VST.Clight.crctable.
From Bzip2Spec Require Import AddPairToBlock.

(** The 32-bit words of an initializer, as unsigned numbers; any other kind of entry is [-1],
    which no entry of [crc_table] is (they are in [0, 2^32), [crc_table_range]). *)
Definition init_words (l : list init_data) : list Z :=
  List.map (fun d => match d with Init_int32 i => Int.unsigned i | _ => (-1)%Z end) l.

Lemma crc32Table_init :
  init_words (gvar_init Bzip2VST.Clight.crctable.v_BZ2_crc32Table) = crc_table.
Proof. vm_compute. reflexivity. Qed.
