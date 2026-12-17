
type bool =
| True
| False

type nat =
| O
| S of nat

type 'a option =
| Some of 'a
| None

type ('a, 'b) prod =
| Pair of 'a * 'b

type 'a list =
| Nil
| Cons of 'a * 'a list

val app : 'a1 list -> 'a1 list -> 'a1 list

type comparison =
| Eq
| Lt
| Gt

val compOpp : comparison -> comparison

type sumbool =
| Left
| Right

val add : nat -> nat -> nat

val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list

val seq : nat -> nat -> nat list

val nth : nat -> 'a1 list -> 'a1 -> 'a1

type decision = sumbool

type ('a, 'b) relDecision = 'a -> 'b -> decision

val decide_rel : ('a1, 'a2) relDecision -> 'a1 -> 'a2 -> decision

type ('k, 'a, 'm) lookup = 'k -> 'm -> 'a option

val lookup0 : ('a1, 'a2, 'a3) lookup -> 'a1 -> 'a3 -> 'a2 option

type positive =
| XI of positive
| XO of positive
| XH

type n =
| N0
| Npos of positive

type z =
| Z0
| Zpos of positive
| Zneg of positive

module Pos :
 sig
  val succ : positive -> positive

  val add : positive -> positive -> positive

  val add_carry : positive -> positive -> positive

  val pred_double : positive -> positive

  val pred_N : positive -> n

  val mul : positive -> positive -> positive

  val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1

  val div2 : positive -> positive

  val div2_up : positive -> positive

  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val coq_Nsucc_double : n -> n

  val coq_Ndouble : n -> n

  val coq_lor : positive -> positive -> positive

  val coq_land : positive -> positive -> n

  val ldiff : positive -> positive -> n

  val coq_lxor : positive -> positive -> n

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat

  val of_succ_nat : nat -> positive
 end

module Coq_Pos :
 sig
  val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1

  val eq_dec : positive -> positive -> sumbool
 end

module N :
 sig
  val succ_pos : n -> positive

  val coq_lor : n -> n -> n

  val ldiff : n -> n -> n

  val coq_lxor : n -> n -> n
 end

module Z :
 sig
  val double : z -> z

  val succ_double : z -> z

  val pred_double : z -> z

  val pos_sub : positive -> positive -> z

  val add : z -> z -> z

  val opp : z -> z

  val sub : z -> z -> z

  val mul : z -> z -> z

  val pow_pos : z -> positive -> z

  val pow : z -> z -> z

  val compare : z -> z -> comparison

  val leb : z -> z -> bool

  val ltb : z -> z -> bool

  val max : z -> z -> z

  val min : z -> z -> z

  val to_nat : z -> nat

  val of_nat : nat -> z

  val of_N : n -> z

  val pos_div_eucl : positive -> z -> (z, z) prod

  val div_eucl : z -> z -> (z, z) prod

  val modulo : z -> z -> z

  val div2 : z -> z

  val shiftl : z -> z -> z

  val shiftr : z -> z -> z

  val coq_land : z -> z -> z

  val coq_lxor : z -> z -> z

  val eq_dec : z -> z -> sumbool
 end

val z_gt_dec : z -> z -> sumbool

val not_dec : decision -> decision

val bool_decide : decision -> bool

module Coq_Z :
 sig
  val eq_dec : (z, z) relDecision

  val gt_dec : (z, z) relDecision
 end

val list_lookup : (nat, 'a1, 'a1 list) lookup

val replicate : nat -> 'a1 -> 'a1 list

val crc_poly : z

val crc_entry_step : z -> z

val crc_entry_loop : nat -> z -> z

val crc_entry : z -> z

val crc_table : z list

val crc_get : z list -> nat -> z

val crc_update_byte : z -> z -> z

val apb_crc_loop : z -> nat -> z -> z

val out_to_nat : z -> nat

val out_get : z list -> z -> z

val out_nat_sub : z -> z -> z

val rand_nums : z list

type rand_state = { rand_n_to_go : z; rand_t_pos : z }

val rand_next : rand_state -> (bool, rand_state) prod

type walk = { walk_t_pos : z; walk_used : z; walk_rand : rand_state }

val walk_next : z list -> bool -> walk -> (z, walk) prod

val emit : z list -> z -> z -> nat -> (z list, z) prod

type out_state = { out_tt : z list; out_randomised : bool; out_nblock : 
                   z; out_walk : walk; out_k0 : z; out_state_out_len : 
                   z; out_state_out_ch : z; out_crc : z; out_stored_crc : 
                   z }

type out_result = { res_state : out_state; res_bytes : z list; res_avail : 
                    z; res_corrupt : bool }

type out_regs = { reg_len : z; reg_ch : z; reg_k0 : z; reg_walk : walk;
                  reg_crc : z; reg_avail : z; reg_out : z list }

val regs_with_len : out_regs -> z -> out_regs

val regs_with_ch : out_regs -> z -> out_regs

val regs_with_k0 : out_regs -> z -> out_regs

val regs_with_walk : out_regs -> walk -> out_regs

val regs_write : out_regs -> z -> out_regs

val small_loop :
  z list -> bool -> z -> nat -> out_regs -> (out_regs, bool) prod

type out_entry =
| EntryTop
| EntryOneLeft
| EntryNewRun

val fast_loop :
  z list -> z -> nat -> out_entry -> out_regs -> (out_regs, bool) prod

val out_save : out_state -> out_regs -> out_state

val output_run : bool -> out_state -> z -> out_result
