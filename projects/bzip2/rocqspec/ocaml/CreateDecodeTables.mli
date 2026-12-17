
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

val fst : ('a1, 'a2) prod -> 'a1

val snd : ('a1, 'a2) prod -> 'a2

type 'a list =
| Nil
| Cons of 'a * 'a list

val length : 'a1 list -> nat

type sumbool =
| Left
| Right

val add : nat -> nat -> nat

val sub : nat -> nat -> nat

type decision = sumbool

type ('a, 'b) relDecision = 'a -> 'b -> decision

val decide_rel : ('a1, 'a2) relDecision -> 'a1 -> 'a2 -> decision

type ('k, 'a, 'm) lookup = 'k -> 'm -> 'a option

val lookup0 : ('a1, 'a2, 'a3) lookup -> 'a1 -> 'a3 -> 'a2 option

type ('k, 'a, 'm) insert = 'k -> 'a -> 'm -> 'm

val insert0 : ('a1, 'a2, 'a3) insert -> 'a1 -> 'a2 -> 'a3 -> 'a3

type positive =
| XI of positive
| XO of positive
| XH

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

  val mul : positive -> positive -> positive

  val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1

  val div2 : positive -> positive

  val div2_up : positive -> positive

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat

  val of_succ_nat : nat -> positive
 end

module Coq_Pos :
 sig
  val eq_dec : positive -> positive -> sumbool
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

  val to_nat : z -> nat

  val of_nat : nat -> z

  val div2 : z -> z

  val shiftl : z -> z -> z

  val eq_dec : z -> z -> sumbool
 end

val bool_decide : decision -> bool

module Coq_Z :
 sig
  val eq_dec : (z, z) relDecision
 end

val list_lookup : (nat, 'a1, 'a1 list) lookup

val list_insert : (nat, 'a1, 'a1 list) insert

val replicate : nat -> 'a1 -> 'a1 list

val cdt_max_code_len : nat

val cdt_max_alpha_size : nat

val cdt_get : z list -> nat -> z

val cdt_perm_step : z list -> z -> (z list, z) prod -> nat -> (z list, z) prod

val cdt_perm_inner :
  z list -> z -> nat -> (z list, z) prod -> (z list, z) prod

val cdt_perm_outer :
  z list -> nat -> z -> nat -> (z list, z) prod -> (z list, z) prod

val cdt_perm_before :
  z list -> nat -> z -> z -> (z list, z) prod -> (z list, z) prod

val cdt_count_step : z list -> z list -> nat -> z list

val cdt_count : z list -> nat -> z list -> z list

val cdt_sum_step : z list -> nat -> z list

val cdt_sums : nat -> z list -> z list

val cdt_sums_before : z -> z list -> z list

val cdt_limit_step : z list -> (z list, z) prod -> z -> (z list, z) prod

val cdt_limit_loop :
  z list -> z -> nat -> (z list, z) prod -> (z list, z) prod

val cdt_limit_before :
  z list -> z -> z -> (z list, z) prod -> (z list, z) prod

val cdt_base_step : z list -> z list -> z -> z list

val cdt_base_loop : z list -> z -> nat -> z list -> z list

val cdt_base_before : z list -> z -> z -> z list -> z list

type decode_tables = { dt_limit : z list; dt_base : z list; dt_perm : 
                       z list; dt_min_len : z }

val cdt_loops : z list -> nat -> z -> z -> z list -> decode_tables

val create_decode_tables : z list -> z -> z -> decode_tables
