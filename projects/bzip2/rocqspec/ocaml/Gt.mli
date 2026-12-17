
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

type comparison =
| Eq
| Lt
| Gt

val compOpp : comparison -> comparison

type sumbool =
| Left
| Right

val add : nat -> nat -> nat

type decision = sumbool

type ('a, 'b) relDecision = 'a -> 'b -> decision

val decide_rel : ('a1, 'a2) relDecision -> 'a1 -> 'a2 -> decision

type ('k, 'a, 'm) lookup = 'k -> 'm -> 'a option

val lookup0 : ('a1, 'a2, 'a3) lookup -> 'a1 -> 'a3 -> 'a2 option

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

  val compare_cont : comparison -> positive -> positive -> comparison

  val compare : positive -> positive -> comparison

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat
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

  val compare : z -> z -> comparison

  val leb : z -> z -> bool

  val ltb : z -> z -> bool

  val to_nat : z -> nat

  val pos_div_eucl : positive -> z -> (z, z) prod

  val div_eucl : z -> z -> (z, z) prod

  val div : z -> z -> z

  val eq_dec : z -> z -> sumbool
 end

val z_lt_dec : z -> z -> sumbool

val z_gt_dec : z -> z -> sumbool

val z_ge_dec : z -> z -> sumbool

val not_dec : decision -> decision

val bool_decide : decision -> bool

module Coq_Z :
 sig
  val eq_dec : (z, z) relDecision

  val lt_dec : (z, z) relDecision

  val ge_dec : (z, z) relDecision

  val gt_dec : (z, z) relDecision
 end

val list_lookup : (nat, 'a1, 'a1 list) lookup

val mgt_get : z list -> z -> z

val mgt_cmp12 : z list -> nat -> z -> z -> bool option

val mgt_cmp8 : z list -> z list -> nat -> z -> z -> bool option

val mgt_wrap : z -> z -> z

val mgt_rounds :
  z list -> z list -> z -> nat -> z -> z -> z -> z -> (bool, z) prod

val mgt_loop : z list -> z list -> z -> z -> z -> z -> z -> (bool, z) prod

val main_gt : z list -> z list -> z -> z -> z -> z -> (bool, z) prod
