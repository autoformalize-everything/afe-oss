
type __ = Obj.t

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

type comparison =
| Eq
| Lt
| Gt

val compOpp : comparison -> comparison

val id : __ -> __

type sumbool =
| Left
| Right

val add : nat -> nat -> nat

val mul : nat -> nat -> nat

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

  val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1

  val to_nat : positive -> nat

  val of_succ_nat : nat -> positive
 end

module Coq_Pos :
 sig
  val eq_dec : positive -> positive -> sumbool
 end

module N :
 sig
  val succ_pos : n -> positive

  val coq_lor : n -> n -> n

  val coq_land : n -> n -> n

  val ldiff : n -> n -> n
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

  val max : z -> z -> z

  val to_nat : z -> nat

  val of_nat : nat -> z

  val of_N : n -> z

  val pos_div_eucl : positive -> z -> (z, z) prod

  val div_eucl : z -> z -> (z, z) prod

  val div : z -> z -> z

  val div2 : z -> z

  val shiftl : z -> z -> z

  val shiftr : z -> z -> z

  val coq_lor : z -> z -> z

  val coq_land : z -> z -> z

  val eq_dec : z -> z -> sumbool
 end

val z_lt_dec : z -> z -> sumbool

val z_gt_dec : z -> z -> sumbool

val not_dec : decision -> decision

val bool_decide : decision -> bool

val from_option : ('a1 -> 'a2) -> 'a2 -> 'a1 option -> 'a2

module Coq_Z :
 sig
  val eq_dec : (z, z) relDecision

  val lt_dec : (z, z) relDecision

  val gt_dec : (z, z) relDecision
 end

val list_lookup : (nat, 'a1, 'a1 list) lookup

val list_insert : (nat, 'a1, 'a1 list) insert

val replicate : nat -> 'a1 -> 'a1 list

val mcl_get : z list -> z -> z

val mcl_set : z list -> z -> z -> z list

val mcl_up_loop : z list -> z -> nat -> z list -> z -> (z list, z) prod

val mcl_upheap : z list -> z list -> z -> z list

val mcl_down_loop : z list -> z -> z -> nat -> z list -> z -> (z list, z) prod

val mcl_downheap : z list -> z list -> z -> z -> z list

type mcl_state = { ms_heap : z list; ms_weight : z list; ms_parent : 
                   z list; ms_nheap : z; ms_nnodes : z }

val mcl_start : nat -> z list -> mcl_state

val mcl_build_step : mcl_state -> z -> mcl_state

val mcl_build : nat -> mcl_state -> mcl_state

val mcl_addweights : z -> z -> z

val mcl_merge_step : mcl_state -> mcl_state

val mcl_merge : nat -> mcl_state -> mcl_state

val mcl_merge_loop : mcl_state -> mcl_state

val mcl_walk : z list -> nat -> z -> z -> z

val mcl_len_step :
  z list -> z -> (z list, bool) prod -> z -> (z list, bool) prod

val mcl_lens :
  z list -> z -> nat -> (z list, bool) prod -> (z list, bool) prod

val mcl_init_step : z list -> z list -> z -> z list

val mcl_init : z list -> nat -> z list -> z list

val mcl_round :
  nat -> z -> z list -> z list -> (mcl_state, (z list, bool) prod) prod

val mcl_scale_step : z list -> z -> z list

val mcl_scale : nat -> z list -> z list

val mcl_loop : nat -> z -> nat -> z list -> z list -> z list

val mcl_rounds : nat

val make_code_lengths : z list -> z -> z list
