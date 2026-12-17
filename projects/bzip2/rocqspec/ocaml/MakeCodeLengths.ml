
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

(** val fst : ('a1, 'a2) prod -> 'a1 **)

let fst = function
| Pair (x, _) -> x

(** val snd : ('a1, 'a2) prod -> 'a2 **)

let snd = function
| Pair (_, y) -> y

type 'a list =
| Nil
| Cons of 'a * 'a list

(** val length : 'a1 list -> nat **)

let rec length = function
| Nil -> O
| Cons (_, l') -> S (length l')

type comparison =
| Eq
| Lt
| Gt

(** val compOpp : comparison -> comparison **)

let compOpp = function
| Eq -> Eq
| Lt -> Gt
| Gt -> Lt

(** val id : __ -> __ **)

let id x =
  x

type sumbool =
| Left
| Right

module Coq__1 = struct
 (** val add : nat -> nat -> nat **)

 let rec add n0 m =
   match n0 with
   | O -> m
   | S p -> S (add p m)
end
include Coq__1

(** val mul : nat -> nat -> nat **)

let rec mul n0 m =
  match n0 with
  | O -> O
  | S p -> add m (mul p m)

type decision = sumbool

type ('a, 'b) relDecision = 'a -> 'b -> decision

(** val decide_rel : ('a1, 'a2) relDecision -> 'a1 -> 'a2 -> decision **)

let decide_rel relDecision0 =
  relDecision0

type ('k, 'a, 'm) lookup = 'k -> 'm -> 'a option

(** val lookup0 : ('a1, 'a2, 'a3) lookup -> 'a1 -> 'a3 -> 'a2 option **)

let lookup0 lookup1 =
  lookup1

type ('k, 'a, 'm) insert = 'k -> 'a -> 'm -> 'm

(** val insert0 : ('a1, 'a2, 'a3) insert -> 'a1 -> 'a2 -> 'a3 -> 'a3 **)

let insert0 insert1 =
  insert1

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

module Pos =
 struct
  (** val succ : positive -> positive **)

  let rec succ = function
  | XI p -> XO (succ p)
  | XO p -> XI p
  | XH -> XO XH

  (** val add : positive -> positive -> positive **)

  let rec add x y =
    match x with
    | XI p ->
      (match y with
       | XI q -> XO (add_carry p q)
       | XO q -> XI (add p q)
       | XH -> XO (succ p))
    | XO p ->
      (match y with
       | XI q -> XI (add p q)
       | XO q -> XO (add p q)
       | XH -> XI p)
    | XH -> (match y with
             | XI q -> XO (succ q)
             | XO q -> XI q
             | XH -> XO XH)

  (** val add_carry : positive -> positive -> positive **)

  and add_carry x y =
    match x with
    | XI p ->
      (match y with
       | XI q -> XI (add_carry p q)
       | XO q -> XO (add_carry p q)
       | XH -> XI (succ p))
    | XO p ->
      (match y with
       | XI q -> XO (add_carry p q)
       | XO q -> XI (add p q)
       | XH -> XO (succ p))
    | XH ->
      (match y with
       | XI q -> XI (succ q)
       | XO q -> XO (succ q)
       | XH -> XI XH)

  (** val pred_double : positive -> positive **)

  let rec pred_double = function
  | XI p -> XI (XO p)
  | XO p -> XI (pred_double p)
  | XH -> XH

  (** val pred_N : positive -> n **)

  let pred_N = function
  | XI p -> Npos (XO p)
  | XO p -> Npos (pred_double p)
  | XH -> N0

  (** val mul : positive -> positive -> positive **)

  let rec mul x y =
    match x with
    | XI p -> add y (XO (mul p y))
    | XO p -> XO (mul p y)
    | XH -> y

  (** val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1 **)

  let rec iter f x = function
  | XI n' -> f (iter f (iter f x n') n')
  | XO n' -> iter f (iter f x n') n'
  | XH -> f x

  (** val div2 : positive -> positive **)

  let div2 = function
  | XI p0 -> p0
  | XO p0 -> p0
  | XH -> XH

  (** val div2_up : positive -> positive **)

  let div2_up = function
  | XI p0 -> succ p0
  | XO p0 -> p0
  | XH -> XH

  (** val compare_cont : comparison -> positive -> positive -> comparison **)

  let rec compare_cont r x y =
    match x with
    | XI p ->
      (match y with
       | XI q -> compare_cont r p q
       | XO q -> compare_cont Gt p q
       | XH -> Gt)
    | XO p ->
      (match y with
       | XI q -> compare_cont Lt p q
       | XO q -> compare_cont r p q
       | XH -> Gt)
    | XH -> (match y with
             | XH -> r
             | _ -> Lt)

  (** val compare : positive -> positive -> comparison **)

  let compare =
    compare_cont Eq

  (** val coq_Nsucc_double : n -> n **)

  let coq_Nsucc_double = function
  | N0 -> Npos XH
  | Npos p -> Npos (XI p)

  (** val coq_Ndouble : n -> n **)

  let coq_Ndouble = function
  | N0 -> N0
  | Npos p -> Npos (XO p)

  (** val coq_lor : positive -> positive -> positive **)

  let rec coq_lor p q =
    match p with
    | XI p0 ->
      (match q with
       | XI q0 -> XI (coq_lor p0 q0)
       | XO q0 -> XI (coq_lor p0 q0)
       | XH -> p)
    | XO p0 ->
      (match q with
       | XI q0 -> XI (coq_lor p0 q0)
       | XO q0 -> XO (coq_lor p0 q0)
       | XH -> XI p0)
    | XH -> (match q with
             | XO q0 -> XI q0
             | _ -> q)

  (** val coq_land : positive -> positive -> n **)

  let rec coq_land p q =
    match p with
    | XI p0 ->
      (match q with
       | XI q0 -> coq_Nsucc_double (coq_land p0 q0)
       | XO q0 -> coq_Ndouble (coq_land p0 q0)
       | XH -> Npos XH)
    | XO p0 ->
      (match q with
       | XI q0 -> coq_Ndouble (coq_land p0 q0)
       | XO q0 -> coq_Ndouble (coq_land p0 q0)
       | XH -> N0)
    | XH -> (match q with
             | XO _ -> N0
             | _ -> Npos XH)

  (** val ldiff : positive -> positive -> n **)

  let rec ldiff p q =
    match p with
    | XI p0 ->
      (match q with
       | XI q0 -> coq_Ndouble (ldiff p0 q0)
       | XO q0 -> coq_Nsucc_double (ldiff p0 q0)
       | XH -> Npos (XO p0))
    | XO p0 ->
      (match q with
       | XI q0 -> coq_Ndouble (ldiff p0 q0)
       | XO q0 -> coq_Ndouble (ldiff p0 q0)
       | XH -> Npos p)
    | XH -> (match q with
             | XO _ -> Npos XH
             | _ -> N0)

  (** val iter_op : ('a1 -> 'a1 -> 'a1) -> positive -> 'a1 -> 'a1 **)

  let rec iter_op op p a =
    match p with
    | XI p0 -> op a (iter_op op p0 (op a a))
    | XO p0 -> iter_op op p0 (op a a)
    | XH -> a

  (** val to_nat : positive -> nat **)

  let to_nat x =
    iter_op Coq__1.add x (S O)

  (** val of_succ_nat : nat -> positive **)

  let rec of_succ_nat = function
  | O -> XH
  | S x -> succ (of_succ_nat x)
 end

module Coq_Pos =
 struct
  (** val eq_dec : positive -> positive -> sumbool **)

  let rec eq_dec p x0 =
    match p with
    | XI p0 -> (match x0 with
                | XI p1 -> eq_dec p0 p1
                | _ -> Right)
    | XO p0 -> (match x0 with
                | XO p1 -> eq_dec p0 p1
                | _ -> Right)
    | XH -> (match x0 with
             | XH -> Left
             | _ -> Right)
 end

module N =
 struct
  (** val succ_pos : n -> positive **)

  let succ_pos = function
  | N0 -> XH
  | Npos p -> Pos.succ p

  (** val coq_lor : n -> n -> n **)

  let coq_lor n0 m =
    match n0 with
    | N0 -> m
    | Npos p -> (match m with
                 | N0 -> n0
                 | Npos q -> Npos (Pos.coq_lor p q))

  (** val coq_land : n -> n -> n **)

  let coq_land n0 m =
    match n0 with
    | N0 -> N0
    | Npos p -> (match m with
                 | N0 -> N0
                 | Npos q -> Pos.coq_land p q)

  (** val ldiff : n -> n -> n **)

  let ldiff n0 m =
    match n0 with
    | N0 -> N0
    | Npos p -> (match m with
                 | N0 -> n0
                 | Npos q -> Pos.ldiff p q)
 end

module Z =
 struct
  (** val double : z -> z **)

  let double = function
  | Z0 -> Z0
  | Zpos p -> Zpos (XO p)
  | Zneg p -> Zneg (XO p)

  (** val succ_double : z -> z **)

  let succ_double = function
  | Z0 -> Zpos XH
  | Zpos p -> Zpos (XI p)
  | Zneg p -> Zneg (Pos.pred_double p)

  (** val pred_double : z -> z **)

  let pred_double = function
  | Z0 -> Zneg XH
  | Zpos p -> Zpos (Pos.pred_double p)
  | Zneg p -> Zneg (XI p)

  (** val pos_sub : positive -> positive -> z **)

  let rec pos_sub x y =
    match x with
    | XI p ->
      (match y with
       | XI q -> double (pos_sub p q)
       | XO q -> succ_double (pos_sub p q)
       | XH -> Zpos (XO p))
    | XO p ->
      (match y with
       | XI q -> pred_double (pos_sub p q)
       | XO q -> double (pos_sub p q)
       | XH -> Zpos (Pos.pred_double p))
    | XH ->
      (match y with
       | XI q -> Zneg (XO q)
       | XO q -> Zneg (Pos.pred_double q)
       | XH -> Z0)

  (** val add : z -> z -> z **)

  let add x y =
    match x with
    | Z0 -> y
    | Zpos x' ->
      (match y with
       | Z0 -> x
       | Zpos y' -> Zpos (Pos.add x' y')
       | Zneg y' -> pos_sub x' y')
    | Zneg x' ->
      (match y with
       | Z0 -> x
       | Zpos y' -> pos_sub y' x'
       | Zneg y' -> Zneg (Pos.add x' y'))

  (** val opp : z -> z **)

  let opp = function
  | Z0 -> Z0
  | Zpos x0 -> Zneg x0
  | Zneg x0 -> Zpos x0

  (** val sub : z -> z -> z **)

  let sub m n0 =
    add m (opp n0)

  (** val mul : z -> z -> z **)

  let mul x y =
    match x with
    | Z0 -> Z0
    | Zpos x' ->
      (match y with
       | Z0 -> Z0
       | Zpos y' -> Zpos (Pos.mul x' y')
       | Zneg y' -> Zneg (Pos.mul x' y'))
    | Zneg x' ->
      (match y with
       | Z0 -> Z0
       | Zpos y' -> Zneg (Pos.mul x' y')
       | Zneg y' -> Zpos (Pos.mul x' y'))

  (** val compare : z -> z -> comparison **)

  let compare x y =
    match x with
    | Z0 -> (match y with
             | Z0 -> Eq
             | Zpos _ -> Lt
             | Zneg _ -> Gt)
    | Zpos x' -> (match y with
                  | Zpos y' -> Pos.compare x' y'
                  | _ -> Gt)
    | Zneg x' ->
      (match y with
       | Zneg y' -> compOpp (Pos.compare x' y')
       | _ -> Lt)

  (** val leb : z -> z -> bool **)

  let leb x y =
    match compare x y with
    | Gt -> False
    | _ -> True

  (** val ltb : z -> z -> bool **)

  let ltb x y =
    match compare x y with
    | Lt -> True
    | _ -> False

  (** val max : z -> z -> z **)

  let max n0 m =
    match compare n0 m with
    | Lt -> m
    | _ -> n0

  (** val to_nat : z -> nat **)

  let to_nat = function
  | Zpos p -> Pos.to_nat p
  | _ -> O

  (** val of_nat : nat -> z **)

  let of_nat = function
  | O -> Z0
  | S n1 -> Zpos (Pos.of_succ_nat n1)

  (** val of_N : n -> z **)

  let of_N = function
  | N0 -> Z0
  | Npos p -> Zpos p

  (** val pos_div_eucl : positive -> z -> (z, z) prod **)

  let rec pos_div_eucl a b =
    match a with
    | XI a' ->
      let Pair (q, r) = pos_div_eucl a' b in
      let r' = add (mul (Zpos (XO XH)) r) (Zpos XH) in
      (match ltb r' b with
       | True -> Pair ((mul (Zpos (XO XH)) q), r')
       | False -> Pair ((add (mul (Zpos (XO XH)) q) (Zpos XH)), (sub r' b)))
    | XO a' ->
      let Pair (q, r) = pos_div_eucl a' b in
      let r' = mul (Zpos (XO XH)) r in
      (match ltb r' b with
       | True -> Pair ((mul (Zpos (XO XH)) q), r')
       | False -> Pair ((add (mul (Zpos (XO XH)) q) (Zpos XH)), (sub r' b)))
    | XH ->
      (match leb (Zpos (XO XH)) b with
       | True -> Pair (Z0, (Zpos XH))
       | False -> Pair ((Zpos XH), Z0))

  (** val div_eucl : z -> z -> (z, z) prod **)

  let div_eucl a b =
    match a with
    | Z0 -> Pair (Z0, Z0)
    | Zpos a' ->
      (match b with
       | Z0 -> Pair (Z0, a)
       | Zpos _ -> pos_div_eucl a' b
       | Zneg b' ->
         let Pair (q, r) = pos_div_eucl a' (Zpos b') in
         (match r with
          | Z0 -> Pair ((opp q), Z0)
          | _ -> Pair ((opp (add q (Zpos XH))), (add b r))))
    | Zneg a' ->
      (match b with
       | Z0 -> Pair (Z0, a)
       | Zpos _ ->
         let Pair (q, r) = pos_div_eucl a' b in
         (match r with
          | Z0 -> Pair ((opp q), Z0)
          | _ -> Pair ((opp (add q (Zpos XH))), (sub b r)))
       | Zneg b' ->
         let Pair (q, r) = pos_div_eucl a' (Zpos b') in Pair (q, (opp r)))

  (** val div : z -> z -> z **)

  let div a b =
    let Pair (q, _) = div_eucl a b in q

  (** val div2 : z -> z **)

  let div2 = function
  | Z0 -> Z0
  | Zpos p -> (match p with
               | XH -> Z0
               | _ -> Zpos (Pos.div2 p))
  | Zneg p -> Zneg (Pos.div2_up p)

  (** val shiftl : z -> z -> z **)

  let shiftl a = function
  | Z0 -> a
  | Zpos p -> Pos.iter (mul (Zpos (XO XH))) a p
  | Zneg p -> Pos.iter div2 a p

  (** val shiftr : z -> z -> z **)

  let shiftr a n0 =
    shiftl a (opp n0)

  (** val coq_lor : z -> z -> z **)

  let coq_lor a b =
    match a with
    | Z0 -> b
    | Zpos a0 ->
      (match b with
       | Z0 -> a
       | Zpos b0 -> Zpos (Pos.coq_lor a0 b0)
       | Zneg b0 -> Zneg (N.succ_pos (N.ldiff (Pos.pred_N b0) (Npos a0))))
    | Zneg a0 ->
      (match b with
       | Z0 -> a
       | Zpos b0 -> Zneg (N.succ_pos (N.ldiff (Pos.pred_N a0) (Npos b0)))
       | Zneg b0 ->
         Zneg (N.succ_pos (N.coq_land (Pos.pred_N a0) (Pos.pred_N b0))))

  (** val coq_land : z -> z -> z **)

  let coq_land a b =
    match a with
    | Z0 -> Z0
    | Zpos a0 ->
      (match b with
       | Z0 -> Z0
       | Zpos b0 -> of_N (Pos.coq_land a0 b0)
       | Zneg b0 -> of_N (N.ldiff (Npos a0) (Pos.pred_N b0)))
    | Zneg a0 ->
      (match b with
       | Z0 -> Z0
       | Zpos b0 -> of_N (N.ldiff (Npos b0) (Pos.pred_N a0))
       | Zneg b0 ->
         Zneg (N.succ_pos (N.coq_lor (Pos.pred_N a0) (Pos.pred_N b0))))

  (** val eq_dec : z -> z -> sumbool **)

  let eq_dec x y =
    match x with
    | Z0 -> (match y with
             | Z0 -> Left
             | _ -> Right)
    | Zpos p -> (match y with
                 | Zpos p0 -> Coq_Pos.eq_dec p p0
                 | _ -> Right)
    | Zneg p -> (match y with
                 | Zneg p0 -> Coq_Pos.eq_dec p p0
                 | _ -> Right)
 end

(** val z_lt_dec : z -> z -> sumbool **)

let z_lt_dec x y =
  match Z.compare x y with
  | Lt -> Left
  | _ -> Right

(** val z_gt_dec : z -> z -> sumbool **)

let z_gt_dec x y =
  match Z.compare x y with
  | Gt -> Left
  | _ -> Right

(** val not_dec : decision -> decision **)

let not_dec = function
| Left -> Right
| Right -> Left

(** val bool_decide : decision -> bool **)

let bool_decide = function
| Left -> True
| Right -> False

(** val from_option : ('a1 -> 'a2) -> 'a2 -> 'a1 option -> 'a2 **)

let from_option f y = function
| Some x -> f x
| None -> y

module Coq_Z =
 struct
  (** val eq_dec : (z, z) relDecision **)

  let eq_dec =
    Z.eq_dec

  (** val lt_dec : (z, z) relDecision **)

  let lt_dec =
    z_lt_dec

  (** val gt_dec : (z, z) relDecision **)

  let gt_dec =
    z_gt_dec
 end

(** val list_lookup : (nat, 'a1, 'a1 list) lookup **)

let rec list_lookup i = function
| Nil -> None
| Cons (x, l0) ->
  (match i with
   | O -> Some x
   | S i0 -> lookup0 list_lookup i0 l0)

(** val list_insert : (nat, 'a1, 'a1 list) insert **)

let rec list_insert i y = function
| Nil -> Nil
| Cons (x, l0) ->
  (match i with
   | O -> Cons (y, l0)
   | S i0 -> Cons (x, (insert0 list_insert i0 y l0)))

(** val replicate : nat -> 'a1 -> 'a1 list **)

let rec replicate n0 x =
  match n0 with
  | O -> Nil
  | S n1 -> Cons (x, (replicate n1 x))

(** val mcl_get : z list -> z -> z **)

let mcl_get l i =
  from_option (Obj.magic id) Z0 (lookup0 list_lookup (Z.to_nat i) l)

(** val mcl_set : z list -> z -> z -> z list **)

let mcl_set l i x =
  insert0 list_insert (Z.to_nat i) x l

(** val mcl_up_loop :
    z list -> z -> nat -> z list -> z -> (z list, z) prod **)

let rec mcl_up_loop w tmp n0 heap zz =
  match n0 with
  | O -> Pair (heap, zz)
  | S n1 ->
    (match bool_decide
             (decide_rel Coq_Z.lt_dec (mcl_get w tmp)
               (mcl_get w (mcl_get heap (Z.div zz (Zpos (XO XH)))))) with
     | True ->
       mcl_up_loop w tmp n1
         (mcl_set heap zz (mcl_get heap (Z.div zz (Zpos (XO XH)))))
         (Z.div zz (Zpos (XO XH)))
     | False -> Pair (heap, zz))

(** val mcl_upheap : z list -> z list -> z -> z list **)

let mcl_upheap heap w z0 =
  let tmp = mcl_get heap z0 in
  let Pair (heap', zz) = mcl_up_loop w tmp (Z.to_nat z0) heap z0 in
  mcl_set heap' zz tmp

(** val mcl_down_loop :
    z list -> z -> z -> nat -> z list -> z -> (z list, z) prod **)

let rec mcl_down_loop w nh tmp n0 heap zz =
  match n0 with
  | O -> Pair (heap, zz)
  | S n1 ->
    let yy = Z.mul zz (Zpos (XO XH)) in
    (match bool_decide (decide_rel Coq_Z.gt_dec yy nh) with
     | True -> Pair (heap, zz)
     | False ->
       let yy0 =
         match match bool_decide (decide_rel Coq_Z.lt_dec yy nh) with
               | True ->
                 bool_decide
                   (decide_rel Coq_Z.lt_dec
                     (mcl_get w (mcl_get heap (Z.add yy (Zpos XH))))
                     (mcl_get w (mcl_get heap yy)))
               | False -> False with
         | True -> Z.add yy (Zpos XH)
         | False -> yy
       in
       (match bool_decide
                (decide_rel Coq_Z.lt_dec (mcl_get w tmp)
                  (mcl_get w (mcl_get heap yy0))) with
        | True -> Pair (heap, zz)
        | False ->
          mcl_down_loop w nh tmp n1 (mcl_set heap zz (mcl_get heap yy0)) yy0))

(** val mcl_downheap : z list -> z list -> z -> z -> z list **)

let mcl_downheap heap w nh z0 =
  let tmp = mcl_get heap z0 in
  let Pair (heap', zz) = mcl_down_loop w nh tmp (Z.to_nat nh) heap z0 in
  mcl_set heap' zz tmp

type mcl_state = { ms_heap : z list; ms_weight : z list; ms_parent : 
                   z list; ms_nheap : z; ms_nnodes : z }

(** val mcl_start : nat -> z list -> mcl_state **)

let mcl_start a w =
  { ms_heap = (replicate (add a (S (S O))) Z0); ms_weight =
    (mcl_set w Z0 Z0); ms_parent =
    (replicate (add (mul a (S (S O))) (S (S O))) Z0); ms_nheap = Z0;
    ms_nnodes = (Z.of_nat a) }

(** val mcl_build_step : mcl_state -> z -> mcl_state **)

let mcl_build_step st i =
  let nh = Z.add st.ms_nheap (Zpos XH) in
  let heap = mcl_set st.ms_heap nh i in
  { ms_heap = (mcl_upheap heap st.ms_weight nh); ms_weight = st.ms_weight;
  ms_parent = st.ms_parent; ms_nheap = nh; ms_nnodes = st.ms_nnodes }

(** val mcl_build : nat -> mcl_state -> mcl_state **)

let rec mcl_build k st =
  match k with
  | O -> st
  | S k0 -> mcl_build_step (mcl_build k0 st) (Z.add (Z.of_nat k0) (Zpos XH))

(** val mcl_addweights : z -> z -> z **)

let mcl_addweights w1 w2 =
  Z.coq_lor
    (Z.add
      (Z.coq_land w1 (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XI (XI (XI (XI
        (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI
        (XI (XI XH)))))))))))))))))))))))))))))))))
      (Z.coq_land w2 (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XI (XI (XI (XI
        (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI (XI
        (XI (XI XH))))))))))))))))))))))))))))))))))
    (Z.add (Zpos XH)
      (Z.max (Z.coq_land w1 (Zpos (XI (XI (XI (XI (XI (XI (XI XH)))))))))
        (Z.coq_land w2 (Zpos (XI (XI (XI (XI (XI (XI (XI XH)))))))))))

(** val mcl_merge_step : mcl_state -> mcl_state **)

let mcl_merge_step st =
  let w = st.ms_weight in
  let heap = st.ms_heap in
  let nh = st.ms_nheap in
  let n1 = mcl_get heap (Zpos XH) in
  let heap0 = mcl_set heap (Zpos XH) (mcl_get heap nh) in
  let nh0 = Z.sub nh (Zpos XH) in
  let heap1 = mcl_downheap heap0 w nh0 (Zpos XH) in
  let n2 = mcl_get heap1 (Zpos XH) in
  let heap2 = mcl_set heap1 (Zpos XH) (mcl_get heap1 nh0) in
  let nh1 = Z.sub nh0 (Zpos XH) in
  let heap3 = mcl_downheap heap2 w nh1 (Zpos XH) in
  let nn = Z.add st.ms_nnodes (Zpos XH) in
  let parent = mcl_set (mcl_set st.ms_parent n1 nn) n2 nn in
  let w0 = mcl_set w nn (mcl_addweights (mcl_get w n1) (mcl_get w n2)) in
  let nh2 = Z.add nh1 (Zpos XH) in
  let heap4 = mcl_set heap3 nh2 nn in
  { ms_heap = (mcl_upheap heap4 w0 nh2); ms_weight = w0; ms_parent = parent;
  ms_nheap = nh2; ms_nnodes = nn }

(** val mcl_merge : nat -> mcl_state -> mcl_state **)

let rec mcl_merge n0 st =
  match n0 with
  | O -> st
  | S n1 ->
    (match bool_decide (decide_rel Coq_Z.gt_dec st.ms_nheap (Zpos XH)) with
     | True -> mcl_merge n1 (mcl_merge_step st)
     | False -> st)

(** val mcl_merge_loop : mcl_state -> mcl_state **)

let mcl_merge_loop st =
  mcl_merge (Z.to_nat st.ms_nheap) st

(** val mcl_walk : z list -> nat -> z -> z -> z **)

let rec mcl_walk parent n0 k j =
  match n0 with
  | O -> j
  | S n1 ->
    (match bool_decide
             (not_dec (decide_rel Coq_Z.eq_dec (mcl_get parent k) Z0)) with
     | True -> mcl_walk parent n1 (mcl_get parent k) (Z.add j (Zpos XH))
     | False -> j)

(** val mcl_len_step :
    z list -> z -> (z list, bool) prod -> z -> (z list, bool) prod **)

let mcl_len_step parent mx st i =
  let j = mcl_walk parent (length parent) i Z0 in
  Pair ((mcl_set (fst st) (Z.sub i (Zpos XH)) j),
  (match snd st with
   | True -> True
   | False -> bool_decide (decide_rel Coq_Z.gt_dec j mx)))

(** val mcl_lens :
    z list -> z -> nat -> (z list, bool) prod -> (z list, bool) prod **)

let rec mcl_lens parent mx k st =
  match k with
  | O -> st
  | S k0 ->
    mcl_len_step parent mx (mcl_lens parent mx k0 st)
      (Z.add (Z.of_nat k0) (Zpos XH))

(** val mcl_init_step : z list -> z list -> z -> z list **)

let mcl_init_step f w i =
  mcl_set w (Z.add i (Zpos XH))
    (Z.shiftl
      (match bool_decide (decide_rel Coq_Z.eq_dec (mcl_get f i) Z0) with
       | True -> Zpos XH
       | False -> mcl_get f i)
      (Zpos (XO (XO (XO XH)))))

(** val mcl_init : z list -> nat -> z list -> z list **)

let rec mcl_init f k w =
  match k with
  | O -> w
  | S k0 -> mcl_init_step f (mcl_init f k0 w) (Z.of_nat k0)

(** val mcl_round :
    nat -> z -> z list -> z list -> (mcl_state, (z list, bool) prod) prod **)

let mcl_round a mx w len =
  let st = mcl_merge_loop (mcl_build a (mcl_start a w)) in
  Pair (st, (mcl_lens st.ms_parent mx a (Pair (len, False))))

(** val mcl_scale_step : z list -> z -> z list **)

let mcl_scale_step w i =
  mcl_set w i
    (Z.shiftl
      (Z.add (Zpos XH)
        (Z.div (Z.shiftr (mcl_get w i) (Zpos (XO (XO (XO XH))))) (Zpos (XO
          XH))))
      (Zpos (XO (XO (XO XH)))))

(** val mcl_scale : nat -> z list -> z list **)

let rec mcl_scale k w =
  match k with
  | O -> w
  | S k0 -> mcl_scale_step (mcl_scale k0 w) (Z.add (Z.of_nat k0) (Zpos XH))

(** val mcl_loop : nat -> z -> nat -> z list -> z list -> z list **)

let rec mcl_loop a mx n0 w len =
  let Pair (st, p) = mcl_round a mx w len in
  let Pair (len', too_long) = p in
  (match n0 with
   | O -> len'
   | S n1 ->
     (match too_long with
      | True -> mcl_loop a mx n1 (mcl_scale a st.ms_weight) len'
      | False -> len'))

(** val mcl_rounds : nat **)

let mcl_rounds =
  S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S O)))))))))))))))))))))))))))))))

(** val make_code_lengths : z list -> z -> z list **)

let make_code_lengths f mx =
  let a = length f in
  mcl_loop a mx mcl_rounds
    (mcl_init f a (replicate (add (mul a (S (S O))) (S (S O))) Z0))
    (replicate a Z0)
