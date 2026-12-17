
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

(** val app : 'a1 list -> 'a1 list -> 'a1 list **)

let rec app l m =
  match l with
  | Nil -> m
  | Cons (a, l1) -> Cons (a, (app l1 m))

type comparison =
| Eq
| Lt
| Gt

(** val compOpp : comparison -> comparison **)

let compOpp = function
| Eq -> Eq
| Lt -> Gt
| Gt -> Lt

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

(** val map : ('a1 -> 'a2) -> 'a1 list -> 'a2 list **)

let rec map f = function
| Nil -> Nil
| Cons (a, l0) -> Cons ((f a), (map f l0))

(** val seq : nat -> nat -> nat list **)

let rec seq start = function
| O -> Nil
| S len0 -> Cons (start, (seq (S start) len0))

(** val nth : nat -> 'a1 list -> 'a1 -> 'a1 **)

let rec nth n0 l default =
  match n0 with
  | O -> (match l with
          | Nil -> default
          | Cons (x, _) -> x)
  | S m -> (match l with
            | Nil -> default
            | Cons (_, l') -> nth m l' default)

type decision = sumbool

type ('a, 'b) relDecision = 'a -> 'b -> decision

(** val decide_rel : ('a1, 'a2) relDecision -> 'a1 -> 'a2 -> decision **)

let decide_rel relDecision0 =
  relDecision0

type ('k, 'a, 'm) lookup = 'k -> 'm -> 'a option

(** val lookup0 : ('a1, 'a2, 'a3) lookup -> 'a1 -> 'a3 -> 'a2 option **)

let lookup0 lookup1 =
  lookup1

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

  (** val coq_lxor : positive -> positive -> n **)

  let rec coq_lxor p q =
    match p with
    | XI p0 ->
      (match q with
       | XI q0 -> coq_Ndouble (coq_lxor p0 q0)
       | XO q0 -> coq_Nsucc_double (coq_lxor p0 q0)
       | XH -> Npos (XO p0))
    | XO p0 ->
      (match q with
       | XI q0 -> coq_Nsucc_double (coq_lxor p0 q0)
       | XO q0 -> coq_Ndouble (coq_lxor p0 q0)
       | XH -> Npos (XI p0))
    | XH ->
      (match q with
       | XI q0 -> Npos (XO q0)
       | XO q0 -> Npos (XI q0)
       | XH -> N0)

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
  (** val iter : ('a1 -> 'a1) -> 'a1 -> positive -> 'a1 **)

  let rec iter f x = function
  | XI n' -> f (iter f (iter f x n') n')
  | XO n' -> iter f (iter f x n') n'
  | XH -> f x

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

  (** val ldiff : n -> n -> n **)

  let ldiff n0 m =
    match n0 with
    | N0 -> N0
    | Npos p -> (match m with
                 | N0 -> n0
                 | Npos q -> Pos.ldiff p q)

  (** val coq_lxor : n -> n -> n **)

  let coq_lxor n0 m =
    match n0 with
    | N0 -> m
    | Npos p -> (match m with
                 | N0 -> n0
                 | Npos q -> Pos.coq_lxor p q)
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

  (** val pow_pos : z -> positive -> z **)

  let pow_pos z0 =
    Pos.iter (mul z0) (Zpos XH)

  (** val pow : z -> z -> z **)

  let pow x = function
  | Z0 -> Zpos XH
  | Zpos p -> pow_pos x p
  | Zneg _ -> Z0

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

  (** val min : z -> z -> z **)

  let min n0 m =
    match compare n0 m with
    | Gt -> m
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

  (** val modulo : z -> z -> z **)

  let modulo a b =
    let Pair (_, r) = div_eucl a b in r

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

  (** val coq_lxor : z -> z -> z **)

  let coq_lxor a b =
    match a with
    | Z0 -> b
    | Zpos a0 ->
      (match b with
       | Z0 -> a
       | Zpos b0 -> of_N (Pos.coq_lxor a0 b0)
       | Zneg b0 -> Zneg (N.succ_pos (N.coq_lxor (Npos a0) (Pos.pred_N b0))))
    | Zneg a0 ->
      (match b with
       | Z0 -> a
       | Zpos b0 -> Zneg (N.succ_pos (N.coq_lxor (Pos.pred_N a0) (Npos b0)))
       | Zneg b0 -> of_N (N.coq_lxor (Pos.pred_N a0) (Pos.pred_N b0)))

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

module Coq_Z =
 struct
  (** val eq_dec : (z, z) relDecision **)

  let eq_dec =
    Z.eq_dec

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

(** val replicate : nat -> 'a1 -> 'a1 list **)

let rec replicate n0 x =
  match n0 with
  | O -> Nil
  | S n1 -> Cons (x, (replicate n1 x))

(** val crc_poly : z **)

let crc_poly =
  Zpos (XI (XI (XI (XO (XI (XI (XO (XI (XI (XO (XI (XI (XI (XO (XO (XO (XI
    (XO (XO (XO (XO (XO (XI (XI (XO (XO XH))))))))))))))))))))))))))

(** val crc_entry_step : z -> z **)

let crc_entry_step c =
  match bool_decide
          (not_dec
            (decide_rel Coq_Z.eq_dec
              (Z.coq_land c (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO
                (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO (XO
                (XO (XO (XO (XO (XO XH)))))))))))))))))))))))))))))))))
              Z0)) with
  | True ->
    Z.coq_lxor
      (Z.modulo (Z.shiftl c (Zpos XH))
        (Z.pow (Zpos (XO XH)) (Zpos (XO (XO (XO (XO (XO XH))))))))
      crc_poly
  | False ->
    Z.modulo (Z.shiftl c (Zpos XH))
      (Z.pow (Zpos (XO XH)) (Zpos (XO (XO (XO (XO (XO XH)))))))

(** val crc_entry_loop : nat -> z -> z **)

let rec crc_entry_loop k c =
  match k with
  | O -> c
  | S k0 -> crc_entry_step (crc_entry_loop k0 c)

(** val crc_entry : z -> z **)

let crc_entry i =
  crc_entry_loop (S (S (S (S (S (S (S (S O))))))))
    (Z.modulo (Z.shiftl i (Zpos (XO (XO (XO (XI XH))))))
      (Z.pow (Zpos (XO XH)) (Zpos (XO (XO (XO (XO (XO XH))))))))

(** val crc_table : z list **)

let crc_table =
  map (fun i -> crc_entry (Z.of_nat i))
    (seq O (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
      O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val crc_get : z list -> nat -> z **)

let crc_get l i =
  match lookup0 list_lookup i l with
  | Some x -> x
  | None -> Z0

(** val crc_update_byte : z -> z -> z **)

let crc_update_byte c b =
  Z.coq_lxor
    (Z.modulo (Z.shiftl c (Zpos (XO (XO (XO XH)))))
      (Z.pow (Zpos (XO XH)) (Zpos (XO (XO (XO (XO (XO XH))))))))
    (crc_get crc_table
      (Z.to_nat
        (Z.coq_land (Z.coq_lxor (Z.shiftr c (Zpos (XO (XO (XO (XI XH)))))) b)
          (Zpos (XI (XI (XI (XI (XI (XI (XI XH)))))))))))

(** val apb_crc_loop : z -> nat -> z -> z **)

let rec apb_crc_loop ch k crc =
  match k with
  | O -> crc
  | S k0 -> crc_update_byte (apb_crc_loop ch k0 crc) ch

(** val out_to_nat : z -> nat **)

let out_to_nat = function
| Zpos p -> Coq_Pos.iter (fun x -> S x) O p
| _ -> O

(** val out_get : z list -> z -> z **)

let out_get l i =
  nth (out_to_nat i) l Z0

(** val out_nat_sub : z -> z -> z **)

let out_nat_sub a b =
  Z.max Z0 (Z.sub a b)

(** val rand_nums : z list **)

let rand_nums =
  Cons ((Zpos (XI (XI (XO (XI (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos
    (XO (XO (XO (XO (XI (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI
    (XI (XI (XI (XI XH))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI (XI (XI
    XH))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XI XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XI (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XI (XO (XI (XI (XI XH)))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XO
    (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XO (XI (XI
    (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XO (XI XH)))))))),
    (Cons ((Zpos (XO (XI (XI (XO (XO (XO (XI (XI XH))))))))), (Cons ((Zpos
    (XI (XI (XI (XI (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI
    (XO (XI (XO (XI (XI (XI XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI
    (XI (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XI
    XH)))))))), (Cons ((Zpos (XI (XO (XI (XO (XI (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XO (XI XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XI (XI (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XI (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI
    (XI (XO (XO (XI (XO XH))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XO (XI
    (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO XH))))))), (Cons
    ((Zpos (XO (XI (XI (XI (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XI (XI (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO
    (XI (XI (XO (XI (XI XH))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XI (XO
    (XI XH))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XI (XO (XI
    XH))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XO (XO (XO XH))))))))),
    (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XI (XI XH))))))))), (Cons ((Zpos
    (XI (XI (XO (XO (XO (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI
    (XO (XO (XI (XO (XI XH)))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XO (XO
    (XI XH))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XO (XI XH)))))), (Cons ((Zpos (XO (XI (XI (XI
    (XO (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XO
    (XI (XI XH))))))))), (Cons ((Zpos (XI (XI (XO (XI (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XO (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XO (XO (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO
    (XO (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XI
    (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XI (XI
    (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XO (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XI (XI (XO (XO (XO XH))))))))), (Cons ((Zpos
    (XO (XI (XO (XO (XO (XI (XI (XI XH))))))))), (Cons ((Zpos (XI (XO (XO (XO
    (XO (XO (XO XH)))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XO (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XI (XO (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XO (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XI (XO (XI (XI XH)))))))), (Cons ((Zpos (XI (XI (XO
    (XI (XI XH)))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XI (XI (XO
    XH))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XI (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XI (XI (XO (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI
    (XO (XO (XI (XO (XI XH))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XI (XO
    XH)))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XO (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XO (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XI (XO (XI (XI (XO (XI (XO XH)))))))))), (Cons
    ((Zpos (XI (XO (XO (XI (XO (XI (XO (XI XH))))))))), (Cons ((Zpos (XO (XI
    (XI (XI (XO (XI (XO XH)))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XO (XO
    (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO XH))))))),
    (Cons ((Zpos (XO (XI (XO (XI (XI (XI XH))))))), (Cons ((Zpos (XI (XI (XI
    (XI (XO (XO (XI (XO XH))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XO (XO
    (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XO (XI
    XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XI (XO (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XI (XI XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XI (XI (XI (XO (XI XH))))))))), (Cons ((Zpos (XI (XI
    (XO (XO (XO (XO (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI
    (XO (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI
    (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XI (XO (XI
    (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XI (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XI (XO (XI XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XI (XI (XI (XI XH))))))))), (Cons ((Zpos (XO (XI
    (XO (XO (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO
    (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XO
    (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI (XO (XO
    (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XO (XI XH)))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XO (XI (XO XH)))))))), (Cons ((Zpos (XI (XI
    (XO (XO (XI (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI
    (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XO
    (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XO (XO (XO
    (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XI
    XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XO (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XO (XO (XI (XI (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XI (XI (XI (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XO (XI (XO (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XI
    (XO (XI XH)))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XO (XO (XI
    XH))))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XO (XO (XI (XI (XO (XI XH)))))))))), (Cons
    ((Zpos (XO (XO (XO (XI (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XI (XI (XO (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI
    (XI (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XO (XI
    (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XO (XO (XI
    XH))))))))), (Cons ((Zpos (XI (XI (XO (XI (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XO (XO (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XI (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XI (XO (XI (XO
    (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XI
    (XI XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XO (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XO (XO (XO XH))))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XO (XI XH))))))), (Cons ((Zpos (XI (XO (XO
    (XI (XO (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO
    (XI (XO XH)))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XI (XI (XO
    XH))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XI (XO (XI (XO (XI (XO XH))))))))), (Cons ((Zpos
    (XI (XO (XI (XO (XI (XO (XO (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI
    (XI (XO (XO (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO
    (XO (XI (XI XH)))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XO (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XO XH)))))))), (Cons ((Zpos (XI (XI
    (XI (XO (XO (XO (XO (XO XH))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XO
    (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XO (XO (XO
    (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XI (XO (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI (XI XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XI (XO (XI (XI XH))))))))), (Cons ((Zpos (XO (XO
    (XI (XO (XO (XO XH))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XO (XO (XO
    (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XO XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XI
    (XI (XO (XO (XI (XO (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XI
    (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XO
    (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XO (XI XH)))))))),
    (Cons ((Zpos (XO (XO (XO (XI (XI (XI (XO XH)))))))), (Cons ((Zpos (XI (XI
    (XI (XI (XO (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI
    (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XO
    (XO (XI XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XI (XI (XO
    XH))))))))), (Cons ((Zpos (XI (XO (XI (XI (XO (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XO (XI (XO (XI (XO (XO (XI XH))))))))), (Cons ((Zpos
    (XO (XI (XI (XO (XI (XI (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI
    (XI (XO (XO (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO
    (XI (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XO (XO
    (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XO XH))))))),
    (Cons ((Zpos (XO (XI (XO (XI (XO (XI (XI (XO (XO XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XI (XO (XO (XO XH))))))))), (Cons ((Zpos (XO (XO
    (XI (XI (XO (XO (XI XH)))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XO (XO
    (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XO (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XO (XO (XO (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XO (XI (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI
    (XI (XO (XO XH))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI XH))))))), (Cons
    ((Zpos (XI (XO (XO (XI (XI (XO (XO (XI XH))))))))), (Cons ((Zpos (XI (XO
    (XO (XI (XO (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI
    (XO (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XO
    (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XO (XI (XO (XI
    (XI XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XO (XI (XI (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XI (XO (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XO (XO XH))))))))), (Cons ((Zpos
    (XI (XO (XO (XO (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XI (XI (XO (XI
    (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI
    (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI XH))))))),
    (Cons ((Zpos (XI (XO (XO (XO (XI (XO (XO (XO (XI XH)))))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XI (XI (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO
    (XO (XO (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI
    (XO (XI (XO XH))))))))), (Cons ((Zpos (XI (XI (XO (XI (XO (XO (XO
    XH)))))))), (Cons ((Zpos (XI (XO (XI (XI (XI (XO XH))))))), (Cons ((Zpos
    (XO (XI (XO (XO (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XI (XI (XO (XO
    (XO (XI XH))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XO (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XO (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XO (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XO (XO (XI (XO (XO (XO XH))))))))), (Cons ((Zpos (XO (XO
    (XI (XO (XO (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI
    (XI (XI (XO XH)))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XO XH))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XI (XO (XO XH)))))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XI (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XI (XO (XO (XI (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XI (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI
    (XO (XO (XO XH))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XO XH))))))), (Cons
    ((Zpos (XI (XI (XI (XI (XI (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XO (XI (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XO (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XI
    (XI XH))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XO (XO XH)))))))))), (Cons
    ((Zpos (XO (XI (XO (XI (XO (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XI (XI (XO (XI (XO (XO XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XI
    (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XO
    XH))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XI (XO XH))))))))),
    (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XO XH)))))))), (Cons ((Zpos (XO (XO
    (XO (XO (XO (XO (XO XH)))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XI
    XH)))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XO (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XI (XI (XO (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO
    (XO (XI (XO (XO (XO XH))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XI (XI
    (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XI (XI (XO (XO XH))))))), (Cons ((Zpos (XO (XO (XO
    (XO (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI
    XH))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XO (XI (XO (XI XH)))))))))),
    (Cons ((Zpos (XO (XO (XI (XI (XI (XI (XO (XI (XI XH)))))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XI (XI
    (XO (XI (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO
    (XO (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XI
    XH))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XI (XI (XI (XO XH)))))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XI (XO (XI (XO (XO XH)))))))))), (Cons
    ((Zpos (XI (XO (XI (XI (XI (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XO (XI (XO (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XI (XI (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI
    (XI XH))))))), (Cons ((Zpos (XO (XI (XI (XO (XO (XO (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XI (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XI (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO
    (XI (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XO
    (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XI (XO (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XO (XI (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI
    (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI (XI
    (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI XH)))))), (Cons
    ((Zpos (XO (XO (XO (XI (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XI (XO (XI (XI (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO
    (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI
    (XI (XO XH)))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XO (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XO XH))))))), (Cons
    ((Zpos (XO (XO (XO (XI (XI (XO (XI (XO XH))))))))), (Cons ((Zpos (XI (XO
    (XI (XO (XO (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI
    (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XI
    (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XI (XI (XI
    XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XO (XI (XO XH))))))))),
    (Cons ((Zpos (XI (XO (XO (XI (XI (XI (XI XH)))))))), (Cons ((Zpos (XI (XI
    (XO (XO (XO (XO (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO
    (XO (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XI
    (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XI (XO (XO (XI
    (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XI (XO (XI (XI (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI XH))))))), (Cons
    ((Zpos (XO (XI (XI (XI (XO (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XI (XO (XO (XI (XI XH))))))))), (Cons ((Zpos (XI (XO (XI (XI (XI
    (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XI (XI
    XH)))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XI (XO (XO (XO (XI (XO (XI XH)))))))))), (Cons
    ((Zpos (XI (XO (XO (XI (XO (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XO (XI (XI (XO (XO (XO (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI
    (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XI
    XH)))))))), (Cons ((Zpos (XO (XI (XI (XO (XO (XI XH))))))), (Cons ((Zpos
    (XO (XI (XI (XI (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI
    (XO (XI (XO (XO (XI (XI XH))))))))), (Cons ((Zpos (XI (XI (XO (XO (XI
    XH)))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XI (XO XH)))))))))),
    (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XI (XI (XO XH)))))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XO (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XI (XI (XI (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XI (XO (XI (XI (XI XH))))))))), (Cons ((Zpos (XI (XI (XO (XO (XI (XO (XO
    (XI XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XI (XO (XO (XI
    XH))))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XO (XI (XO XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XI (XI (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XO (XI (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI
    (XI (XI (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI
    (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XI (XI
    (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XO (XO (XO (XI (XI (XI (XI (XI (XO XH)))))))))), (Cons
    ((Zpos (XI (XI (XI (XI (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XI
    (XI (XI (XO (XI (XI (XI (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI
    (XI (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI
    (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XO (XI
    (XO XH))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XO (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XI (XO (XI XH)))))))))), (Cons
    ((Zpos (XI (XI (XI (XO (XO (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI
    (XI (XO (XO (XI (XI (XI XH)))))))), (Cons ((Zpos (XO (XO (XO (XI (XI (XI
    (XO (XI XH))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XO (XI XH)))))))), (Cons
    ((Zpos (XO (XO (XI (XI (XI (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI
    (XO (XI (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI
    (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XI (XI XH)))))),
    (Cons ((Zpos (XO (XO (XI (XI (XO (XO (XI XH)))))))), (Cons ((Zpos (XO (XO
    (XI (XI (XI (XI (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO (XO
    (XO (XO (XI (XI (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO
    (XO XH)))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XO (XO (XO (XO (XI (XI XH))))))))), (Cons ((Zpos
    (XI (XO (XI (XI (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI
    (XO (XO (XO (XO (XI XH)))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XO
    (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XO (XO XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XI (XI XH)))))), (Cons ((Zpos (XI (XI (XI (XO
    (XI (XO XH))))))), (Cons ((Zpos (XO (XO (XO (XI (XI (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XI (XO (XI (XI (XO (XI (XO XH)))))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XI (XO (XI (XO XH))))))))), (Cons ((Zpos (XO (XI
    (XI (XI (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO
    (XO (XO (XO XH)))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI XH))))))),
    (Cons ((Zpos (XI (XI (XO (XI (XI (XI (XO (XO (XO XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XI (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XI (XI
    (XI (XO (XI (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO
    (XI (XO (XI XH)))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO
    XH)))))))), (Cons ((Zpos (XI (XI (XO (XO (XO (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XO (XO XH))))))))),
    (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XI (XO XH))))))))), (Cons ((Zpos
    (XI (XI (XI (XO (XI (XO (XI (XO XH))))))))), (Cons ((Zpos (XI (XO (XO (XO
    (XO (XI XH))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XI
    XH))))))))), (Cons ((Zpos (XI (XI (XI (XI (XO (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XI (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XO (XO XH))))))))), (Cons ((Zpos
    (XI (XI (XI (XO (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI
    (XI (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XI
    (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI (XO (XI
    (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XO (XO XH)))))))),
    (Cons ((Zpos (XO (XI (XI (XI (XO (XO (XI XH)))))))), (Cons ((Zpos (XI (XO
    (XO (XI (XO (XO XH))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XO (XO (XO
    XH))))))))), (Cons ((Zpos (XO (XO (XI (XO (XI (XO (XI (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XO (XO (XO (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XO (XI XH))))))))), (Cons ((Zpos
    (XI (XO (XO (XO (XI (XI (XO (XO XH))))))))), (Cons ((Zpos (XO (XI (XO (XI
    (XO (XI (XO XH)))))))), (Cons ((Zpos (XO (XI (XO (XO (XO (XO (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI (XI (XO XH))))))))),
    (Cons ((Zpos (XO (XO (XI (XO (XI (XI (XO (XI (XO XH)))))))))), (Cons
    ((Zpos (XI (XO (XI (XI (XI (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XO (XI (XO XH))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XI
    (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XI (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XI (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XI (XI XH)))))))), (Cons
    ((Zpos (XI (XO (XO (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XI
    (XO (XI (XO (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO
    (XO (XI (XO (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XI (XI
    (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XI (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XO (XO XH)))))))), (Cons
    ((Zpos (XO (XI (XI (XO (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XO (XO (XI (XO (XO XH))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI
    (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XO (XO (XI (XO
    (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XI (XO
    XH))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XI XH)))))))), (Cons
    ((Zpos (XO (XO (XI (XI (XI (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XO (XI (XO (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO
    (XI (XI (XO (XO (XO XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XI (XI (XO
    (XO (XO XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XO (XI (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XO (XO (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XO XH))))))), (Cons
    ((Zpos (XO (XO (XO (XO (XO (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI
    (XI (XI (XI (XI (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO
    (XO (XO (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO
    (XO (XO (XO XH))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XO (XO (XO (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XO (XI (XI XH))))))))),
    (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XO (XO XH))))))))), (Cons ((Zpos
    (XI (XO (XO (XO (XI (XO (XI (XI XH))))))))), (Cons ((Zpos (XO (XI (XI (XO
    (XI (XI (XI (XI XH))))))))), (Cons ((Zpos (XO (XO (XO (XI (XI XH)))))),
    (Cons ((Zpos (XI (XO (XI (XO (XI (XO (XO (XI (XO XH)))))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XI (XI (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XO (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI
    (XI (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI
    (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XI
    (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XI (XI
    XH)))))))))), (Cons ((Zpos (XO (XI (XI (XO (XI (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XI (XI (XI (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XO (XO (XO (XI XH)))))))), (Cons
    ((Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XO
    (XI (XI (XO (XO (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XO (XO (XO
    (XO (XO (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO
    (XI (XO (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI (XO (XI (XI (XI (XI
    (XO XH))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XO (XO (XO
    XH))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI (XO (XI XH)))))))), (Cons
    ((Zpos (XI (XI (XO (XO (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO
    (XO (XO (XI (XI (XO (XO (XO (XI XH)))))))))), (Cons ((Zpos (XI (XO (XO
    (XO (XO (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI (XI (XI
    XH)))))), (Cons ((Zpos (XO (XO (XO (XO (XI (XI (XO (XI (XO XH)))))))))),
    (Cons ((Zpos (XI (XO (XO (XI (XI (XO (XO (XO (XI XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XO (XI (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XO
    (XO (XI (XO (XO (XI XH))))))))), (Cons ((Zpos (XO (XI (XO (XI (XO (XI
    XH))))))), (Cons ((Zpos (XO (XI (XI (XI (XO (XI (XI (XO XH))))))))),
    (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XI (XI XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XO (XI (XO (XI (XI (XI (XO XH))))))))), (Cons ((Zpos (XI (XI (XI (XO (XI
    (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XO (XI
    (XI XH))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XI (XO (XI
    XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XI (XO (XO (XI (XO (XI XH)))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XO (XO (XO (XI XH))))))))), (Cons ((Zpos (XO (XI
    (XI (XO (XO (XI (XO (XO (XO XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO
    (XI (XO (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XI (XI (XO (XO (XO
    (XO XH)))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XO (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XO (XO (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XI (XO (XI (XI (XI (XI (XO (XO
    XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XO (XO (XI XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XO (XO (XO (XI (XI (XO XH)))))))))), (Cons
    ((Zpos (XO (XO (XI (XO (XO (XI XH))))))), (Cons ((Zpos (XO (XI (XO (XO
    (XI (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI
    (XO (XI (XI XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XO
    XH)))))))), (Cons ((Zpos (XO (XO (XO (XI (XI (XI (XI (XI XH))))))))),
    (Cons ((Zpos (XO (XO (XO (XI (XI (XO (XO (XI (XI XH)))))))))), (Cons
    ((Zpos (XO (XO (XO (XO (XI (XI (XO XH)))))))), (Cons ((Zpos (XI (XO (XO
    (XO (XO (XO (XI XH)))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XI (XI
    (XO XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XI (XO (XI (XO (XI
    XH)))))))))), (Cons ((Zpos (XI (XO (XO (XI (XO (XO (XO (XO XH))))))))),
    (Cons ((Zpos (XI (XI (XO (XI (XO (XO (XI XH)))))))), (Cons ((Zpos (XO (XI
    (XO (XO (XI XH)))))), (Cons ((Zpos (XO (XO (XI (XI (XI (XO (XO (XI (XO
    XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI (XO (XI XH))))))), (Cons
    ((Zpos (XI (XO (XI (XO (XO (XO (XO (XI (XO XH)))))))))), (Cons ((Zpos (XO
    (XI (XI (XI (XI (XO (XI (XI (XI XH)))))))))), (Cons ((Zpos (XO (XI (XO
    (XO (XI (XI (XI (XO (XO XH)))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO
    (XO (XI XH)))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XI (XI
    XH))))))))), (Cons ((Zpos (XI (XO (XI (XO (XO (XI (XI (XO XH))))))))),
    (Cons ((Zpos (XO (XI (XI (XO (XO (XI (XI (XO XH))))))))), (Cons ((Zpos
    (XO (XI (XO (XO (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XO (XI
    (XO (XI (XI (XO (XI (XO (XI XH)))))))))), (Cons ((Zpos (XO (XO (XI (XI
    (XO (XI (XI (XO XH))))))))), (Cons ((Zpos (XO (XO (XO (XI (XO (XI (XO (XI
    (XI XH)))))))))), (Cons ((Zpos (XO (XI (XI (XI (XI (XI (XI (XO (XO
    XH)))))))))),
    Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

type rand_state = { rand_n_to_go : z; rand_t_pos : z }

(** val rand_next : rand_state -> (bool, rand_state) prod **)

let rand_next s =
  let s0 =
    match bool_decide (decide_rel Coq_Z.eq_dec s.rand_n_to_go Z0) with
    | True ->
      { rand_n_to_go = (out_get rand_nums s.rand_t_pos); rand_t_pos =
        (match bool_decide
                 (decide_rel Coq_Z.eq_dec (Z.add s.rand_t_pos (Zpos XH))
                   (Zpos (XO (XO (XO (XO (XO (XO (XO (XO (XO XH))))))))))) with
         | True -> Z0
         | False -> Z.add s.rand_t_pos (Zpos XH)) }
    | False -> s
  in
  let s1 = { rand_n_to_go = (out_nat_sub s0.rand_n_to_go (Zpos XH));
    rand_t_pos = s0.rand_t_pos }
  in
  Pair ((bool_decide (decide_rel Coq_Z.eq_dec s1.rand_n_to_go (Zpos XH))), s1)

type walk = { walk_t_pos : z; walk_used : z; walk_rand : rand_state }

(** val walk_next : z list -> bool -> walk -> (z, walk) prod **)

let walk_next tt randomised w =
  let e = out_get tt w.walk_t_pos in
  let k = Z.coq_land e (Zpos (XI (XI (XI (XI (XI (XI (XI XH)))))))) in
  let t_pos = Z.shiftr e (Zpos (XO (XO (XO XH)))) in
  (match randomised with
   | True ->
     let Pair (flip, rand) = rand_next w.walk_rand in
     Pair ((match flip with
            | True -> Z.coq_lxor k (Zpos XH)
            | False -> k),
     { walk_t_pos = t_pos; walk_used = (Z.add w.walk_used (Zpos XH));
     walk_rand = rand })
   | False ->
     Pair (k, { walk_t_pos = t_pos; walk_used =
       (Z.add w.walk_used (Zpos XH)); walk_rand = w.walk_rand }))

(** val emit : z list -> z -> z -> nat -> (z list, z) prod **)

let emit out crc ch n0 =
  Pair ((app out (replicate n0 ch)), (apb_crc_loop ch n0 crc))

type out_state = { out_tt : z list; out_randomised : bool; out_nblock : 
                   z; out_walk : walk; out_k0 : z; out_state_out_len : 
                   z; out_state_out_ch : z; out_crc : z; out_stored_crc : 
                   z }

type out_result = { res_state : out_state; res_bytes : z list; res_avail : 
                    z; res_corrupt : bool }

type out_regs = { reg_len : z; reg_ch : z; reg_k0 : z; reg_walk : walk;
                  reg_crc : z; reg_avail : z; reg_out : z list }

(** val regs_with_len : out_regs -> z -> out_regs **)

let regs_with_len r len =
  { reg_len = len; reg_ch = r.reg_ch; reg_k0 = r.reg_k0; reg_walk =
    r.reg_walk; reg_crc = r.reg_crc; reg_avail = r.reg_avail; reg_out =
    r.reg_out }

(** val regs_with_ch : out_regs -> z -> out_regs **)

let regs_with_ch r ch =
  { reg_len = r.reg_len; reg_ch = ch; reg_k0 = r.reg_k0; reg_walk =
    r.reg_walk; reg_crc = r.reg_crc; reg_avail = r.reg_avail; reg_out =
    r.reg_out }

(** val regs_with_k0 : out_regs -> z -> out_regs **)

let regs_with_k0 r k0 =
  { reg_len = r.reg_len; reg_ch = r.reg_ch; reg_k0 = k0; reg_walk =
    r.reg_walk; reg_crc = r.reg_crc; reg_avail = r.reg_avail; reg_out =
    r.reg_out }

(** val regs_with_walk : out_regs -> walk -> out_regs **)

let regs_with_walk r w =
  { reg_len = r.reg_len; reg_ch = r.reg_ch; reg_k0 = r.reg_k0; reg_walk = w;
    reg_crc = r.reg_crc; reg_avail = r.reg_avail; reg_out = r.reg_out }

(** val regs_write : out_regs -> z -> out_regs **)

let regs_write r n0 =
  let Pair (out, crc) = emit r.reg_out r.reg_crc r.reg_ch (out_to_nat n0) in
  { reg_len = (out_nat_sub r.reg_len n0); reg_ch = r.reg_ch; reg_k0 =
  r.reg_k0; reg_walk = r.reg_walk; reg_crc = crc; reg_avail =
  (out_nat_sub r.reg_avail n0); reg_out = out }

(** val small_loop :
    z list -> bool -> z -> nat -> out_regs -> (out_regs, bool) prod **)

let rec small_loop tt rnd nb fuel r =
  match fuel with
  | O -> Pair (r, False)
  | S fuel0 ->
    let r0 = regs_write r (Z.min r.reg_len r.reg_avail) in
    (match bool_decide (decide_rel Coq_Z.eq_dec r0.reg_avail Z0) with
     | True -> Pair (r0, False)
     | False ->
       (match bool_decide
                (decide_rel Coq_Z.eq_dec r0.reg_walk.walk_used
                  (Z.add nb (Zpos XH))) with
        | True -> Pair (r0, False)
        | False ->
          (match bool_decide
                   (decide_rel Coq_Z.gt_dec r0.reg_walk.walk_used
                     (Z.add nb (Zpos XH))) with
           | True -> Pair (r0, True)
           | False ->
             let r1 = regs_with_ch (regs_with_len r0 (Zpos XH)) r0.reg_k0 in
             let Pair (k1, w) = walk_next tt rnd r1.reg_walk in
             let r2 = regs_with_walk r1 w in
             (match bool_decide
                      (decide_rel Coq_Z.eq_dec w.walk_used
                        (Z.add nb (Zpos XH))) with
              | True -> small_loop tt rnd nb fuel0 r2
              | False ->
                (match bool_decide
                         (not_dec (decide_rel Coq_Z.eq_dec k1 r2.reg_k0)) with
                 | True -> small_loop tt rnd nb fuel0 (regs_with_k0 r2 k1)
                 | False ->
                   let r3 = regs_with_len r2 (Zpos (XO XH)) in
                   let Pair (k2, w0) = walk_next tt rnd r3.reg_walk in
                   let r4 = regs_with_walk r3 w0 in
                   (match bool_decide
                            (decide_rel Coq_Z.eq_dec w0.walk_used
                              (Z.add nb (Zpos XH))) with
                    | True -> small_loop tt rnd nb fuel0 r4
                    | False ->
                      (match bool_decide
                               (not_dec
                                 (decide_rel Coq_Z.eq_dec k2 r4.reg_k0)) with
                       | True ->
                         small_loop tt rnd nb fuel0 (regs_with_k0 r4 k2)
                       | False ->
                         let r5 = regs_with_len r4 (Zpos (XI XH)) in
                         let Pair (k3, w1) = walk_next tt rnd r5.reg_walk in
                         let r6 = regs_with_walk r5 w1 in
                         (match bool_decide
                                  (decide_rel Coq_Z.eq_dec w1.walk_used
                                    (Z.add nb (Zpos XH))) with
                          | True -> small_loop tt rnd nb fuel0 r6
                          | False ->
                            (match bool_decide
                                     (not_dec
                                       (decide_rel Coq_Z.eq_dec k3 r6.reg_k0)) with
                             | True ->
                               small_loop tt rnd nb fuel0 (regs_with_k0 r6 k3)
                             | False ->
                               let Pair (k4, w2) =
                                 walk_next tt rnd r6.reg_walk
                               in
                               let Pair (k0, w3) = walk_next tt rnd w2 in
                               small_loop tt rnd nb fuel0 { reg_len =
                                 (Z.add k4 (Zpos (XO (XO XH)))); reg_ch =
                                 r6.reg_ch; reg_k0 = k0; reg_walk = w3;
                                 reg_crc = r6.reg_crc; reg_avail =
                                 r6.reg_avail; reg_out = r6.reg_out })))))))))

type out_entry =
| EntryTop
| EntryOneLeft
| EntryNewRun

(** val fast_loop :
    z list -> z -> nat -> out_entry -> out_regs -> (out_regs, bool) prod **)

let rec fast_loop tt nb fuel e r =
  match fuel with
  | O -> Pair (r, False)
  | S fuel0 ->
    (match e with
     | EntryTop ->
       (match bool_decide (decide_rel Coq_Z.gt_dec r.reg_len Z0) with
        | True ->
          let r0 =
            regs_write r (Z.min (out_nat_sub r.reg_len (Zpos XH)) r.reg_avail)
          in
          (match bool_decide (decide_rel Coq_Z.eq_dec r0.reg_avail Z0) with
           | True -> Pair (r0, False)
           | False -> fast_loop tt nb fuel0 EntryOneLeft r0)
        | False -> fast_loop tt nb fuel0 EntryNewRun r)
     | EntryOneLeft ->
       (match bool_decide (decide_rel Coq_Z.eq_dec r.reg_avail Z0) with
        | True -> Pair ((regs_with_len r (Zpos XH)), False)
        | False ->
          let Pair (out, crc) = emit r.reg_out r.reg_crc r.reg_ch (S O) in
          fast_loop tt nb fuel0 EntryNewRun { reg_len = r.reg_len; reg_ch =
            r.reg_ch; reg_k0 = r.reg_k0; reg_walk = r.reg_walk; reg_crc =
            crc; reg_avail = (out_nat_sub r.reg_avail (Zpos XH)); reg_out =
            out })
     | EntryNewRun ->
       (match bool_decide
                (decide_rel Coq_Z.gt_dec r.reg_walk.walk_used
                  (Z.add nb (Zpos XH))) with
        | True -> Pair (r, True)
        | False ->
          (match bool_decide
                   (decide_rel Coq_Z.eq_dec r.reg_walk.walk_used
                     (Z.add nb (Zpos XH))) with
           | True -> Pair ((regs_with_len r Z0), False)
           | False ->
             let r0 = regs_with_ch r r.reg_k0 in
             let Pair (k1, w) = walk_next tt False r0.reg_walk in
             let r1 = regs_with_walk r0 w in
             (match bool_decide
                      (not_dec (decide_rel Coq_Z.eq_dec k1 r1.reg_k0)) with
              | True ->
                fast_loop tt nb fuel0 EntryOneLeft (regs_with_k0 r1 k1)
              | False ->
                (match bool_decide
                         (decide_rel Coq_Z.eq_dec w.walk_used
                           (Z.add nb (Zpos XH))) with
                 | True -> fast_loop tt nb fuel0 EntryOneLeft r1
                 | False ->
                   let r2 = regs_with_len r1 (Zpos (XO XH)) in
                   let Pair (k2, w0) = walk_next tt False r2.reg_walk in
                   let r3 = regs_with_walk r2 w0 in
                   (match bool_decide
                            (decide_rel Coq_Z.eq_dec w0.walk_used
                              (Z.add nb (Zpos XH))) with
                    | True -> fast_loop tt nb fuel0 EntryTop r3
                    | False ->
                      (match bool_decide
                               (not_dec
                                 (decide_rel Coq_Z.eq_dec k2 r3.reg_k0)) with
                       | True ->
                         fast_loop tt nb fuel0 EntryTop (regs_with_k0 r3 k2)
                       | False ->
                         let r4 = regs_with_len r3 (Zpos (XI XH)) in
                         let Pair (k3, w1) = walk_next tt False r4.reg_walk in
                         let r5 = regs_with_walk r4 w1 in
                         (match bool_decide
                                  (decide_rel Coq_Z.eq_dec w1.walk_used
                                    (Z.add nb (Zpos XH))) with
                          | True -> fast_loop tt nb fuel0 EntryTop r5
                          | False ->
                            (match bool_decide
                                     (not_dec
                                       (decide_rel Coq_Z.eq_dec k3 r5.reg_k0)) with
                             | True ->
                               fast_loop tt nb fuel0 EntryTop
                                 (regs_with_k0 r5 k3)
                             | False ->
                               let Pair (k4, w2) =
                                 walk_next tt False r5.reg_walk
                               in
                               let Pair (k0, w3) = walk_next tt False w2 in
                               fast_loop tt nb fuel0 EntryTop { reg_len =
                                 (Z.add k4 (Zpos (XO (XO XH)))); reg_ch =
                                 r5.reg_ch; reg_k0 = k0; reg_walk = w3;
                                 reg_crc = r5.reg_crc; reg_avail =
                                 r5.reg_avail; reg_out = r5.reg_out })))))))))

(** val out_save : out_state -> out_regs -> out_state **)

let out_save o r =
  { out_tt = o.out_tt; out_randomised = o.out_randomised; out_nblock =
    o.out_nblock; out_walk = r.reg_walk; out_k0 = r.reg_k0;
    out_state_out_len = r.reg_len; out_state_out_ch = r.reg_ch; out_crc =
    r.reg_crc; out_stored_crc = o.out_stored_crc }

(** val output_run : bool -> out_state -> z -> out_result **)

let output_run small o avail =
  let r = { reg_len = o.out_state_out_len; reg_ch = o.out_state_out_ch;
    reg_k0 = o.out_k0; reg_walk = o.out_walk; reg_crc = o.out_crc;
    reg_avail = avail; reg_out = Nil }
  in
  (match match small with
         | True -> True
         | False -> o.out_randomised with
   | True ->
     let Pair (r0, corrupt) =
       small_loop o.out_tt o.out_randomised o.out_nblock
         (out_to_nat (Z.add o.out_nblock (Zpos (XO (XO XH))))) r
     in
     { res_state = (out_save o r0); res_bytes = r0.reg_out; res_avail =
     r0.reg_avail; res_corrupt = corrupt }
   | False ->
     let Pair (r0, corrupt) =
       fast_loop o.out_tt o.out_nblock
         (out_to_nat
           (Z.add (Z.mul (Zpos (XI XH)) o.out_nblock) (Zpos (XO (XO (XI
             XH))))))
         EntryTop r
     in
     (match corrupt with
      | True ->
        { res_state = o; res_bytes = Nil; res_avail = avail; res_corrupt =
          corrupt }
      | False ->
        { res_state = (out_save o r0); res_bytes = r0.reg_out; res_avail =
          r0.reg_avail; res_corrupt = corrupt }))
