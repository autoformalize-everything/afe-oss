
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

type sumbool =
| Left
| Right

module Coq__1 = struct
 (** val add : nat -> nat -> nat **)

 let rec add n m =
   match n with
   | O -> m
   | S p -> S (add p m)
end
include Coq__1

(** val sub : nat -> nat -> nat **)

let rec sub n m =
  match n with
  | O -> n
  | S k -> (match m with
            | O -> n
            | S l -> sub k l)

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

  let sub m n =
    add m (opp n)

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

  (** val to_nat : z -> nat **)

  let to_nat = function
  | Zpos p -> Pos.to_nat p
  | _ -> O

  (** val of_nat : nat -> z **)

  let of_nat = function
  | O -> Z0
  | S n0 -> Zpos (Pos.of_succ_nat n0)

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

(** val bool_decide : decision -> bool **)

let bool_decide = function
| Left -> True
| Right -> False

module Coq_Z =
 struct
  (** val eq_dec : (z, z) relDecision **)

  let eq_dec =
    Z.eq_dec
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

let rec replicate n x =
  match n with
  | O -> Nil
  | S n0 -> Cons (x, (replicate n0 x))

(** val cdt_max_code_len : nat **)

let cdt_max_code_len =
  S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    O))))))))))))))))))))))

(** val cdt_max_alpha_size : nat **)

let cdt_max_alpha_size =
  S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S
    O)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

(** val cdt_get : z list -> nat -> z **)

let cdt_get l i =
  match lookup0 list_lookup i l with
  | Some x -> x
  | None -> Z0

(** val cdt_perm_step :
    z list -> z -> (z list, z) prod -> nat -> (z list, z) prod **)

let cdt_perm_step l n st j =
  match lookup0 list_lookup j l with
  | Some x ->
    (match bool_decide (decide_rel Coq_Z.eq_dec x n) with
     | True ->
       Pair ((insert0 list_insert (Z.to_nat (snd st)) (Z.of_nat j) (fst st)),
         (Z.add (snd st) (Zpos XH)))
     | False -> st)
  | None -> st

(** val cdt_perm_inner :
    z list -> z -> nat -> (z list, z) prod -> (z list, z) prod **)

let rec cdt_perm_inner l n j st =
  match j with
  | O -> st
  | S j0 -> cdt_perm_step l n (cdt_perm_inner l n j0 st) j0

(** val cdt_perm_outer :
    z list -> nat -> z -> nat -> (z list, z) prod -> (z list, z) prod **)

let rec cdt_perm_outer l a mn k st =
  match k with
  | O -> st
  | S k0 ->
    cdt_perm_inner l (Z.add mn (Z.of_nat k0)) a (cdt_perm_outer l a mn k0 st)

(** val cdt_perm_before :
    z list -> nat -> z -> z -> (z list, z) prod -> (z list, z) prod **)

let cdt_perm_before l a mn i st =
  cdt_perm_outer l a mn (Z.to_nat (Z.sub i mn)) st

(** val cdt_count_step : z list -> z list -> nat -> z list **)

let cdt_count_step l b i =
  match lookup0 list_lookup i l with
  | Some x ->
    insert0 list_insert (Z.to_nat (Z.add x (Zpos XH)))
      (Z.add (cdt_get b (Z.to_nat (Z.add x (Zpos XH)))) (Zpos XH)) b
  | None -> b

(** val cdt_count : z list -> nat -> z list -> z list **)

let rec cdt_count l i b =
  match i with
  | O -> b
  | S i0 -> cdt_count_step l (cdt_count l i0 b) i0

(** val cdt_sum_step : z list -> nat -> z list **)

let cdt_sum_step b i =
  insert0 list_insert i (Z.add (cdt_get b i) (cdt_get b (sub i (S O)))) b

(** val cdt_sums : nat -> z list -> z list **)

let rec cdt_sums k b =
  match k with
  | O -> b
  | S k0 -> cdt_sum_step (cdt_sums k0 b) (S k0)

(** val cdt_sums_before : z -> z list -> z list **)

let cdt_sums_before i b =
  cdt_sums (Z.to_nat (Z.sub i (Zpos XH))) b

(** val cdt_limit_step :
    z list -> (z list, z) prod -> z -> (z list, z) prod **)

let cdt_limit_step b st i =
  let vec =
    Z.add (snd st)
      (Z.sub (cdt_get b (Z.to_nat (Z.add i (Zpos XH))))
        (cdt_get b (Z.to_nat i)))
  in
  Pair ((insert0 list_insert (Z.to_nat i) (Z.sub vec (Zpos XH)) (fst st)),
  (Z.shiftl vec (Zpos XH)))

(** val cdt_limit_loop :
    z list -> z -> nat -> (z list, z) prod -> (z list, z) prod **)

let rec cdt_limit_loop b mn k st =
  match k with
  | O -> st
  | S k0 ->
    cdt_limit_step b (cdt_limit_loop b mn k0 st) (Z.add mn (Z.of_nat k0))

(** val cdt_limit_before :
    z list -> z -> z -> (z list, z) prod -> (z list, z) prod **)

let cdt_limit_before b mn i st =
  cdt_limit_loop b mn (Z.to_nat (Z.sub i mn)) st

(** val cdt_base_step : z list -> z list -> z -> z list **)

let cdt_base_step lim b i =
  insert0 list_insert (Z.to_nat i)
    (Z.sub
      (Z.shiftl
        (Z.add (cdt_get lim (Z.to_nat (Z.sub i (Zpos XH)))) (Zpos XH)) (Zpos
        XH))
      (cdt_get b (Z.to_nat i)))
    b

(** val cdt_base_loop : z list -> z -> nat -> z list -> z list **)

let rec cdt_base_loop lim mn k b =
  match k with
  | O -> b
  | S k0 ->
    cdt_base_step lim (cdt_base_loop lim mn k0 b)
      (Z.add (Z.add mn (Zpos XH)) (Z.of_nat k0))

(** val cdt_base_before : z list -> z -> z -> z list -> z list **)

let cdt_base_before lim mn i b =
  cdt_base_loop lim mn (Z.to_nat (Z.sub i (Z.add mn (Zpos XH)))) b

type decode_tables = { dt_limit : z list; dt_base : z list; dt_perm : 
                       z list; dt_min_len : z }

(** val cdt_loops : z list -> nat -> z -> z -> z list -> decode_tables **)

let cdt_loops l a mn mx p =
  let b =
    cdt_sums_before (Z.of_nat cdt_max_code_len)
      (cdt_count l a (replicate cdt_max_code_len Z0))
  in
  let lim =
    fst
      (cdt_limit_before b mn (Z.add mx (Zpos XH)) (Pair
        ((replicate cdt_max_code_len Z0), Z0)))
  in
  { dt_limit = lim; dt_base =
  (cdt_base_before lim mn (Z.add mx (Zpos XH)) b); dt_perm =
  (fst (cdt_perm_before l a mn (Z.add mx (Zpos XH)) (Pair (p, Z0))));
  dt_min_len = mn }

(** val create_decode_tables : z list -> z -> z -> decode_tables **)

let create_decode_tables l mn mx =
  cdt_loops l (length l) mn mx (replicate cdt_max_alpha_size Z0)
