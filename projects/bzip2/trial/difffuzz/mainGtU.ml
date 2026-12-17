(* The Rocq side of mainGtU.c: the Rocq copy Bzip2Spec.Gt (rocqspec/theories/Gt.v), extracted to
   OCaml (rocqspec/ocaml/Gt.ml), called from C through the closure registered at the end.
   Arguments and results are OCaml ints and int arrays; the conversions to and from the extracted
   nat, Z, bool and list are below. *)

open Gt

(* OCaml int to and from the extracted types (each extraction has its own nat, positive, Z and
   list, so these are repeated per harness). The values here are within 32 bits, far from the 63
   bits of an int; of_pos saturates rather than wraps, so a huge value cannot alias a small
   one. *)
let rec to_nat n = if n <= 0 then O else S (to_nat (n - 1))

let rec to_pos n =
  if n = 1 then XH else if n land 1 = 0 then XO (to_pos (n lsr 1)) else XI (to_pos (n lsr 1))

let to_z n = if n = 0 then Z0 else if n > 0 then Zpos (to_pos n) else Zneg (to_pos (-n))

let rec of_pos = function
  | XH -> 1
  | XO p -> let v = of_pos p in if v > max_int / 2 - 1 then max_int else 2 * v
  | XI p -> let v = of_pos p in if v > max_int / 2 - 1 then max_int else 2 * v + 1

let of_z = function Z0 -> 0 | Zpos p -> of_pos p | Zneg p -> - of_pos p

let to_list f a = Array.fold_right (fun x l -> Cons (f x, l)) a Nil

let of_list f l =
  let rec go acc = function Nil -> List.rev acc | Cons (x, l) -> go (f x :: acc) l in
  Array.of_list (go [] l)

(* The extracted bool: the answer, 1 for true, as the C's Bool (True is 1). *)
let of_bool = function True -> 1 | False -> 0

(* main_gt block quadrant n a b budget: the copy of the Oracle's MainSort.gt, on the block's and
   the quadrant's entries (overshoot included). The answer (1 for true), then the budget left. *)
let main_gt (block : int array) (quadrant : int array) (n : int) (a : int) (b : int)
    (budget : int) : int array =
  match
    Gt.main_gt (to_list to_z block) (to_list to_z quadrant) (to_z n) (to_z a) (to_z b)
      (to_z budget)
  with
  | Pair (r, left) -> [| of_bool r; of_z left |]

let () = Callback.register "mainGtU.main_gt" main_gt
