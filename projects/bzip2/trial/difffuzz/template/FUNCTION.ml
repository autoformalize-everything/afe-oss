(* The Rocq side of FUNCTION.c: the Rocq copy Bzip2Spec.TODO (rocqspec/theories/TODO.v),
   extracted to OCaml (rocqspec/ocaml/TODO.ml), called from C through the closures registered at
   the end. Copy to trial/difffuzz/FUNCTION.ml; build.sh compiles the rocqspec/ocaml/ modules
   this file names. *)

open TODO

(* OCaml int to and from the extracted types (each extraction has its own nat, positive, Z and
   list, so these are repeated per harness). of_pos saturates rather than wraps. *)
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

(* TODO one wrapper per Rocq function the harness calls: ints and int arrays in, an int array
   out. *)
let todo (input : int array) (n : int) : int array =
  of_list of_z (TODO.todo (to_list to_z input) (to_z n))

let () = Callback.register "FUNCTION.TODO" todo
