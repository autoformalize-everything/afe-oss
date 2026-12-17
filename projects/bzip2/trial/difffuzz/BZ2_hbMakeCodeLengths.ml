(* The Rocq side of BZ2_hbMakeCodeLengths.c: the Rocq copy Bzip2Spec.MakeCodeLengths
   (rocqspec/theories/MakeCodeLengths.v), extracted to OCaml (rocqspec/ocaml/MakeCodeLengths.ml),
   called from C through the closure registered at the end. Arguments and results are OCaml ints
   and int arrays; the conversions to and from the extracted nat, Z and list are below. *)

open MakeCodeLengths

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

(* make_code_lengths F mx: the copy of the Oracle's makeCodeLengths freq maxLen, the code length
   of each symbol. *)
let make_code_lengths (f : int array) (mx : int) : int array =
  of_list of_z (MakeCodeLengths.make_code_lengths (to_list to_z f) (to_z mx))

let () = Callback.register "BZ2_hbMakeCodeLengths.make_code_lengths" make_code_lengths
