(* The Rocq side of BZ2_hbAssignCodes.c: the Rocq copy Bzip2Spec.AssignCodes
   (rocqspec/theories/AssignCodes.v), extracted to OCaml (rocqspec/ocaml/AssignCodes.ml), called
   from C through the callbacks registered at the end. Arguments and results are OCaml ints and
   int arrays; the conversions to and from the extracted nat, Z and list are below. *)

open AssignCodes

(* OCaml int to and from the extracted types. The values here are below 2^31, far from the 63
   bits of an int; of_pos saturates rather than wraps, so a huge value cannot alias a small one. *)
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

(* assign_codes L mn mx: the copy of the Oracle's assignCodes, from zeros. *)
let assign_codes (l : int array) (mn : int) (mx : int) : int array =
  of_list of_z (AssignCodes.assign_codes (to_list to_z l) (to_z mn) (to_z mx))

(* (ac_before L a mn (mx + 1) (c, 0)).1: the code array BZ2_hbAssignCodes leaves, as the VST
   and RefinedC proofs state it, from the array's initial contents c. *)
let ac_before_code (l : int array) (a : int) (mn : int) (mx : int) (c : int array) : int array =
  let st = Pair (to_list to_z c, Z0) in
  match ac_before (to_list to_z l) (to_nat a) (to_z mn) (to_z (mx + 1)) st with
  | Pair (code, _) -> of_list of_z code

let () =
  Callback.register "BZ2_hbAssignCodes.assign_codes" assign_codes;
  Callback.register "BZ2_hbAssignCodes.ac_before_code" ac_before_code
