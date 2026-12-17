(* The Rocq side of BZ2_hbCreateDecodeTables.c: the Rocq copy Bzip2Spec.CreateDecodeTables
   (rocqspec/theories/CreateDecodeTables.v), extracted to OCaml
   (rocqspec/ocaml/CreateDecodeTables.ml), called from C through the closures registered at the
   end. Arguments and results are OCaml ints and int arrays; the conversions to and from the
   extracted nat, Z and list are below. *)

open CreateDecodeTables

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

(* A decode_tables record in the layout of the Lean side (ffi/Bzip2/DiffFuzz/
   BZ2_hbCreateDecodeTables.lean): the sizes of limit, base and perm, then minLen, then limit,
   base and perm. *)
let flatten (t : decode_tables) : int array =
  let limit = of_list of_z t.dt_limit and base = of_list of_z t.dt_base
  and perm = of_list of_z t.dt_perm in
  Array.concat
    [ [| Array.length limit; Array.length base; Array.length perm; of_z t.dt_min_len |];
      limit; base; perm ]

(* create_decode_tables L mn mx: the copy of the Oracle's createDecodeTables. *)
let create_decode_tables (l : int array) (mn : int) (mx : int) : int array =
  flatten (CreateDecodeTables.create_decode_tables (to_list to_z l) (to_z mn) (to_z mx))

(* cdt_loops L a mn mx p: the tables BZ2_hbCreateDecodeTables leaves, on the first a lengths of
   L, with perm holding p on entry. *)
let cdt_loops (l : int array) (a : int) (mn : int) (mx : int) (p : int array) : int array =
  flatten
    (CreateDecodeTables.cdt_loops (to_list to_z l) (to_nat a) (to_z mn) (to_z mx)
       (to_list to_z p))

let () =
  Callback.register "BZ2_hbCreateDecodeTables.create_decode_tables" create_decode_tables;
  Callback.register "BZ2_hbCreateDecodeTables.cdt_loops" cdt_loops
