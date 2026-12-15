(* The Rocq side of add_pair_to_block.c: the Rocq copy Bzip2Spec.AddPairToBlock
   (rocqspec/theories/AddPairToBlock.v), extracted to OCaml (rocqspec/ocaml/AddPairToBlock.ml),
   called from C through the closures registered at the end. Arguments and results are OCaml ints
   and int arrays; the conversions to and from the extracted nat, Z, bool, option and list are
   below. *)

open AddPairToBlock

(* OCaml int to and from the extracted types (each extraction has its own nat, positive, Z and
   list, so these are repeated per harness). The values here are below 2^32, far from the 63 bits
   of an int; of_pos saturates rather than wraps, so a huge value cannot alias a small one. *)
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

(* The extracted bool: an inUse entry, nonzero for True, as the C's Bool. *)
let to_bool n = if n <> 0 then True else False

let of_bool = function True -> 1 | False -> 0

(* An rl_state in the layout of the Lean side (ffi/Bzip2/DiffFuzz/add_pair_to_block.lean): the
   sizes of rl_block and rl_in_use, then rl_crc, rl_ch (256 for None, as the C's state_in_ch) and
   rl_len, then rl_block and rl_in_use (1 for true). *)
let flatten (s : rl_state) : int array =
  let block = of_list of_z s.rl_block and in_use = of_list of_bool s.rl_in_use in
  let ch = match s.rl_ch with Some c -> of_z c | None -> 256 in
  Array.concat
    [ [| Array.length block; Array.length in_use; of_z s.rl_crc; ch; of_z s.rl_len |];
      block; in_use ]

(* add_pair_to_block s: the copy of the Oracle's addPairToBlock, on the state with block, crc,
   in_use, ch (None from 256 up, as the C's state_in_ch) and len. *)
let add_pair_to_block (block : int array) (crc : int) (in_use : int array) (ch : int) (len : int)
    : int array =
  flatten
    (AddPairToBlock.add_pair_to_block
       { rl_block = to_list to_z block; rl_crc = to_z crc; rl_in_use = to_list to_bool in_use;
         rl_ch = (if ch < 256 then Some (to_z ch) else None); rl_len = to_z len })

(* crc_table: the copy of the Oracle's Crc.table. The argument is ignored. *)
let crc_table (_ : int) : int array = of_list of_z AddPairToBlock.crc_table

let () =
  Callback.register "add_pair_to_block.add_pair_to_block" add_pair_to_block;
  Callback.register "add_pair_to_block.crc_table" crc_table
