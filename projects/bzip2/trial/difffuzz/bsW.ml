(* The Rocq side of bsW.c: the Rocq copy Bzip2Spec.WriteBits (rocqspec/theories/WriteBits.v),
   extracted to OCaml (rocqspec/ocaml/WriteBits.ml), called from C through the closures
   registered at the end. Arguments and results are OCaml ints and int arrays; the conversions to
   and from the extracted nat, Z and list are below. *)

open WriteBits

(* OCaml int to and from the extracted types. The values here are below 2^32, far from the 63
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

(* A bit_writer in the layout of the Lean side (ffi/Bzip2/DiffFuzz/bsW.lean), but with acc in
   one int: nbits, acc, the size of buf, then buf. *)
let flatten (w : bit_writer) : int array =
  let buf = of_list of_z w.bw_buf in
  Array.append [| of_z w.bw_nbits; of_z w.bw_acc; Array.length buf |] buf

(* write_bits w n v, w the writer with bytes buf, acc and nbits: the copy of the Oracle's
   BitWriter.writeBits. *)
let write_bits (buf : int array) (acc : int) (nbits : int) (n : int) (v : int) : int array =
  let w = { bw_buf = to_list to_z buf; bw_acc = to_z acc; bw_nbits = to_z nbits } in
  flatten (WriteBits.write_bits w (to_z n) (to_z v))

(* bs_writer zbits numZ bsBuff bsLive: the writer a C state holds, as the proofs state it. *)
let bs_writer (zbits : int array) (num_z : int) (bs_buff : int) (bs_live : int) : int array =
  flatten (WriteBits.bs_writer (to_list to_z zbits) (to_z num_z) (to_z bs_buff) (to_z bs_live))

let () =
  Callback.register "bsW.write_bits" write_bits;
  Callback.register "bsW.bs_writer" bs_writer
