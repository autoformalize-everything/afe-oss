(* The Rocq side of unRLE_obuf_to_output_FAST.c: the Rocq copy Bzip2Spec.OutputRun
   (rocqspec/theories/OutputRun.v), extracted to OCaml (rocqspec/ocaml/OutputRun.ml), called from
   C through the closures registered at the end. Arguments and results are OCaml ints and int
   arrays; the conversions to and from the extracted nat, Z, bool and list are below. *)

open OutputRun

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

(* The extracted bool: blockRandomised, nonzero for True, as the C's Bool. *)
let to_bool n = if n <> 0 then True else False

let of_bool = function True -> 1 | False -> 0

(* An out_result in the layout of the Lean side (ffi/Bzip2/DiffFuzz/unRLE_obuf_to_output_FAST.lean):
   res_corrupt (1 for true), res_avail, the number of res_bytes; then the state: out_randomised,
   out_nblock, walk_t_pos, walk_used, rand_n_to_go, rand_t_pos, out_k0, out_state_out_len,
   out_state_out_ch, out_crc, out_stored_crc, the size of out_tt; then out_tt and res_bytes. *)
let flatten (r : out_result) : int array =
  let s = r.res_state in
  let w = s.out_walk in
  let tt = of_list of_z s.out_tt and bytes = of_list of_z r.res_bytes in
  Array.concat
    [ [| of_bool r.res_corrupt; of_z r.res_avail; Array.length bytes;
         of_bool s.out_randomised; of_z s.out_nblock; of_z w.walk_t_pos; of_z w.walk_used;
         of_z w.walk_rand.rand_n_to_go; of_z w.walk_rand.rand_t_pos; of_z s.out_k0;
         of_z s.out_state_out_len; of_z s.out_state_out_ch; of_z s.out_crc;
         of_z s.out_stored_crc; Array.length tt |];
      tt; bytes ]

(* output_run false o avail, the copy of the Oracle function of unRLE_obuf_to_output_FAST, on the
   state o with tt and the twelve fields: randomised (nonzero for true), nblock, tPos, used,
   rNToGo, rTPos, k0, stateOutLen, stateOutCh, crc, storedCrc, then avail. *)
let output_run (tt : int array) (fields : int array) : int array =
  let f k = to_z fields.(k) in
  let o =
    { out_tt = to_list to_z tt; out_randomised = to_bool fields.(0); out_nblock = f 1;
      out_walk =
        { walk_t_pos = f 2; walk_used = f 3;
          walk_rand = { rand_n_to_go = f 4; rand_t_pos = f 5 } };
      out_k0 = f 6; out_state_out_len = f 7; out_state_out_ch = f 8; out_crc = f 9;
      out_stored_crc = f 10 }
  in
  flatten (OutputRun.output_run False o (f 11))

(* rand_nums: the copy of the Oracle's Rand.rNums. The argument is ignored. *)
let rand_nums (_ : int) : int array = of_list of_z OutputRun.rand_nums

(* No automatic compaction of the OCaml heap (max_overhead 1000000 turns it off), so the heap only
   grows, to the largest call's need. With compaction a smaller call let the heap shrink and the
   next larger one allocated it again; libFuzzer reruns every input that calls malloc more often
   than free and, if the rerun does too, scans the process for leaks (-detect_leaks, on by
   default), and the harness ran 98 inputs a second instead of 340 (same seed, 26 s). In a
   2-minute run (38325 inputs, 9 of them large blocks) the process peaked at 825 MB. *)
let () =
  Gc.set { (Gc.get ()) with Gc.max_overhead = 1000000 };
  Callback.register "unRLE_obuf_to_output_FAST.output_run" output_run;
  Callback.register "unRLE_obuf_to_output_FAST.rand_nums" rand_nums
