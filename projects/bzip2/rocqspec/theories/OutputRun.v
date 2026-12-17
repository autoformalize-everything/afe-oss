(** The Rocq copy of [Bzip2.Oracle.Stream.Decompress.Output.run]
    (oracle/Bzip2/Oracle/Stream/Decompress/Output.lean:222-232), the Oracle function of
    [unRLE_obuf_to_output_FAST] (upstream/bzlib.c:535-682) with [small = false], and of
    [unRLE_obuf_to_output_SMALL] (bzlib.c:705-804) with [small = true] (trial/oracle-map.tsv),
    with the parts of the Oracle it calls: [Walk.next] and [emit]
    (oracle/Bzip2/Oracle/Decompress/Block.lean:93-116), and [Rand.next], [Rand.init] and the
    table [Rand.rNums] (Block/Rand.lean:24-97). Its CRC step, [Crc.updateByte], is
    [crc_update_byte] of AddPairToBlock.v, which this file imports.

    [output_run small o avail] is the Oracle function itself: [run small o avail], one call of
    the output loop on the block [o] with [avail] bytes of room. The records are the Oracle's,
    with the C's names for what they stand for (Output.lean:58-120):
    - [out_state] is [Output.State], the fields of [DState] the loops read and write
      (upstream/bzlib_private.h:349-438): [out_tt] the first [nblock] entries of [s->tt] (each
      a link of the inverse transform in its upper 24 bits and a byte in its low 8,
      decompress.c:566-570), [out_randomised] [s->blockRandomised], [out_nblock]
      [s->save_nblock], [out_walk] [s->tPos], [s->nblock_used], [s->rNToGo] and [s->rTPos],
      [out_k0] [s->k0], [out_state_out_len] [s->state_out_len], [out_state_out_ch]
      [s->state_out_ch], [out_crc] [s->calculatedBlockCRC], [out_stored_crc]
      [s->storedBlockCRC] (which the loops do not read);
    - [walk] is [Block.Walk]: [walk_t_pos] ([tPos]), [walk_used] ([nblock_used]) and
      [walk_rand], a [rand_state] ([Rand.State]: [rand_n_to_go] [rNToGo], [rand_t_pos]
      [rTPos]);
    - [out_regs] is [Output.Regs], the loops' variables: [reg_len], [reg_ch], [reg_k0],
      [reg_walk] and [reg_crc] (the C's [c_state_out_len], [c_state_out_ch], [c_k0], [c_tPos]
      and [c_nblock_used], and [c_calculatedBlockCRC] in the fast loop; the [s->] fields in the
      others), [reg_avail] ([avail_out], [cs_avail_out] in the fast loop) and [reg_out], the
      bytes written by this call, in order;
    - [out_result] is [Output.Result]: [res_state] the state to resume from, [res_bytes] the
      bytes the call reports as written, [res_avail] the room left ([avail_out]) and
      [res_corrupt] the C's result ([True] is [true]).
    So a proof about [unRLE_obuf_to_output_FAST(s)] states, with [st] the [out_state] that [s]'s
    fields stand for and [avail = s->strm->avail_out]: it returns
    [res_corrupt (output_run false st avail)]; when it returns [False], it has written
    [res_bytes] from [next_out] on, advanced [next_out] past them, left [avail_out =
    res_avail] and [s]'s fields standing for [res_state]. When it returns [True], the same for
    a randomised block; for any other block [s]'s fields, [next_out] and [avail_out] are as on
    entry ([res_state = st], [res_avail = avail]), and the bytes it wrote into the buffer are
    not reported ([res_bytes = []], bzlib.c:633-634). [total_out] is not modelled.

    The definitions are the Oracle's, which are the C's loops with the C's variables as
    registers, one Rocq function per loop, so that a loop invariant can name the rest of the
    computation from the current variables (as [ac_before] of AssignCodes.v names the state by
    the C's [n]):
    - [small_loop tt rnd nb fuel r] (Output.lean:130-161) is the loop of the randomised fast
      path (bzlib.c:542-587) and of the small paths (bzlib.c:712-757, 761-801), entered at the
      top of its [while (True)] with the variables [r], [fuel] passes left;
    - [fast_loop tt nb fuel e r] (Output.lean:174-213) is the plain fast path
      (bzlib.c:608-661), entered at [e]: [EntryTop] the top of its [while (True)] (bzlib.c:610),
      [EntryOneLeft] the label [s_state_out_len_eq_one] (bzlib.c:621), [EntryNewRun] the
      block after the existing run (bzlib.c:632); [fuel] entries left;
    - [regs_write r n] (Output.lean:123-125) writes [n] bytes of the run: the C's inner loops
      (bzlib.c:544-554, 612-620) take one pass per byte, and [regs_write_out] and
      [regs_write_crc] give [n] passes as [reg_out r ++ replicate n ch], with the CRC
      [apb_crc_loop ch n (reg_crc r)] of AddPairToBlock.v;
    - [out_save o r] (Output.lean:216-217) is the save at [return_notr] (bzlib.c:669-679).
    The fuel is the Oracle's: [nblock + 4] passes of [small_loop], [3 * nblock + 12] entries of
    [fast_loop]. It never runs out from [walk_used ≥ 0]: a pass of [small_loop] that does not
    return takes at least one step of the walk and leaves [walk_used ≤ nblock + 2], so
    [fuel + walk_used] does not fall; for [fast_loop], [fuel + 3 * walk_used] does not fall
    from one [EntryTop] to the next. A loop invariant keeps those sums.

    Where the copy is written differently from the Lean, computing the same:
    - Numbers are [Z]: the Oracle's [UInt8]s ([k0], [stateOutCh] and the bytes), [UInt32]s
      (the entries of [tt], [crc], [storedCrc]) and [Nat]s ([nblock], [tPos], [used],
      [rNToGo], [rTPos], [stateOutLen], [avail], the entries of [rNums]). On the Oracle's values
      (each in its type's range) no operation wraps: [(e &&& 0xff).toUInt8] is
      [Z.land e 0xff] and [(e >>> 8).toNat] is [Z.shiftr e 8], for [e] below [2 ^ 32];
      [k ^^^ 1] is [Z.lxor k 1], a byte for a byte [k]; [k1.toNat + 4] is [k1 + 4]; the CRC
      step wraps as [Crc.updateByte] does (AddPairToBlock.v). Every [Nat] subtraction of the
      Lean is [out_nat_sub], which is 0 where [Nat]'s would go below 0 (it does nowhere when
      [0 ≤ rand_t_pos < 512], since [rNums] has no 0, [rand_nums_range]). Where the copy needs
      one of these [Z]s as a [nat] (a list index, the number of bytes [emit] writes, the fuel),
      it takes [out_to_nat], which is [Z.to_nat] ([out_to_nat_eq]).
    - Arrays are lists: [out.push ch] is [out ++ [ch]], [ByteArray.empty] is [[]], and
      [tt[i]!] and [rNums[i]!] are [out_get]: [nth (Z.to_nat i) l 0] ([out_get_nth]), entry
      [i], or [default] = 0 past the end.
    - [emit out crc ch n] is [(out ++ replicate n ch, apb_crc_loop ch n crc)], the result of the
      Lean's recursion on [n], whose two equations are [emit_0] and [emit_S].
    - [out_to_nat], [out_get] and [emit] are written so for the extraction, which the
      differential fuzzer runs: as [Z.to_nat], [l !! Z.to_nat i] and the Lean's one byte at a
      time, they recursed deeper than OCaml's stack (a fuel of [3 * 900000 + 12] in unary,
      built by [Nat.add]) or took time quadratic in the bytes written (the list copied for each
      byte): 50 s for one input.
    - [x == y], [x != y] and [x > y] are [bool_decide (x = y)], [bool_decide (x ≠ y)] and
      [bool_decide (x > y)]; [small || o.randomised] is [orb].
    - [{ r with ... }] on [Regs] is [regs_with_len], [regs_with_ch], [regs_with_k0] and
      [regs_with_walk], or the whole record where the Lean sets several fields at once.
    - [Entry]'s [.top], [.oneLeft] and [.newRun] are [EntryTop], [EntryOneLeft] and
      [EntryNewRun] (std++ already has a [Top]).

    For [unRLE_obuf_to_output_FAST] to have no undefined behaviour and to be
    [output_run false], a proof assumes (trial/difffuzz/unRLE_obuf_to_output_FAST.c keeps each
    and says how): [1 ≤ s->blockSize100k ≤ 9], [1 ≤ nblock ≤ 100000 * s->blockSize100k] with
    [s->tt] holding at least [nblock] entries, the first [nblock] being [out_tt st]; every link
    ([Z.shiftr e 8] of an entry [e]) and [s->tPos] below [nblock], so that the bound check of
    [BZ_GET_FAST] (bzlib_private.h:446, 453) never fails, as the Oracle assumes (Output.lean's
    module doc); [0 ≤ s->nblock_used ≤ nblock + 2]; [s->k0] a byte (an [Int32],
    bzlib_private.h:374); [0 ≤ s->state_out_len]; for a randomised block,
    [0 ≤ s->rTPos < 512] ([BZ2_rNums] has 512 entries, randtable.c:26) and [0 ≤ s->rNToGo];
    [s->strm] a [bz_stream]; and [avail_out] writable bytes at [next_out], apart from [*s],
    [*s->strm] and [s->tt].

    The file builds without warnings on Rocq 9.1.1 with std++ 1.12.0 (the VST track's
    versions, and the extraction's). It has not been compiled on Rocq 9.3.0 with std++ dev (the
    RefinedC track's; rocqspec/README.md, "Rocq versions"), for want of that image here. For
    it, the proofs are in plain Ltac and use of std++ only [bool_decide] (with its lemma
    [bool_decide_eq_false]), the list lookup [!!] and [replicate], by their definitions (as
    AddPairToBlock.v and Gt.v do); the other lemmas they use are the Rocq stdlib's
    ([Z.land_ones], [Z.leb_le], [forallb_forall], [nth_In], [Pos.iter_succ],
    [Pos2Nat.inj_succ], ...) and AddPairToBlock.v's [crc_lxor_range], with [lia].

    trial/difffuzz/unRLE_obuf_to_output_FAST.c checks [output_run false] and [rand_nums]
    against the Lean Oracle, and [output_run false] against [unRLE_obuf_to_output_FAST] itself,
    through their extraction to OCaml (extraction/OutputRun.v). *)
From stdpp Require Import prelude.
From Bzip2Spec Require Import AddPairToBlock.
Local Open Scope Z_scope.

(** * The Oracle's numbers as [nat]s, reads and subtractions *)

(** [Z.to_nat z] ([out_to_nat_eq]), counted up by [Pos.iter S]: where the Lean has a [Nat] that
    the copy holds as a [Z] and needs as a [nat] (a list index, the number of bytes [emit]
    writes, the loops' fuel). Not [Z.to_nat] itself for the extraction's sake: it goes through
    [Pos.iter_op Nat.add], whose [Nat.add] recurses as deep as its first argument, [2 ^ 20] calls
    deep for the fuel of a block of 900000 bytes ([3 * 900000 + 12]), more than OCaml's stack
    holds; [Pos.iter] recurses as deep as the number of bits. The lemmas below state everything
    with [Z.to_nat]. *)
Definition out_to_nat (z : Z) : nat :=
  match z with
  | Zpos p => Pos.iter S O p
  | _ => O
  end.

(** [tt[i]!] on an [Array UInt32] (Block.lean:104) and [rNums[i]!] on an [Array Nat]
    (Rand.lean:94): entry [i] of [l], or the default 0 past its end: [nth (Z.to_nat i) l 0]
    ([out_get_nth]), which VST's [Znth] unfolds to; [out_get_lookup] gives it from std++'s
    [!!]. *)
Definition out_get (l : list Z) (i : Z) : Z := nth (out_to_nat i) l 0.

(** [a - b] on [Nat]s: 0 where the difference would be negative. *)
Definition out_nat_sub (a b : Z) : Z := Z.max 0 (a - b).

(** * The randomisation mask (oracle/Bzip2/Oracle/Decompress/Block/Rand.lean) *)

(** [Rand.rNums] (Rand.lean:24-77), the C's [BZ2_rNums] (randtable.c:26-79), in their layout,
    ten to a line. *)
Definition rand_nums : list Z := [
  619; 720; 127; 481; 931; 816; 813; 233; 566; 247;
  985; 724; 205; 454; 863; 491; 741; 242; 949; 214;
  733; 859; 335; 708; 621; 574; 73; 654; 730; 472;
  419; 436; 278; 496; 867; 210; 399; 680; 480; 51;
  878; 465; 811; 169; 869; 675; 611; 697; 867; 561;
  862; 687; 507; 283; 482; 129; 807; 591; 733; 623;
  150; 238; 59; 379; 684; 877; 625; 169; 643; 105;
  170; 607; 520; 932; 727; 476; 693; 425; 174; 647;
  73; 122; 335; 530; 442; 853; 695; 249; 445; 515;
  909; 545; 703; 919; 874; 474; 882; 500; 594; 612;
  641; 801; 220; 162; 819; 984; 589; 513; 495; 799;
  161; 604; 958; 533; 221; 400; 386; 867; 600; 782;
  382; 596; 414; 171; 516; 375; 682; 485; 911; 276;
  98; 553; 163; 354; 666; 933; 424; 341; 533; 870;
  227; 730; 475; 186; 263; 647; 537; 686; 600; 224;
  469; 68; 770; 919; 190; 373; 294; 822; 808; 206;
  184; 943; 795; 384; 383; 461; 404; 758; 839; 887;
  715; 67; 618; 276; 204; 918; 873; 777; 604; 560;
  951; 160; 578; 722; 79; 804; 96; 409; 713; 940;
  652; 934; 970; 447; 318; 353; 859; 672; 112; 785;
  645; 863; 803; 350; 139; 93; 354; 99; 820; 908;
  609; 772; 154; 274; 580; 184; 79; 626; 630; 742;
  653; 282; 762; 623; 680; 81; 927; 626; 789; 125;
  411; 521; 938; 300; 821; 78; 343; 175; 128; 250;
  170; 774; 972; 275; 999; 639; 495; 78; 352; 126;
  857; 956; 358; 619; 580; 124; 737; 594; 701; 612;
  669; 112; 134; 694; 363; 992; 809; 743; 168; 974;
  944; 375; 748; 52; 600; 747; 642; 182; 862; 81;
  344; 805; 988; 739; 511; 655; 814; 334; 249; 515;
  897; 955; 664; 981; 649; 113; 974; 459; 893; 228;
  433; 837; 553; 268; 926; 240; 102; 654; 459; 51;
  686; 754; 806; 760; 493; 403; 415; 394; 687; 700;
  946; 670; 656; 610; 738; 392; 760; 799; 887; 653;
  978; 321; 576; 617; 626; 502; 894; 679; 243; 440;
  680; 879; 194; 572; 640; 724; 926; 56; 204; 700;
  707; 151; 457; 449; 797; 195; 791; 558; 945; 679;
  297; 59; 87; 824; 713; 663; 412; 693; 342; 606;
  134; 108; 571; 364; 631; 212; 174; 643; 304; 329;
  343; 97; 430; 751; 497; 314; 983; 374; 822; 928;
  140; 206; 73; 263; 980; 736; 876; 478; 430; 305;
  170; 514; 364; 692; 829; 82; 855; 953; 676; 246;
  369; 970; 294; 750; 807; 827; 150; 790; 288; 923;
  804; 378; 215; 828; 592; 281; 565; 555; 710; 82;
  896; 831; 547; 261; 524; 462; 293; 465; 502; 56;
  661; 821; 976; 991; 658; 869; 905; 758; 745; 193;
  768; 550; 608; 933; 378; 286; 215; 979; 792; 961;
  61; 688; 793; 644; 986; 403; 106; 366; 905; 644;
  372; 567; 466; 434; 645; 210; 389; 550; 919; 135;
  780; 773; 635; 389; 707; 100; 626; 958; 165; 504;
  920; 176; 193; 713; 857; 265; 203; 50; 668; 108;
  645; 990; 626; 197; 510; 357; 358; 850; 858; 364;
  936; 638].

(** [Rand.State] (Rand.lean:80-85), [BZ_RAND_DECLS] (bzlib_private.h:133-135): [rNToGo] and
    [rTPos]. *)
Record rand_state := mk_rand_state {
  rand_n_to_go : Z;
  rand_t_pos : Z;
}.

(** [Rand.init] (Rand.lean:88), [BZ_RAND_INIT_MASK] (bzlib_private.h:137-139). *)
Definition rand_init : rand_state := mk_rand_state 0 0.

(** [Rand.next s] (Rand.lean:92-97): [BZ_RAND_UPD_MASK] (bzlib_private.h:143-149), then
    whether [BZ_RAND_MASK] (bzlib_private.h:141) flips the byte, and the state after. *)
Definition rand_next (s : rand_state) : bool * rand_state :=
  let s :=
    if bool_decide (rand_n_to_go s = 0) then
      mk_rand_state (out_get rand_nums (rand_t_pos s))
        (if bool_decide (rand_t_pos s + 1 = 512) then 0 else rand_t_pos s + 1)
    else s in
  let s := mk_rand_state (out_nat_sub (rand_n_to_go s) 1) (rand_t_pos s) in
  (bool_decide (rand_n_to_go s = 1), s).

(** * The walk and the writes (oracle/Bzip2/Oracle/Decompress/Block.lean) *)

(** [Block.Walk] (Block.lean:93-99): [tPos], [nblock_used], and the mask's state. *)
Record walk := mk_walk {
  walk_t_pos : Z;
  walk_used : Z;
  walk_rand : rand_state;
}.

(** [Walk.next tt randomised w] (Block.lean:103-110): one step of the walk, [BZ_GET_FAST]
    (bzlib_private.h:444-449) and [nblock_used++], then in a randomised block the mask
    (bzlib.c:565-566). The byte read, and the walk after. *)
Definition walk_next (tt : list Z) (randomised : bool) (w : walk) : Z * walk :=
  let e := out_get tt (walk_t_pos w) in
  let k := Z.land e 0xff in
  let t_pos := Z.shiftr e 8 in
  if randomised then
    let '(flip, rand) := rand_next (walk_rand w) in
    (if flip then Z.lxor k 1 else k, mk_walk t_pos (walk_used w + 1) rand)
  else (k, mk_walk t_pos (walk_used w + 1) (walk_rand w)).

(** [emit out crc ch n] (Block.lean:114-116): [out] with [n] copies of [ch] appended, and the
    CRC state [crc] after them ([BZ_UPDATE_CRC], bzlib.c:548, 616, 627), which is the CRC loop
    [apb_crc_loop ch n crc] of AddPairToBlock.v. The Lean recurses on [n], one byte at a time;
    [emit_0] and [emit_S] are its two equations. It is written in this closed form for the
    extraction: an append copies the list, so one byte at a time costs a copy of the bytes so
    far per byte, time quadratic in the bytes a call writes (50 s for one input of the
    harness). *)
Definition emit (out : list Z) (crc ch : Z) (n : nat) : list Z * Z :=
  (out ++ replicate n ch, apb_crc_loop ch n crc).

(** * The output loops (oracle/Bzip2/Oracle/Stream/Decompress/Output.lean) *)

(** [Output.State] (Output.lean:60-79). *)
Record out_state := mk_out_state {
  out_tt : list Z;
  out_randomised : bool;
  out_nblock : Z;
  out_walk : walk;
  out_k0 : Z;
  out_state_out_len : Z;
  out_state_out_ch : Z;
  out_crc : Z;
  out_stored_crc : Z;
}.

(** [Output.Result] (Output.lean:93-102). *)
Record out_result := mk_out_result {
  res_state : out_state;
  res_bytes : list Z;
  res_avail : Z;
  res_corrupt : bool;
}.

(** [Output.Regs] (Output.lean:106-120). *)
Record out_regs := mk_out_regs {
  reg_len : Z;
  reg_ch : Z;
  reg_k0 : Z;
  reg_walk : walk;
  reg_crc : Z;
  reg_avail : Z;
  reg_out : list Z;
}.

(** [{ r with len }], [{ r with ch }], [{ r with k0 }] and [{ r with walk }]. *)
Definition regs_with_len (r : out_regs) (len : Z) : out_regs :=
  mk_out_regs len (reg_ch r) (reg_k0 r) (reg_walk r) (reg_crc r) (reg_avail r) (reg_out r).

Definition regs_with_ch (r : out_regs) (ch : Z) : out_regs :=
  mk_out_regs (reg_len r) ch (reg_k0 r) (reg_walk r) (reg_crc r) (reg_avail r) (reg_out r).

Definition regs_with_k0 (r : out_regs) (k0 : Z) : out_regs :=
  mk_out_regs (reg_len r) (reg_ch r) k0 (reg_walk r) (reg_crc r) (reg_avail r) (reg_out r).

Definition regs_with_walk (r : out_regs) (w : walk) : out_regs :=
  mk_out_regs (reg_len r) (reg_ch r) (reg_k0 r) w (reg_crc r) (reg_avail r) (reg_out r).

(** [Regs.write r n] (Output.lean:123-125): [n] copies of the run's byte written, for
    [n ≤ reg_len r] and [n ≤ reg_avail r] (bzlib.c:547-553, 615-619). *)
Definition regs_write (r : out_regs) (n : Z) : out_regs :=
  let '(out, crc) := emit (reg_out r) (reg_crc r) (reg_ch r) (out_to_nat n) in
  mk_out_regs (out_nat_sub (reg_len r) n) (reg_ch r) (reg_k0 r) (reg_walk r) crc
    (out_nat_sub (reg_avail r) n) out.

(** [smallLoop tt rnd nb fuel r] (Output.lean:130-161): the loop of the randomised fast path
    (bzlib.c:542-587) and of the small paths (bzlib.c:712-757, 761-801) from the top of its
    [while (True)] with the variables [r], for a block of [nb] bytes, [rnd] whether it is
    randomised, at most [fuel] passes. The variables where the C function returns, and whether
    it returns [True]. *)
Fixpoint small_loop (tt : list Z) (rnd : bool) (nb : Z) (fuel : nat) (r : out_regs) :
    out_regs * bool :=
  match fuel with
  | O => (r, false)
  | S fuel =>
      (* the inner loop, bzlib.c:544-554: the run, as far as the room goes *)
      let r := regs_write r (Z.min (reg_len r) (reg_avail r)) in
      if bool_decide (reg_avail r = 0) then (r, false)
      else if bool_decide (walk_used (reg_walk r) = nb + 1) then (r, false)
      else if bool_decide (walk_used (reg_walk r) > nb + 1) then (r, true)
      else
        (* a new run, bzlib.c:563-586 *)
        let r := regs_with_ch (regs_with_len r 1) (reg_k0 r) in
        let '(k1, w) := walk_next tt rnd (reg_walk r) in
        let r := regs_with_walk r w in
        if bool_decide (walk_used w = nb + 1) then small_loop tt rnd nb fuel r
        else if bool_decide (k1 ≠ reg_k0 r) then small_loop tt rnd nb fuel (regs_with_k0 r k1)
        else
          let r := regs_with_len r 2 in
          let '(k1, w) := walk_next tt rnd (reg_walk r) in
          let r := regs_with_walk r w in
          if bool_decide (walk_used w = nb + 1) then small_loop tt rnd nb fuel r
          else if bool_decide (k1 ≠ reg_k0 r) then small_loop tt rnd nb fuel (regs_with_k0 r k1)
          else
            let r := regs_with_len r 3 in
            let '(k1, w) := walk_next tt rnd (reg_walk r) in
            let r := regs_with_walk r w in
            if bool_decide (walk_used w = nb + 1) then small_loop tt rnd nb fuel r
            else if bool_decide (k1 ≠ reg_k0 r) then
              small_loop tt rnd nb fuel (regs_with_k0 r k1)
            else
              let '(k1, w) := walk_next tt rnd (reg_walk r) in
              let '(k0, w) := walk_next tt rnd w in
              small_loop tt rnd nb fuel
                (mk_out_regs (k1 + 4) (reg_ch r) k0 w (reg_crc r) (reg_avail r) (reg_out r))
  end.

(** [Output.Entry] (Output.lean:164-170): where [fast_loop] is entered. *)
Inductive out_entry := EntryTop | EntryOneLeft | EntryNewRun.

(** [fastLoop tt nb fuel e r] (Output.lean:174-213): the loop of the plain fast path
    (bzlib.c:608-661), entered at [e] with the variables [r], for a block of [nb] bytes, at
    most [fuel] entries. The variables at [return_notr] (bzlib.c:663), and whether it returns
    [True] (bzlib.c:633-634). *)
Fixpoint fast_loop (tt : list Z) (nb : Z) (fuel : nat) (e : out_entry) (r : out_regs) :
    out_regs * bool :=
  match fuel with
  | O => (r, false)
  | S fuel =>
      match e with
      | EntryTop =>
          if bool_decide (reg_len r > 0) then
            (* bzlib.c:612-620: all of the run but its last byte *)
            let r := regs_write r (Z.min (out_nat_sub (reg_len r) 1) (reg_avail r)) in
            if bool_decide (reg_avail r = 0) then (r, false)
            else fast_loop tt nb fuel EntryOneLeft r
          else fast_loop tt nb fuel EntryNewRun r
      | EntryOneLeft =>
          (* bzlib.c:621-630: the last byte, which does not change the length *)
          if bool_decide (reg_avail r = 0) then (regs_with_len r 1, false)
          else
            let '(out, crc) := emit (reg_out r) (reg_crc r) (reg_ch r) 1 in
            fast_loop tt nb fuel EntryNewRun
              (mk_out_regs (reg_len r) (reg_ch r) (reg_k0 r) (reg_walk r) crc
                 (out_nat_sub (reg_avail r) 1) out)
      | EntryNewRun =>
          if bool_decide (walk_used (reg_walk r) > nb + 1) then (r, true)
          else if bool_decide (walk_used (reg_walk r) = nb + 1) then (regs_with_len r 0, false)
          else
            (* a new run, bzlib.c:640-660 *)
            let r := regs_with_ch r (reg_k0 r) in
            let '(k1, w) := walk_next tt false (reg_walk r) in
            let r := regs_with_walk r w in
            if bool_decide (k1 ≠ reg_k0 r) then
              fast_loop tt nb fuel EntryOneLeft (regs_with_k0 r k1)
            else if bool_decide (walk_used w = nb + 1) then fast_loop tt nb fuel EntryOneLeft r
            else
              let r := regs_with_len r 2 in
              let '(k1, w) := walk_next tt false (reg_walk r) in
              let r := regs_with_walk r w in
              if bool_decide (walk_used w = nb + 1) then fast_loop tt nb fuel EntryTop r
              else if bool_decide (k1 ≠ reg_k0 r) then
                fast_loop tt nb fuel EntryTop (regs_with_k0 r k1)
              else
                let r := regs_with_len r 3 in
                let '(k1, w) := walk_next tt false (reg_walk r) in
                let r := regs_with_walk r w in
                if bool_decide (walk_used w = nb + 1) then fast_loop tt nb fuel EntryTop r
                else if bool_decide (k1 ≠ reg_k0 r) then
                  fast_loop tt nb fuel EntryTop (regs_with_k0 r k1)
                else
                  let '(k1, w) := walk_next tt false (reg_walk r) in
                  let '(k0, w) := walk_next tt false w in
                  fast_loop tt nb fuel EntryTop
                    (mk_out_regs (k1 + 4) (reg_ch r) k0 w (reg_crc r) (reg_avail r) (reg_out r))
      end
  end.

(** [State.save o r] (Output.lean:216-217): [o] with the registers [r] saved
    (bzlib.c:669-679). *)
Definition out_save (o : out_state) (r : out_regs) : out_state :=
  mk_out_state (out_tt o) (out_randomised o) (out_nblock o) (reg_walk r) (reg_k0 r) (reg_len r)
    (reg_ch r) (reg_crc r) (out_stored_crc o).

(** [run small o avail] (Output.lean:222-232), the Oracle function of
    [unRLE_obuf_to_output_FAST] ([small = false]) and [unRLE_obuf_to_output_SMALL]
    ([small = true]): one call of the output loop on the block [o], with [avail] bytes of room.
    A randomised block takes [small_loop] in either mode. *)
Definition output_run (small : bool) (o : out_state) (avail : Z) : out_result :=
  let r := mk_out_regs (out_state_out_len o) (out_state_out_ch o) (out_k0 o) (out_walk o)
             (out_crc o) avail [] in
  if small || out_randomised o then
    let '(r, corrupt) :=
      small_loop (out_tt o) (out_randomised o) (out_nblock o) (out_to_nat (out_nblock o + 4)) r in
    mk_out_result (out_save o r) (reg_out r) (reg_avail r) corrupt
  else
    let '(r, corrupt) :=
      fast_loop (out_tt o) (out_nblock o) (out_to_nat (3 * out_nblock o + 12)) EntryTop r in
    if corrupt then mk_out_result o [] avail corrupt
    else mk_out_result (out_save o r) (reg_out r) (reg_avail r) corrupt.

(** * Facts for the proofs *)

Lemma out_nat_sub_le (a b : Z) : b ≤ a → out_nat_sub a b = a - b.
Proof. intros. unfold out_nat_sub. lia. Qed.

Lemma out_to_nat_eq (z : Z) : out_to_nat z = Z.to_nat z.
Proof.
  destruct z as [|p|p]; [reflexivity| |reflexivity]. unfold out_to_nat, Z.to_nat.
  induction p as [|p IH] using Pos.peano_ind; [reflexivity|].
  rewrite Pos.iter_succ, Pos2Nat.inj_succ, IH. reflexivity.
Qed.

(** [out_get] is the stdlib's [nth] with default 0, which VST's [Znth] unfolds to on an index
    that is not negative. *)
Lemma out_get_nth (l : list Z) (i : Z) : out_get l i = nth (Z.to_nat i) l 0.
Proof. unfold out_get. rewrite out_to_nat_eq. reflexivity. Qed.

(** ... and std++'s lookup, where it finds an entry. *)
Lemma out_get_lookup (l : list Z) (i x : Z) : l !! Z.to_nat i = Some x → out_get l i = x.
Proof.
  rewrite out_get_nth. generalize (Z.to_nat i) as n. revert x.
  induction l as [|y l IH]; intros x [|n] H; simpl in *; try discriminate.
  - congruence.
  - apply IH. exact H.
Qed.

(** ** The writes *)

(** The CRC after one more byte [ch], taken first or last. *)
Lemma apb_crc_loop_first ch n crc :
  apb_crc_loop ch n (crc_update_byte crc ch) = crc_update_byte (apb_crc_loop ch n crc) ch.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

(** The two equations of the Lean's [emit] (Block.lean:115-116): no byte, and one byte pushed
    and folded into the CRC before the other [n]. *)
Lemma emit_0 out crc ch : emit out crc ch 0 = (out, crc).
Proof. unfold emit. simpl. rewrite app_nil_r. reflexivity. Qed.

Lemma emit_S out crc ch n :
  emit out crc ch (S n) = emit (out ++ [ch]) (crc_update_byte crc ch) ch n.
Proof. unfold emit. rewrite apb_crc_loop_first, <- app_assoc. reflexivity. Qed.

Lemma regs_write_len r n :
  n ≤ reg_len r → reg_len (regs_write r n) = reg_len r - n.
Proof.
  intros. unfold regs_write.
  destruct (emit (reg_out r) (reg_crc r) (reg_ch r) (out_to_nat n)).
  apply out_nat_sub_le. lia.
Qed.

Lemma regs_write_avail r n :
  n ≤ reg_avail r → reg_avail (regs_write r n) = reg_avail r - n.
Proof.
  intros. unfold regs_write.
  destruct (emit (reg_out r) (reg_crc r) (reg_ch r) (out_to_nat n)).
  apply out_nat_sub_le. lia.
Qed.

(** After [j] passes of a C loop that writes [ch] and updates the CRC once per pass, the bytes
    are [out ++ replicate j ch] and the CRC is [apb_crc_loop ch j crc]: [regs_write r j]. *)
Lemma regs_write_out r n :
  reg_out (regs_write r n) = reg_out r ++ replicate (Z.to_nat n) (reg_ch r).
Proof. unfold regs_write, emit. rewrite out_to_nat_eq. reflexivity. Qed.

Lemma regs_write_crc r n :
  reg_crc (regs_write r n) = apb_crc_loop (reg_ch r) (Z.to_nat n) (reg_crc r).
Proof. unfold regs_write, emit. rewrite out_to_nat_eq. reflexivity. Qed.

(** ** The walk *)

Lemma walk_next_used tt rnd w : walk_used (walk_next tt rnd w).2 = walk_used w + 1.
Proof.
  unfold walk_next. destruct rnd; [|reflexivity].
  destruct (rand_next (walk_rand w)). reflexivity.
Qed.

Lemma walk_next_t_pos tt rnd w :
  walk_t_pos (walk_next tt rnd w).2 = Z.shiftr (out_get tt (walk_t_pos w)) 8.
Proof.
  unfold walk_next. destruct rnd; [|reflexivity].
  destruct (rand_next (walk_rand w)). reflexivity.
Qed.

(** A step of a plain walk leaves the mask's state alone. *)
Lemma walk_next_rand_plain tt w : walk_rand (walk_next tt false w).2 = walk_rand w.
Proof. reflexivity. Qed.

(** The byte a step reads is a byte, whatever [tt] holds. *)
Lemma walk_next_byte tt rnd w : 0 ≤ (walk_next tt rnd w).1 < 256.
Proof.
  assert (Hk : 0 ≤ Z.land (out_get tt (walk_t_pos w)) 0xff < 2 ^ 8).
  { replace 0xff with (Z.ones 8) by reflexivity. rewrite Z.land_ones by lia.
    apply Z.mod_pos_bound. lia. }
  unfold walk_next. destruct rnd.
  - destruct (rand_next (walk_rand w)) as [[|] s]; cbv beta iota zeta delta [fst].
    + pose proof (crc_lxor_range 8 _ 1 ltac:(lia) Hk ltac:(lia)). lia.
    + lia.
  - cbv beta iota zeta delta [fst]. lia.
Qed.

(** ** The mask *)

Lemma rand_nums_length : length rand_nums = 512%nat.
Proof. reflexivity. Qed.

(** Every entry of [BZ2_rNums] is in [50, 999], so [rand_next] reloads [rNToGo] with a
    positive number and its [Nat] subtraction does not go below 0 while [rand_t_pos] is in
    [0, 512). *)
Lemma rand_nums_range (i : Z) : 0 ≤ i < 512 → 50 ≤ out_get rand_nums i ≤ 999.
Proof.
  intros Hi. rewrite out_get_nth.
  assert (Hall : forallb (λ x, (50 <=? x) && (x <=? 999)) rand_nums = true) by reflexivity.
  rewrite forallb_forall in Hall.
  assert (Hin : In (nth (Z.to_nat i) rand_nums 0) rand_nums).
  { apply nth_In. rewrite rand_nums_length. lia. }
  apply Hall in Hin. apply andb_true_iff in Hin as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.

(** From [0 ≤ rand_t_pos < 512] and [0 ≤ rand_n_to_go], a step of the mask stays there, and
    its [Nat] subtraction is the [Z] one. *)
Lemma rand_next_range s :
  0 ≤ rand_t_pos s < 512 → 0 ≤ rand_n_to_go s →
  0 ≤ rand_t_pos (rand_next s).2 < 512 ∧ 0 ≤ rand_n_to_go (rand_next s).2.
Proof.
  intros Ht Hn. pose proof (rand_nums_range (rand_t_pos s) Ht) as Hr.
  unfold rand_next. set (x := out_get rand_nums (rand_t_pos s)) in *. clearbody x.
  destruct (bool_decide (rand_n_to_go s = 0)); cbn - [out_nat_sub].
  - destruct (bool_decide (rand_t_pos s + 1 = 512)) eqn:E; cbn - [out_nat_sub].
    + unfold out_nat_sub. lia.
    + apply bool_decide_eq_false in E. unfold out_nat_sub. lia.
  - unfold out_nat_sub. lia.
Qed.
