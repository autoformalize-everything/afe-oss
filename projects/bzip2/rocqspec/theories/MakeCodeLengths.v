(** The Rocq copy of [Bzip2.Oracle.Compress.Huffman.makeCodeLengths]
    (oracle/Bzip2/Oracle/Compress/Huffman.lean:64-116, with its private [upHeap] and [downHeap],
    40-62), the Oracle function of [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148).

    [make_code_lengths F mx] is the Oracle function itself: [makeCodeLengths freq maxLen] with
    [F = freq] and [mx = maxLen], from the Oracle's initial arrays. The other definitions are its
    loops, one per loop of the C (and of the Oracle), each over the state it changes, so that a
    loop invariant can name the state after [k] passes (round 0's [ac_before], AssignCodes.v):
    - [mcl_init]: weights from the frequencies (huffman.c:79-80);
    - per round of the outer loop ([mcl_loop], huffman.c:82-147): [mcl_start] (84-89), the heap
      ([mcl_build], 91-96, with [mcl_upheap], [UPHEAP] at 33-42), the merges ([mcl_merge_loop],
      100-110, with [mcl_downheap], [DOWNHEAP] at 44-59), the lengths ([mcl_lens], 114-121,
      with [mcl_walk], 118), and if one is above [maxLen] the rescaling ([mcl_scale], 142-146).
    makeCodeLengths calls no other Oracle function (assignCodes, copied in AssignCodes.v, is
    called by its caller), so nothing here is shared with the other copies.

    Integers are [Z] where the Oracle has [Nat], and every operation is the Oracle's: [+], [/],
    [&&&], [|||], [<<<], [>>>] and [max] are [Z.add], [Z.div], [Z.land], [Z.lor], [Z.shiftl],
    [Z.shiftr] and [Z.max], which agree with the [Nat] ones on the values here, all at least 0
    from frequencies at least 0. In particular the Oracle neither wraps nor saturates: a merged
    weight (huffman.c:105) is [((w1 &&& 0xffffff00) + (w2 &&& 0xffffff00)) ||| (1 + max ...)] in
    unbounded integers, the masks dropping the bits of [w1] and [w2] from 2^32 up. The C does the
    same sum in [unsigned int] and stores it in an [Int32]: the two agree while the weights stay
    below 2^31, i.e. while the frequencies, 0 counted as 1, add up to less than 2^23; from there
    on (with two symbols or more) the C's root weight is negative, and its [UPHEAP] goes past the
    sentinel and never stops (huffman.c:37-40).

    Arrays are lists: [mcl_get l i] is Lean's [l[i]!] (0 past the end) and [mcl_set l i x] its
    [l.set! i x] (no change past the end); within the preconditions no index is past the end.
    The Oracle's [Nat] subtraction ([nHeap - 1], [i - 1]) is only done on values at least 1.

    The Oracle's loops have no fuel, and [makeCodeLengths] is a [partial def]. Here every loop is
    a [Fixpoint] over its number of passes: the counted loops run their count, and the others get
    a bound that is enough on every input the C accepts (each says why), checked by the fuzzer:
    - [UPHEAP] from [z], [Z.to_nat z] passes: [zz] halves each pass, and at [zz = 1] the loop
      stops at the sentinel ([weight[heap[0]] = weight[0] = 0], the weights being at least 0);
    - [DOWNHEAP] from 1 in a heap of [nh] entries, [Z.to_nat nh] passes: [zz] at least doubles
      each pass and stays at most [nh] (with [nh = 0], no pass is the loop's first [break]);
    - the merge loop from [nHeap] entries, [Z.to_nat nHeap] passes: each takes [nHeap] down by 1;
    - the walk to the root ([mcl_walk]), [length parent] steps: a node's parent is a node
      numbered higher, so the walk never visits a node twice;
    - the outer loop, [mcl_rounds] = 32 rounds. A round that rescales replaces each leaf's
      frequency [f] (the weight [>>> 8], at least 1) by [1 + f / 2], i.e. [f - 2] by
      [(f - 2) / 2] (rounded down), so after 31 rescalings every [f < 2^31] is 1 or 2, rescaling
      no longer changes anything, and every later round is the same as the 32nd. So on every
      input with [0 <= freq[i] < 2^31] (the C's precondition is [< 2^23], within 24 rounds)
      on which the Oracle (and the C) end, they end within 32 rounds, and [make_code_lengths]
      returns what they return. On the others ([maxLen] below the length that the weights 1 and
      2 give, at least ⌈log2 alphaSize⌉: no caller passes one) they loop forever, and
      [make_code_lengths] returns the lengths of the 33rd round.

    The file builds without a warning on Rocq 9.1.1 with std++ 1.12.0 (the VST track's versions,
    and the extraction's). Like AssignCodes.v it is plain Ltac, uses std++'s prelude only, and
    proves its list facts by induction rather than with std++'s [insert] lemmas; it has not been
    compiled on Rocq 9.3.0 with std++ dev (the RefinedC image) yet.

    trial/difffuzz/BZ2_hbMakeCodeLengths.c checks [make_code_lengths] against the Lean Oracle,
    through its extraction to OCaml (extraction/MakeCodeLengths.v). *)
From stdpp Require Import prelude.
Local Open Scope Z_scope.
Local Coercion Z.of_nat : nat >-> Z.

(** * Arrays *)

(** [l[i]!] of Lean: entry [i] of [l], 0 ([default] of [Nat]) past the end. *)
Definition mcl_get (l : list Z) (i : Z) : Z := default 0 (l !! Z.to_nat i).

(** [l.set! i x] of Lean: [l] with entry [i] replaced by [x], [l] itself past the end. *)
Definition mcl_set (l : list Z) (i x : Z) : list Z := <[Z.to_nat i := x]> l.

(** * The heap (huffman.c:33-59) *)

(** The [while] loop of [UPHEAP] (huffman.c:37-40; [upHeap], Huffman.lean:45-47) from position
    [zz], [tmp] being the node moving up, for at most [n] passes: the heap and [zz] it stops at.
    [zz / 2] is the C's [zz >> 1]. *)
Fixpoint mcl_up_loop (w : list Z) (tmp : Z) (n : nat) (heap : list Z) (zz : Z)
    : list Z * Z :=
  match n with
  | O => (heap, zz)
  | S n =>
      if bool_decide (mcl_get w tmp < mcl_get w (mcl_get heap (zz / 2)))
      then mcl_up_loop w tmp n (mcl_set heap zz (mcl_get heap (zz / 2))) (zz / 2)
      else (heap, zz)
  end.

(** [UPHEAP(z)] (huffman.c:33-42): [upHeap heap weight z] (Huffman.lean:41-48). *)
Definition mcl_upheap (heap w : list Z) (z : Z) : list Z :=
  let tmp := mcl_get heap z in
  let '(heap', zz) := mcl_up_loop w tmp (Z.to_nat z) heap z in
  mcl_set heap' zz tmp.

(** The loop of [DOWNHEAP] (huffman.c:48-57; [downHeap], Huffman.lean:55-61) from position [zz]
    in a heap of [nh] entries, [tmp] being the node moving down, for at most [n] passes: the
    heap and [zz] it stops at. [zz * 2] is the C's [zz << 1]. *)
Fixpoint mcl_down_loop (w : list Z) (nh tmp : Z) (n : nat) (heap : list Z) (zz : Z)
    : list Z * Z :=
  match n with
  | O => (heap, zz)
  | S n =>
      let yy := zz * 2 in
      if bool_decide (yy > nh) then (heap, zz) else
      let yy :=
        if bool_decide (yy < nh) &&
           bool_decide (mcl_get w (mcl_get heap (yy + 1)) < mcl_get w (mcl_get heap yy))
        then yy + 1 else yy in
      if bool_decide (mcl_get w tmp < mcl_get w (mcl_get heap yy)) then (heap, zz)
      else mcl_down_loop w nh tmp n (mcl_set heap zz (mcl_get heap yy)) yy
  end.

(** [DOWNHEAP(z)] (huffman.c:44-59): [downHeap heap weight nHeap z] (Huffman.lean:51-62). *)
Definition mcl_downheap (heap w : list Z) (nh z : Z) : list Z :=
  let tmp := mcl_get heap z in
  let '(heap', zz) := mcl_down_loop w nh tmp (Z.to_nat nh) heap z in
  mcl_set heap' zz tmp.

(** * One round: the tree (huffman.c:84-110) *)

(** The arrays and counters of a round (huffman.c:72-77; Huffman.lean:71, 76-80): node and heap
    entries numbered from 1, entry 0 a sentinel; [parent] 0 for none (the C's -1; node numbers
    start at 1, and the sentinel's parent, the C's -2, is never read). *)
Record mcl_state := MclState {
  ms_heap : list Z;
  ms_weight : list Z;
  ms_parent : list Z;
  ms_nheap : Z;
  ms_nnodes : Z;
}.

(** The start of a round from the weights [w] (huffman.c:84-89; Huffman.lean:76-81): [alphaSize]
    nodes, an empty heap, and new arrays [heap] and [parent] of zeros, as the Oracle makes them
    each round; [weight[0] = 0]. *)
Definition mcl_start (a : nat) (w : list Z) : mcl_state := {|
  ms_heap := replicate (a + 2) 0;
  ms_weight := mcl_set w 0 0;
  ms_parent := replicate (a * 2 + 2) 0;
  ms_nheap := 0;
  ms_nnodes := a;
|}.

(** One pass of the heap-building loop (huffman.c:91-96; Huffman.lean:82-85), for node [i]. *)
Definition mcl_build_step (st : mcl_state) (i : Z) : mcl_state :=
  let nh := ms_nheap st + 1 in
  let heap := mcl_set (ms_heap st) nh i in
  {| ms_heap := mcl_upheap heap (ms_weight st) nh;
     ms_weight := ms_weight st;
     ms_parent := ms_parent st;
     ms_nheap := nh;
     ms_nnodes := ms_nnodes st |}.

(** The first [k] passes, for nodes [1..k]: the state when the C's [i] reaches [k + 1]. *)
Fixpoint mcl_build (k : nat) (st : mcl_state) : mcl_state :=
  match k with
  | O => st
  | S k => mcl_build_step (mcl_build k st) (k + 1)
  end.

(** [ADDWEIGHTS(w1, w2)] (huffman.c:29-31; Huffman.lean:99-100): the weights in the bits from
    8 up, added, and in bits 0-7 one more than the greater depth. *)
Definition mcl_addweights (w1 w2 : Z) : Z :=
  Z.lor (Z.land w1 0xffffff00 + Z.land w2 0xffffff00)
        (1 + Z.max (Z.land w1 0xff) (Z.land w2 0xff)).

(** One pass of the merge loop (huffman.c:101-109; Huffman.lean:87-103): the two lightest nodes
    [n1] and [n2] leave the heap and get a new parent node, which goes in. Done only while
    [nHeap > 1], so [nh - 1] is the Oracle's [Nat] subtraction. *)
Definition mcl_merge_step (st : mcl_state) : mcl_state :=
  let w := ms_weight st in
  let heap := ms_heap st in
  let nh := ms_nheap st in
  let n1 := mcl_get heap 1 in
  let heap := mcl_set heap 1 (mcl_get heap nh) in
  let nh := nh - 1 in
  let heap := mcl_downheap heap w nh 1 in
  let n2 := mcl_get heap 1 in
  let heap := mcl_set heap 1 (mcl_get heap nh) in
  let nh := nh - 1 in
  let heap := mcl_downheap heap w nh 1 in
  let nn := ms_nnodes st + 1 in
  let parent := mcl_set (mcl_set (ms_parent st) n1 nn) n2 nn in
  let w := mcl_set w nn (mcl_addweights (mcl_get w n1) (mcl_get w n2)) in
  let nh := nh + 1 in
  let heap := mcl_set heap nh nn in
  {| ms_heap := mcl_upheap heap w nh;
     ms_weight := w;
     ms_parent := parent;
     ms_nheap := nh;
     ms_nnodes := nn |}.

(** The merge loop [while (nHeap > 1)] (huffman.c:100-110; Huffman.lean:86-103), for at most [n]
    passes. *)
Fixpoint mcl_merge (n : nat) (st : mcl_state) : mcl_state :=
  match n with
  | O => st
  | S n => if bool_decide (ms_nheap st > 1) then mcl_merge n (mcl_merge_step st) else st
  end.

(** The merge loop from [st]: a pass takes [nHeap] down by one, so [nHeap] passes are enough. A
    loop invariant can say that [mcl_merge_loop] of the current state is that of the first
    ([mcl_merge_loop_step]). *)
Definition mcl_merge_loop (st : mcl_state) : mcl_state :=
  mcl_merge (Z.to_nat (ms_nheap st)) st.

(** * One round: the lengths (huffman.c:114-121) *)

(** The walk [while (parent[k] >= 0) { k = parent[k]; j++; }] (huffman.c:118;
    Huffman.lean:108-110) from node [k] with [j] steps so far, for at most [n] more: the number
    of steps to the root. *)
Fixpoint mcl_walk (parent : list Z) (n : nat) (k j : Z) : Z :=
  match n with
  | O => j
  | S n =>
      if bool_decide (mcl_get parent k ≠ 0)
      then mcl_walk parent n (mcl_get parent k) (j + 1)
      else j
  end.

(** One pass of the length loop (huffman.c:115-121; Huffman.lean:105-112) for symbol [i]: its
    depth in the tree goes to [len[i - 1]], and [tooLong] is set if it is above [mx]. The state
    is [(len, tooLong)]. *)
Definition mcl_len_step (parent : list Z) (mx : Z) (st : list Z * bool) (i : Z)
    : list Z * bool :=
  let j := mcl_walk parent (length parent) i 0 in
  (mcl_set st.1 (i - 1) j, st.2 || bool_decide (j > mx)).

(** The first [k] passes, for symbols [1..k]: the state when the C's [i] reaches [k + 1]. *)
Fixpoint mcl_lens (parent : list Z) (mx : Z) (k : nat) (st : list Z * bool) : list Z * bool :=
  match k with
  | O => st
  | S k => mcl_len_step parent mx (mcl_lens parent mx k st) (k + 1)
  end.

(** * The rounds (huffman.c:79-147) *)

(** One pass of the weights' initialisation (huffman.c:79-80; Huffman.lean:72-73) for symbol
    [i]: [weight[i + 1] = (freq[i] == 0 ? 1 : freq[i]) << 8]. *)
Definition mcl_init_step (F : list Z) (w : list Z) (i : Z) : list Z :=
  mcl_set w (i + 1) (Z.shiftl (if bool_decide (mcl_get F i = 0) then 1 else mcl_get F i) 8).

(** The first [k] passes, for symbols [0..k-1]: the weights when the C's [i] reaches [k]. *)
Fixpoint mcl_init (F : list Z) (k : nat) (w : list Z) : list Z :=
  match k with
  | O => w
  | S k => mcl_init_step F (mcl_init F k w) k
  end.

(** One round of the outer loop (huffman.c:84-121; Huffman.lean:76-112) on the weights [w] and
    the lengths [len], for [a] symbols: the state after the merge loop, then the lengths and
    [tooLong]. *)
Definition mcl_round (a : nat) (mx : Z) (w len : list Z) : mcl_state * (list Z * bool) :=
  let st := mcl_merge_loop (mcl_build a (mcl_start a w)) in
  (st, mcl_lens (ms_parent st) mx a (len, false)).

(** One pass of the rescaling loop (huffman.c:142-146; Huffman.lean:114-115) for node [i]:
    [weight[i] = (1 + (weight[i] >> 8) / 2) << 8]. *)
Definition mcl_scale_step (w : list Z) (i : Z) : list Z :=
  mcl_set w i (Z.shiftl (1 + Z.shiftr (mcl_get w i) 8 / 2) 8).

(** The first [k] passes, for nodes [1..k]: the weights when the C's [i] reaches [k + 1]. *)
Fixpoint mcl_scale (k : nat) (w : list Z) : list Z :=
  match k with
  | O => w
  | S k => mcl_scale_step (mcl_scale k w) (k + 1)
  end.

(** The outer loop [while (True)] (huffman.c:82-147; the [repeat] of Huffman.lean:75-115) from
    the weights [w] and the lengths [len], for [a] symbols, for at most [n] more rounds after
    this one: a round, then, if no length is above [mx], its lengths (huffman.c:123: the C's
    [len] when it returns); otherwise the leaf weights are rescaled (huffman.c:142-146) and the
    loop goes on. After the last round its lengths, whatever [tooLong]. *)
Fixpoint mcl_loop (a : nat) (mx : Z) (n : nat) (w len : list Z) : list Z :=
  let '(st, (len', too_long)) := mcl_round a mx w len in
  match n with
  | O => len'
  | S n => if too_long then mcl_loop a mx n (mcl_scale a (ms_weight st)) len' else len'
  end.

(** The rounds after the first that [make_code_lengths] runs at most: see the header. *)
Definition mcl_rounds : nat := 32.

(** [makeCodeLengths freq maxLen] of the Lean Oracle (Huffman.lean:69-116), with [F = freq] and
    [mx = maxLen]: [alphaSize = length F] symbols; the weights [mcl_init] writes into
    [alphaSize * 2 + 2] zeros, and the lengths [alphaSize] zeros, as the Oracle starts them. *)
Definition make_code_lengths (F : list Z) (mx : Z) : list Z :=
  let a := length F in
  mcl_loop a mx mcl_rounds (mcl_init F a (replicate (a * 2 + 2) 0)) (replicate a 0).

(** * Facts about the arrays

    Proved by induction on the list rather than from std++'s [insert] lemmas, whose statements
    differ between std++ 1.12 and dev (rocqspec/README.md, "Rocq versions"). *)

(** [mcl_get] is Stdlib's [nth] with default 0, which VST's [Znth] unfolds to for [0 <= i]. *)
Lemma mcl_get_nth l i : mcl_get l i = nth (Z.to_nat i) l 0.
Proof.
  unfold mcl_get. generalize (Z.to_nat i) as n. clear i.
  induction l as [|x l IH]; intros [|n]; simpl; first [done | apply IH].
Qed.

Lemma mcl_get_lookup l i x : l !! Z.to_nat i = Some x → mcl_get l i = x.
Proof. unfold mcl_get. intros ->. reflexivity. Qed.

Lemma mcl_set_length l i x : length (mcl_set l i x) = length l.
Proof. unfold mcl_set. apply length_insert. Qed.

Lemma mcl_get_set_eq l i x : (Z.to_nat i < length l)%nat → mcl_get (mcl_set l i x) i = x.
Proof.
  unfold mcl_get, mcl_set. generalize (Z.to_nat i) as n. clear i.
  induction l as [|y l IH]; intros [|n] ?; simpl in *; first [lia | done | apply IH; lia].
Qed.

Lemma mcl_get_set_ne l i j x :
  0 ≤ i → 0 ≤ j → i ≠ j → mcl_get (mcl_set l i x) j = mcl_get l j.
Proof.
  intros Hi Hj Hij. unfold mcl_get, mcl_set.
  assert (Z.to_nat i ≠ Z.to_nat j) as Hn by lia. revert Hn.
  generalize (Z.to_nat i) as n. generalize (Z.to_nat j) as m. clear.
  induction l as [|y l IH]; intros m n ?; destruct n, m; simpl;
    first [done | lia | apply IH; lia].
Qed.

(** The Oracle's new arrays ([heap] and [parent] each round) read 0 everywhere. *)
Lemma mcl_get_replicate n i : mcl_get (replicate n 0) i = 0.
Proof.
  unfold mcl_get. generalize (Z.to_nat i) as k. clear i.
  induction n as [|n IH]; intros [|k]; simpl; first [done | apply IH].
Qed.

(** * Facts for the loop invariants *)

Lemma mcl_build_succ k st : mcl_build (k + 1) st = mcl_build_step (mcl_build k st) (k + 1).
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma mcl_lens_succ parent mx k st :
  mcl_lens parent mx (k + 1) st = mcl_len_step parent mx (mcl_lens parent mx k st) (k + 1).
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma mcl_init_succ F k w : mcl_init F (k + 1) w = mcl_init_step F (mcl_init F k w) k.
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma mcl_scale_succ k w : mcl_scale (k + 1) w = mcl_scale_step (mcl_scale k w) (k + 1).
Proof. rewrite Nat.add_1_r. reflexivity. Qed.

(** A merge pass takes [nHeap] down by one. *)
Lemma mcl_merge_step_nheap st : ms_nheap (mcl_merge_step st) = ms_nheap st - 1.
Proof. unfold mcl_merge_step. simpl. lia. Qed.

Lemma mcl_merge_step_nnodes st : ms_nnodes (mcl_merge_step st) = ms_nnodes st + 1.
Proof. reflexivity. Qed.

(** The merge loop's invariant: while [nHeap > 1], the loop from the state after a pass is the
    loop from the state before it. *)
Lemma mcl_merge_loop_step st :
  ms_nheap st > 1 → mcl_merge_loop st = mcl_merge_loop (mcl_merge_step st).
Proof.
  intros H. unfold mcl_merge_loop. rewrite mcl_merge_step_nheap.
  replace (Z.to_nat (ms_nheap st)) with (S (Z.to_nat (ms_nheap st - 1))) by lia.
  simpl. rewrite bool_decide_true by done. reflexivity.
Qed.

(** When the loop ends ([nHeap <= 1]), its state is the result. *)
Lemma mcl_merge_loop_done st : ms_nheap st ≤ 1 → mcl_merge_loop st = st.
Proof.
  intros H. unfold mcl_merge_loop.
  destruct (Z.to_nat (ms_nheap st)); simpl; [done|].
  rewrite bool_decide_false by lia. reflexivity.
Qed.

(** The outer loop's invariant: a round with [tooLong] set is followed by the rest of the loop
    from the rescaled weights; one without returns its lengths. *)
Lemma mcl_loop_succ a mx n w len :
  mcl_loop a mx (S n) w len =
    let '(st, (len', too_long)) := mcl_round a mx w len in
    if too_long then mcl_loop a mx n (mcl_scale a (ms_weight st)) len' else len'.
Proof. reflexivity. Qed.
