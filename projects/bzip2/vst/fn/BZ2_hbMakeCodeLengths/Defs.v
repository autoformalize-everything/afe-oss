(** What the VST proof of [BZ2_hbMakeCodeLengths] (upstream/huffman.c:63-148) shares between its
    files: the type context of the body, the loops of the body proved in their own files
    (Down.v, Up.v, Merge.v, Lens.v, Scale.v; Weights.v and Build.v define theirs), how a C array
    holds a list of the Rocq copy, the [Int32] facts, and the loop invariants' facts, each
    bundled in a record.

    The proof is split so that each loop is checked on its own; Verif.v puts the pieces
    together. A piece is a [semax] about a statement of the Clight body, taken out of
    [f_BZ2_hbMakeCodeLengths] itself by matching (so it is that statement, not a copy), in the
    type context [start_function] leaves: [mcl_Delta Delta_specs]. *)
Require Import VST.floyd.proofauto.
Require Import Bzip2VST.Clight.huffman_env.
From Bzip2Spec Require Import MakeCodeLengths.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.bridge.
Require Import Bzip2VST.Fn.BZ2_hbMakeCodeLengths.Spec.

(** * The type context

    [BZ2_hbMakeCodeLengths] calls no function of its [Gprog], so [start_function] proves its
    body in the context of [semax_body Vprog nil] (VST's [leaf_function], floyd/semax_tactics.v)
    and then makes [Delta_specs] a variable. *)
Definition mcl_Delta (DS : Maps.PTree.t funspec) : tycontext :=
  with_Delta_specs DS (func_tycontext f_BZ2_hbMakeCodeLengths Vprog nil nil).

(** * Statements of the body *)

(** The loop of the first [DOWNHEAP(1)] of the merge loop (huffman.c:101, 48-57). *)
Definition down1_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with context [Sloop (Ssequence Sskip (Ssequence (Sset _yy ?e) ?r)) ?inc] =>
    exact (Sloop (Ssequence Sskip (Ssequence (Sset _yy e) r)) inc) end).

(** The loop of the second [DOWNHEAP(1)] (huffman.c:102, 48-57). *)
Definition down2_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with context [Sloop (Ssequence Sskip (Ssequence (Sset _yy__1 ?e) ?r)) ?inc] =>
    exact (Sloop (Ssequence Sskip (Ssequence (Sset _yy__1 e) r)) inc) end).

(** The loop of the [UPHEAP(nHeap)] of the merge loop (huffman.c:109, 37-40). *)
Definition up3_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with context [Sloop (Ssequence (Ssequence (Sset _t'9 ?e) ?r) ?r2) ?inc] =>
    exact (Sloop (Ssequence (Ssequence (Sset _t'9 e) r) r2) inc) end).

(** The body of the merge loop [while (nHeap > 1)] (huffman.c:101-109). *)
Definition merge_body : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with
  | context [Swhile (Ebinop Ogt (Etempvar _nHeap tint) (Econst_int (Int.repr 1) tint) tint) ?body] =>
    exact body end).

(** The loop of the lengths (huffman.c:115-121), after its [i = 1]. *)
Definition lens_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with
  | context [Sloop (Ssequence ?c (Ssequence (Sset _j (Econst_int (Int.repr 0) tint)) ?r)) ?inc] =>
    exact (Sloop (Ssequence c (Ssequence (Sset _j (Econst_int (Int.repr 0) tint)) r)) inc) end).

(** The loop of the rescaling (huffman.c:142-146), after its [i = 1]. *)
Definition scale_loop : statement := ltac:(
  let b := eval cbv delta [f_BZ2_hbMakeCodeLengths fn_body] beta iota in
    (fn_body f_BZ2_hbMakeCodeLengths) in
  lazymatch b with
  | context [Sloop (Ssequence ?c (Ssequence (Ssequence (Sset _t'6 ?e) ?r) ?r2)) ?inc] =>
    exact (Sloop (Ssequence c (Ssequence (Ssequence (Sset _t'6 e) r) r2)) inc) end).

(** * C arrays and the copy's lists *)

(** Entries [lo..hi] of the C array [c] hold those of the copy's list [o]. *)
Definition agree (lo hi : Z) (c : list val) (o : list Z) : Prop :=
  forall i, lo <= i <= hi -> @Znth val Vundef i c = Vint (Int.repr (mcl_get o i)).

Lemma agree_get lo hi c o i :
  agree lo hi c o -> lo <= i <= hi -> @Znth val Vundef i c = Vint (Int.repr (mcl_get o i)).
Proof. intros H Hi. apply H. exact Hi. Qed.

Lemma agree_sub lo hi lo' hi' c o :
  agree lo hi c o -> lo <= lo' -> hi' <= hi -> agree lo' hi' c o.
Proof. intros H H1 H2 i Hi. apply H. lia. Qed.

Lemma agree_upd lo hi lo' hi' c o i x :
  agree lo hi c o -> 0 <= lo' -> hi' < Zlength c -> 0 <= i < Zlength c ->
  (Z.to_nat i < length o)%nat ->
  (forall j, lo' <= j <= hi' -> j <> i -> lo <= j <= hi) ->
  agree lo' hi' (upd_Znth i c (Vint (Int.repr x))) (mcl_set o i x).
Proof.
  intros H Hlo Hhi Hi Hl Hr j Hj. destruct (Z.eq_dec j i) as [->|Hne].
  - rewrite upd_Znth_same by lia. rewrite mcl_get_set_eq by exact Hl. reflexivity.
  - rewrite upd_Znth_diff by lia. rewrite mcl_get_set_ne by lia. apply H, Hr; assumption.
Qed.

(** The C's [parent] holds the copy's, with -1 for none where the copy has 0. *)
Definition cpar (x : Z) : Z := if x =? 0 then -1 else x.

Definition pagree (lo hi : Z) (c : list val) (o : list Z) : Prop :=
  forall i, lo <= i <= hi -> @Znth val Vundef i c = Vint (Int.repr (cpar (mcl_get o i))).

Lemma Znth_ints l i : 0 <= i < Zlength l -> Znth i (ints l) = Vint (Int.repr (Znth i l)).
Proof.
  intros. unfold ints. rewrite Znth_map by (rewrite Zlength_map; lia).
  rewrite Znth_map by lia. reflexivity.
Qed.

(** * [Int32] arithmetic on the values the C computes with *)

Lemma lt_repr_eq x y :
  Int.min_signed <= x <= Int.max_signed -> Int.min_signed <= y <= Int.max_signed ->
  Int.lt (Int.repr x) (Int.repr y) = (x <? y).
Proof.
  intros Hx Hy. unfold Int.lt. rewrite !Int.signed_repr by lia.
  destruct (zlt x y); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

(** A left shift of an [int] whose result fits: [Int.shl] is the C's [<<] (C11 6.5.7p4 makes it
    undefined otherwise; Clight wraps, so the bound is proved where the shift is). *)
Lemma shl_repr x n :
  0 <= x <= Int.max_unsigned -> 0 <= n < 32 ->
  Int.shl (Int.repr x) (Int.repr n) = Int.repr (Z.shiftl x n).
Proof. intros. unfold Int.shl. rewrite !Int.unsigned_repr by rep_lia. reflexivity. Qed.

(** The C's [x << n] for an [int] [x >= 0] whose product [x * 2 ^ n] fits in an [int] (C11
    6.5.7p4; Clight defines [<<] on [int] as wrapping, so VST does not check it). Each shift of
    the body is turned into a product through this lemma, its bound given by that shift's
    [_shift_fits] lemma ([down_shift_fits], Down.v; [scale_shift_fits], Scale.v;
    [init_shift_fits], Weights.v). *)
Lemma shl_fits x n :
  0 <= x -> 0 <= n < 32 -> x * 2 ^ n <= Int.max_signed ->
  Int.shl (Int.repr x) (Int.repr n) = Int.repr (x * 2 ^ n).
Proof.
  intros Hx Hn Hf. assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (x <= x * 2 ^ n) by nia.
  rewrite shl_repr by rep_lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma shr_repr x n :
  0 <= x <= Int.max_signed -> 0 <= n < 32 ->
  Int.shr (Int.repr x) (Int.repr n) = Int.repr (Z.shiftr x n).
Proof.
  intros. unfold Int.shr. rewrite Int.signed_repr by rep_lia.
  rewrite Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma divs2_repr x :
  0 <= x <= Int.max_signed -> Int.divs (Int.repr x) (Int.repr 2) = Int.repr (x / 2).
Proof.
  intros. unfold Int.divs. rewrite !Int.signed_repr by rep_lia.
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

(** * The merge loop's invariant (huffman.c:100-110)

    [st] is the copy's state after some passes of [mcl_merge] from [stb], the state the heap
    build leaves; [hc], [wc], [pc] are the C's [heap], [weight] and [parent]. [w] is the round's
    weights, whose leaves the merge loop does not change. *)
Record merge_ok (F w : list Z) (stb st : mcl_state) (hc wc pc : list val) : Prop := {
  mo_loop : mcl_merge_loop st = mcl_merge_loop stb;
  mo_nheap : 1 <= ms_nheap st <= Zlength F;
  mo_sum : ms_nheap st + ms_nnodes st = 2 * Zlength F;
  mo_heap : heap_ok (ms_heap st) (ms_nheap st) (ms_nnodes st);
  mo_weights : weights_ok (ms_weight st) (ms_nnodes st);
  mo_parent : parent_ok (ms_parent st) (ms_nnodes st);
  mo_leaves : forall j, 1 <= j <= Zlength F -> mcl_get (ms_weight st) j = mcl_get w j;
  mo_hlen : length (ms_heap st) = (length F + 2)%nat;
  mo_wlen : length (ms_weight st) = (length F * 2 + 2)%nat;
  mo_plen : length (ms_parent st) = (length F * 2 + 2)%nat;
  mo_hc : agree 0 (Zlength F) hc (ms_heap st);
  mo_wc : agree 0 (ms_nnodes st) wc (ms_weight st);
  mo_pc : pagree 1 (ms_nnodes st) pc (ms_parent st);
  mo_hcl : Zlength hc = 260;
  mo_wcl : Zlength wc = 516;
  mo_pcl : Zlength pc = 516
}.

Definition merge_inv (F : list Z) (mx : Z) (w : list Z) (stb : mcl_state) (shl shf : share)
    (lc : list val) (lenp freqp v_heap v_weight v_parent : val) : environ -> mpred :=
  EX st : mcl_state, EX hc : list val, EX wc : list val, EX pc : list val,
    PROP (merge_ok F w stb st hc wc pc)
    LOCAL (temp _nHeap (Vint (Int.repr (ms_nheap st)));
           temp _nNodes (Vint (Int.repr (ms_nnodes st)));
           lvar _parent (tarray tint 516) v_parent; lvar _weight (tarray tint 516) v_weight;
           lvar _heap (tarray tint 260) v_heap; temp _len lenp; temp _freq freqp;
           temp _alphaSize (Vint (Int.repr (Zlength F))); temp _maxLen (Vint (Int.repr mx)))
    SEP (data_at Tsh (tarray tint 516) pc v_parent; data_at Tsh (tarray tint 516) wc v_weight;
         data_at Tsh (tarray tint 260) hc v_heap; data_at shl (tarray tuchar (Zlength F)) lc lenp;
         data_at shf (tarray tint (Zlength F)) (ints F) freqp).

(** * [DOWNHEAP(1)] (huffman.c:44-59)

    Before its loop: the heap [h] of [nh] entries (the C's [nHeap], already decremented), node
    [tmp] taken from its top, [nn] nodes with weights [w]. *)
Record down_pre (F w : list Z) (nn nh tmp : Z) (h : list Z) (hc wc : list val) : Prop := {
  dp_A : Zlength F <= 258;
  dp_nh : 0 <= nh < Zlength F;
  dp_nn : 0 <= nn < 516;
  dp_tmp : 1 <= tmp <= nn;
  dp_heap : heap_ok h nh nn;
  dp_hlen : length h = (length F + 2)%nat;
  dp_hc : agree 0 (Zlength F) hc h;
  dp_hcl : Zlength hc = 260;
  dp_w : weights_ok w nn;
  dp_wlen : (Z.to_nat nn < length w)%nat;
  dp_wc : agree 0 nn wc w;
  dp_wcl : Zlength wc = 516
}.

(** After it: the heap and position [R] of the copy's loop ([mcl_down_loop]). *)
Record down_post (F : list Z) (nn nh : Z) (R : list Z * Z) (hc : list val) : Prop := {
  dq_hc : agree 0 (Zlength F) hc (fst R);
  dq_heap : heap_ok (fst R) nh nn;
  dq_zz : 1 <= (snd R) <= Z.max 1 nh;
  dq_hlen : length (fst R) = (length F + 2)%nat;
  dq_hcl : Zlength hc = 260
}.

(** * [UPHEAP(nHeap)] in the merge loop (huffman.c:33-42, 109)

    Before its loop: the heap [h] of [nh] entries, whose last, [h[nh]], is the new node
    [tmp = nn]; weights [w] of the nodes [0..nn]. *)
Record up_pre (F w : list Z) (nn nh : Z) (h : list Z) (hc wc : list val) : Prop := {
  up_A : Zlength F <= 258;
  up_nh : 1 <= nh <= Zlength F;
  up_nn : 1 <= nn < 516;
  up_heap : heap_ok h nh nn;
  up_hlen : length h = (length F + 2)%nat;
  up_hc : agree 0 (Zlength F) hc h;
  up_hcl : Zlength hc = 260;
  up_w : weights_ok w nn;
  up_wc : agree 0 nn wc w;
  up_wcl : Zlength wc = 516
}.

Record up_post (F : list Z) (nn nh : Z) (R : list Z * Z) (hc : list val) : Prop := {
  uq_hc : agree 0 (Zlength F) hc (fst R);
  uq_heap : heap_ok (fst R) nh nn;
  uq_zz : 1 <= (snd R) <= nh;
  uq_hlen : length (fst R) = (length F + 2)%nat;
  uq_hcl : Zlength hc = 260
}.

(** When the merged weight is [2 ^ 31] or more, the C's [weight[nn]] is negative (an [unsigned]
    above [Int32]'s range, converted, huffman.c:105) and the other nodes' are not. *)
Record up_doomed (F : list Z) (nn nh : Z) (hc wc : list val) : Prop := {
  ud_A : Zlength F <= 258;
  ud_nh : 1 <= nh <= Zlength F;
  ud_nn : 1 <= nn < 516;
  ud_heap : forall p, 0 <= p < nh -> exists q, 0 <= q < nn /\ @Znth val Vundef p hc = Vint (Int.repr q);
  ud_hcl : Zlength hc = 260;
  ud_wc : forall q, 0 <= q < nn -> exists x, 0 <= x <= Int.max_signed /\ @Znth val Vundef q wc = Vint (Int.repr x);
  ud_neg : exists x, Int.max_signed < x <= Int.max_unsigned /\ @Znth val Vundef nn wc = Vint (Int.repr x);
  ud_wcl : Zlength wc = 516
}.
