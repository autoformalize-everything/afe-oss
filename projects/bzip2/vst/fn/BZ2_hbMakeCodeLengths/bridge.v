(** The Rocq copy of the Oracle function, [Bzip2Spec.MakeCodeLengths]
    (rocqspec/theories/MakeCodeLengths.v), in the terms the VST proof (Verif.v) works with. Kept
    in its own file, without VST's separation logic, because std++ and VST both define [!!].

    Verif.v relates each C array to a list of the copy by [mcl_get] (the copy's [l[i]!]), so most
    of what it needs here is one equation per pass of each loop of the copy, in the form the C's
    loop takes it: [up_loop_go] and [up_loop_stop] for [UPHEAP] (huffman.c:37-40),
    [down_loop_out], [down_loop_stop] and [down_loop_go] for [DOWNHEAP] (huffman.c:48-57),
    [walk_go] and [walk_stop] for the walk to the root (huffman.c:118), [mcl_merge_step_eq] for a
    pass of the merge loop (huffman.c:101-109), [mcl_loop_done] and [mcl_loop_again] for the outer
    loop (huffman.c:123). The rest:
    - [leaf_ok]: what a leaf's weight is in round [k] of the outer loop: [c * 256] with
      [1 <= c <= 1 + 2 ^ (32 - k)]. One rescaling (huffman.c:142-146) halves the bound
      ([leaf_ok_scale]), so after the copy's last round ([mcl_rounds] = 32 rounds after the first)
      every [c] is 1 or 2, and rescaling changes nothing any more ([leaf_ok_stable]);
    - [mcl_scale_get]: the weights after the rescaling loop;
    - the bounds that keep the C's [Int32] weights equal to the copy's ([leaf_ok_bounds],
      [addweights_bounds]). *)
From stdpp Require Import prelude.
From Stdlib Require Import Zbitwise.
From VST.zlist Require Import sublist list_solver.
From Bzip2Spec Require Import MakeCodeLengths.
Local Open Scope Z_scope.

(** * Arrays *)

(** [mcl_get] is VST's [Znth] at an index at least 0. *)
Lemma mcl_get_Znth (l : list Z) i : 0 <= i -> mcl_get l i = Znth i l.
Proof.
  intros Hi. rewrite mcl_get_nth. unfold Znth. destruct (Z_lt_dec i 0); [lia|]. reflexivity.
Qed.

(** A list of the C, entry by entry the copy's [l] through [f], is [map f l]. *)
Lemma map_mcl_get {A : Type} {IA : Inhabitant A} (f : Z -> A) (c : list A) (l : list Z) :
  Zlength c = Zlength l ->
  (forall q, 0 <= q < Zlength l -> Znth q c = f (mcl_get l q)) ->
  c = map f l.
Proof.
  intros Hlen H. apply Znth_eq_ext. { rewrite Zlength_map. exact Hlen. }
  intros q Hq. rewrite Znth_map by lia. rewrite H by lia. rewrite mcl_get_Znth by lia.
  reflexivity.
Qed.

Lemma mcl_get_set (l : list Z) i j x :
  0 <= i -> 0 <= j -> (Z.to_nat i < length l)%nat ->
  mcl_get (mcl_set l i x) j = if i =? j then x else mcl_get l j.
Proof.
  intros Hi Hj Hl. destruct (Z.eqb_spec i j) as [<-|Hne].
  - apply mcl_get_set_eq. exact Hl.
  - apply mcl_get_set_ne; assumption.
Qed.

(** * [UPHEAP] (huffman.c:33-42) *)

Lemma up_loop_go w tmp n heap zz :
  mcl_get w tmp < mcl_get w (mcl_get heap (zz / 2)) ->
  mcl_up_loop w tmp (S n) heap zz =
    mcl_up_loop w tmp n (mcl_set heap zz (mcl_get heap (zz / 2))) (zz / 2).
Proof. intros H. simpl. rewrite bool_decide_true by exact H. reflexivity. Qed.

Lemma up_loop_stop w tmp n heap zz :
  ~ (mcl_get w tmp < mcl_get w (mcl_get heap (zz / 2))) ->
  mcl_up_loop w tmp (S n) heap zz = (heap, zz).
Proof. intros H. simpl. rewrite bool_decide_false by exact H. reflexivity. Qed.

Lemma mcl_upheap_eq heap w z :
  mcl_upheap heap w z =
    mcl_set (mcl_up_loop w (mcl_get heap z) (Z.to_nat z) heap z).1
            (mcl_up_loop w (mcl_get heap z) (Z.to_nat z) heap z).2 (mcl_get heap z).
Proof. unfold mcl_upheap. destruct (mcl_up_loop _ _ _ _ _). reflexivity. Qed.

(** * [DOWNHEAP] (huffman.c:44-59) *)

(** The child [yy] that [DOWNHEAP] compares with at [zz] (huffman.c:49-53): the lighter of the
    two, the right one only if it exists. *)
Definition down_child (w heap : list Z) (nh zz : Z) : Z :=
  if (zz * 2 <? nh) && (mcl_get w (mcl_get heap (zz * 2 + 1)) <? mcl_get w (mcl_get heap (zz * 2)))
  then zz * 2 + 1 else zz * 2.

Lemma bool_decide_Zlt x y : bool_decide (x < y) = (x <? y).
Proof. destruct (Z.ltb_spec x y); [apply bool_decide_true | apply bool_decide_false]; lia. Qed.

Lemma down_loop_out w nh tmp n heap zz :
  zz * 2 > nh -> mcl_down_loop w nh tmp n heap zz = (heap, zz).
Proof. intros H. destruct n; simpl; [reflexivity|]. rewrite bool_decide_true by exact H. reflexivity. Qed.

Lemma down_loop_stop w nh tmp n heap zz :
  zz * 2 <= nh ->
  mcl_get w tmp < mcl_get w (mcl_get heap (down_child w heap nh zz)) ->
  mcl_down_loop w nh tmp (S n) heap zz = (heap, zz).
Proof.
  intros H1 H2. simpl. rewrite bool_decide_false by lia.
  unfold down_child in H2. rewrite !bool_decide_Zlt.
  match goal with |- context [mcl_get w tmp <? ?y] => destruct (Z.ltb_spec (mcl_get w tmp) y) end;
    [reflexivity | lia].
Qed.

Lemma down_loop_go w nh tmp n heap zz :
  zz * 2 <= nh ->
  ~ (mcl_get w tmp < mcl_get w (mcl_get heap (down_child w heap nh zz))) ->
  mcl_down_loop w nh tmp (S n) heap zz =
    mcl_down_loop w nh tmp n (mcl_set heap zz (mcl_get heap (down_child w heap nh zz)))
      (down_child w heap nh zz).
Proof.
  intros H1 H2. simpl. rewrite bool_decide_false by lia.
  unfold down_child in H2. rewrite !bool_decide_Zlt.
  match goal with |- context [mcl_get w tmp <? ?y] => destruct (Z.ltb_spec (mcl_get w tmp) y) end;
    [lia | reflexivity].
Qed.

Lemma mcl_downheap_eq heap w nh z :
  mcl_downheap heap w nh z =
    mcl_set (mcl_down_loop w nh (mcl_get heap z) (Z.to_nat nh) heap z).1
            (mcl_down_loop w nh (mcl_get heap z) (Z.to_nat nh) heap z).2 (mcl_get heap z).
Proof. unfold mcl_downheap. destruct (mcl_down_loop _ _ _ _ _ _). reflexivity. Qed.

(** * A pass of the merge loop (huffman.c:101-109) *)

(** Taking the lightest node off the heap (huffman.c:101, and again 102): the last entry goes to
    the top and down the heap of one entry less. *)
Definition pop (w heap : list Z) (nh : Z) : list Z :=
  mcl_downheap (mcl_set heap 1 (mcl_get heap nh)) w (nh - 1) 1.

Lemma mcl_merge_step_eq st :
  mcl_merge_step st =
    let w := ms_weight st in
    let nh := ms_nheap st in
    let n1 := mcl_get (ms_heap st) 1 in
    let heap1 := pop w (ms_heap st) nh in
    let n2 := mcl_get heap1 1 in
    let heap2 := pop w heap1 (nh - 1) in
    let nn := ms_nnodes st + 1 in
    let w' := mcl_set w nn (mcl_addweights (mcl_get w n1) (mcl_get w n2)) in
    {| ms_heap := mcl_upheap (mcl_set heap2 (nh - 1 - 1 + 1) nn) w' (nh - 1 - 1 + 1);
       ms_weight := w';
       ms_parent := mcl_set (mcl_set (ms_parent st) n1 nn) n2 nn;
       ms_nheap := nh - 1 - 1 + 1;
       ms_nnodes := nn |}.
Proof. reflexivity. Qed.

(** * The walk to the root (huffman.c:118) *)

Lemma walk_go parent n k j :
  mcl_get parent k <> 0 -> mcl_walk parent (S n) k j = mcl_walk parent n (mcl_get parent k) (j + 1).
Proof. intros H. simpl. rewrite bool_decide_true by exact H. reflexivity. Qed.

Lemma walk_stop parent n k j : mcl_get parent k = 0 -> mcl_walk parent (S n) k j = j.
Proof. intros H. simpl. rewrite bool_decide_false by (intros C; exact (C H)). reflexivity. Qed.

(** * The rounds (huffman.c:82-147) *)

Lemma mcl_round_eq a mx w len :
  mcl_round a mx w len =
    (mcl_merge_loop (mcl_build a (mcl_start a w)),
     mcl_lens (ms_parent (mcl_merge_loop (mcl_build a (mcl_start a w)))) mx a (len, false)).
Proof. reflexivity. Qed.

(** A round with no length above [maxLen] ends the loop with its lengths (huffman.c:123). *)
Lemma mcl_loop_done a mx n w len st len' :
  mcl_round a mx w len = (st, (len', false)) -> mcl_loop a mx n w len = len'.
Proof. intros H. destruct n; [|rewrite mcl_loop_succ]; cbn [mcl_loop]; rewrite H; reflexivity. Qed.

(** A round with one is followed by the rest of the loop from the rescaled weights. *)
Lemma mcl_loop_again a mx n w len st len' :
  mcl_round a mx w len = (st, (len', true)) ->
  mcl_loop a mx (S n) w len = mcl_loop a mx n (mcl_scale a (ms_weight st)) len'.
Proof. intros H. rewrite mcl_loop_succ, H. reflexivity. Qed.

(** The arrays the copy starts with (Huffman.lean:70-71): the weights, [alphaSize * 2 + 2]
    zeros before [mcl_init], and the lengths, [alphaSize] zeros. *)
Definition w_start (F : list Z) : list Z := replicate (length F * 2 + 2) 0.
Definition len_start (F : list Z) : list Z := replicate (length F) 0.

Lemma w_start_length F : length (w_start F) = (length F * 2 + 2)%nat.
Proof. apply length_replicate. Qed.

Lemma len_start_length F : length (len_start F) = length F.
Proof. apply length_replicate. Qed.

Lemma make_code_lengths_eq F mx :
  make_code_lengths F mx =
    mcl_loop (length F) mx mcl_rounds (mcl_init F (length F) (w_start F)) (len_start F).
Proof. reflexivity. Qed.

Lemma mcl_init_length F k w : length (mcl_init F k w) = length w.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. unfold mcl_init_step. rewrite mcl_set_length. exact IH. Qed.

(** The weight of a leaf with frequency [f] (huffman.c:80). *)
Definition init_val (f : Z) : Z := Z.shiftl (if f =? 0 then 1 else f) 8.

(** One pass of the copy's [mcl_init] (huffman.c:80), at [i] from 0. *)
Lemma mcl_init_Z F i w :
  0 <= i ->
  mcl_init F (Z.to_nat (i + 1)) w = mcl_set (mcl_init F (Z.to_nat i) w) (i + 1) (init_val (mcl_get F i)).
Proof.
  intros Hi. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. cbn [mcl_init].
  unfold mcl_init_step, init_val. rewrite Z2Nat.id by lia.
  destruct (Z.eqb_spec (mcl_get F i) 0).
  - rewrite bool_decide_true by assumption. reflexivity.
  - rewrite bool_decide_false by assumption. reflexivity.
Qed.

(** * The rescaling (huffman.c:142-146) *)

(** What huffman.c:143-145 makes of a weight [x]. *)
Definition scale_val (x : Z) : Z := Z.shiftl (1 + Z.shiftr x 8 / 2) 8.

Lemma mcl_scale_length k w : length (mcl_scale k w) = length w.
Proof. induction k as [|k IH]; simpl; [reflexivity|]. unfold mcl_scale_step. rewrite mcl_set_length. exact IH. Qed.

Lemma mcl_scale_get k w j :
  0 <= j -> (k < length w)%nat ->
  mcl_get (mcl_scale k w) j =
    if (1 <=? j) && (j <=? Z.of_nat k) then scale_val (mcl_get w j) else mcl_get w j.
Proof.
  intros Hj. induction k as [|k IH]; intros Hk.
  - simpl. destruct (Z.leb_spec 1 j); [|reflexivity].
    destruct (Z.leb_spec j (Z.of_nat 0)); [lia | reflexivity].
  - cbn [mcl_scale]. unfold mcl_scale_step.
    rewrite mcl_get_set by (rewrite ?mcl_scale_length; lia).
    destruct (Z.eqb_spec (Z.of_nat k + 1) j) as [<-|Hne].
    + rewrite IH by lia.
      replace ((1 <=? Z.of_nat k + 1) && (Z.of_nat k + 1 <=? Z.of_nat k))%bool with false
        by (symmetry; apply andb_false_iff; right; apply Z.leb_gt; lia).
      replace ((1 <=? Z.of_nat k + 1) && (Z.of_nat k + 1 <=? Z.of_nat (S k)))%bool with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      reflexivity.
    + rewrite IH by lia.
      destruct (Z.leb_spec 1 j); [|reflexivity]. simpl.
      destruct (Z.leb_spec j (Z.of_nat k)); destruct (Z.leb_spec j (Z.of_nat (S k)));
        first [reflexivity | lia].
Qed.

(** * Leaf weights

    In round [k] of the outer loop (from 0), a leaf's weight is [c * 256] with
    [1 <= c <= 1 + 2 ^ (32 - k)]: [c] is the frequency ([0] counted as 1) at the start
    (huffman.c:80), below [2 ^ 23] by the precondition, and each rescaling halves the bound. *)
Definition leaf_ok (n : nat) (x : Z) : Prop :=
  exists c, x = c * 256 /\ 1 <= c <= 1 + 2 ^ Z.of_nat n /\ c < 2 ^ 23.

Lemma leaf_ok_bounds n x : leaf_ok n x -> 256 <= x < 2 ^ 31.
Proof. intros (c & -> & Hc & Hc'). lia. Qed.

Lemma shiftl8 x : Z.shiftl x 8 = x * 256.
Proof. rewrite Z.shiftl_mul_pow2 by lia. reflexivity. Qed.

Lemma shiftr8 x : Z.shiftr x 8 = x / 256.
Proof. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma scale_val_eq c : scale_val (c * 256) = (1 + c / 2) * 256.
Proof. unfold scale_val. rewrite shiftl8, shiftr8, Z.div_mul by lia. reflexivity. Qed.

Lemma leaf_ok_scale n x : leaf_ok (S n) x -> leaf_ok n (scale_val x).
Proof.
  intros (c & -> & Hc & Hc'). rewrite scale_val_eq. exists (1 + c / 2). split; [reflexivity|].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hc by lia.
  assert (0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
  assert (c / 2 < 2 ^ Z.of_nat n + 1).
  { apply Z.div_lt_upper_bound; lia. }
  assert (c / 2 < 2 ^ 22) by (apply Z.div_lt_upper_bound; lia).
  assert (0 <= c / 2) by (apply Z.div_pos; lia).
  lia.
Qed.

(** After the copy's last round, a rescaling changes no leaf. *)
Lemma leaf_ok_stable x : leaf_ok 0 x -> scale_val x = x.
Proof.
  intros (c & -> & Hc & Hc'). rewrite scale_val_eq. simpl in Hc.
  assert (c = 1 \/ c = 2) as [-> | ->] by lia; reflexivity.
Qed.

(** huffman.c:80 on a frequency [f]: a leaf of the first round. *)
Lemma leaf_ok_init f : 0 <= f < 2 ^ 23 -> leaf_ok mcl_rounds (init_val f).
Proof.
  intros Hf. unfold init_val. rewrite shiftl8. exists (if f =? 0 then 1 else f).
  split; [reflexivity|]. unfold mcl_rounds.
  destruct (Z.eqb_spec f 0); cbn; lia.
Qed.

(** * [ADDWEIGHTS] (huffman.c:29-31) *)

Lemma lor_lt_pow2 a b n : 0 < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> Z.lor a b < 2 ^ n.
Proof.
  intros Hn [Ha0 Ha] [Hb0 Hb].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E|E].
  { rewrite E. apply Z.pow_pos_nonneg; lia. }
  assert (0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [->|]; [simpl; lia|]. apply Z.log2_lt_pow2; lia.
  - destruct (Z.eq_dec b 0) as [->|]; [simpl; lia|]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma land_le_l a b : 0 <= a -> Z.land a b <= a.
Proof.
  intros Ha.
  pose proof (Z.add_lor_land (Z.ldiff a b) (Z.land a b)) as E.
  assert (Z.land (Z.ldiff a b) (Z.land a b) = 0) as E0.
  { rewrite (Z.land_comm a b), Z.land_assoc, Z.land_ldiff. apply Z.land_0_l. }
  rewrite Z.lor_ldiff_and, E0 in E.
  assert (0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; lia).
  lia.
Qed.

Lemma land_bounds w m : 0 <= w -> 0 <= m -> 0 <= Z.land w m <= w /\ Z.land w m <= m.
Proof.
  intros Hw Hm. split; [split|].
  - apply Z.land_nonneg. lia.
  - apply land_le_l; lia.
  - rewrite Z.land_comm. apply land_le_l; lia.
Qed.

(** The merged weight of two weights below [2 ^ 31] is below [2 ^ 32]: the C's [unsigned] sum
    (huffman.c:30) does not wrap, and its [Int32] is the copy's weight or negative. *)
Lemma addweights_bounds w1 w2 :
  0 <= w1 < 2 ^ 31 -> 0 <= w2 < 2 ^ 31 ->
  0 <= Z.land w1 0xffffff00 + Z.land w2 0xffffff00 < 2 ^ 32 /\
  0 <= 1 + Z.max (Z.land w1 0xff) (Z.land w2 0xff) <= 256 /\
  0 <= mcl_addweights w1 w2 < 2 ^ 32.
Proof.
  intros H1 H2.
  pose proof (land_bounds w1 0xffffff00 ltac:(lia) ltac:(lia)).
  pose proof (land_bounds w2 0xffffff00 ltac:(lia) ltac:(lia)).
  pose proof (land_bounds w1 0xff ltac:(lia) ltac:(lia)).
  pose proof (land_bounds w2 0xff ltac:(lia) ltac:(lia)).
  split; [lia|]. split; [lia|].
  unfold mcl_addweights. split.
  - apply Z.lor_nonneg. lia.
  - apply lor_lt_pow2; lia.
Qed.

(** * The state of a round *)

Lemma mcl_start_heap_length a w : length (ms_heap (mcl_start a w)) = (a + 2)%nat.
Proof. apply length_replicate. Qed.

Lemma mcl_start_parent_length a w : length (ms_parent (mcl_start a w)) = (a * 2 + 2)%nat.
Proof. apply length_replicate. Qed.

Lemma mcl_start_heap_get a w j : mcl_get (ms_heap (mcl_start a w)) j = 0.
Proof. apply mcl_get_replicate. Qed.

Lemma mcl_start_parent_get a w j : mcl_get (ms_parent (mcl_start a w)) j = 0.
Proof. apply mcl_get_replicate. Qed.

(** The heap-building loop changes only the heap and its size. *)
Lemma mcl_build_fields k st :
  ms_weight (mcl_build k st) = ms_weight st /\ ms_parent (mcl_build k st) = ms_parent st /\
  ms_nnodes (mcl_build k st) = ms_nnodes st /\
  ms_nheap (mcl_build k st) = ms_nheap st + Z.of_nat k.
Proof.
  induction k as [|k (IH1 & IH2 & IH3 & IH4)]; simpl; [split_and!; [done..|lia]|].
  split_and!; [done..|lia].
Qed.

(** Its pass for [i] (huffman.c:92-95), from 1. *)
Lemma mcl_build_Z i st :
  1 <= i -> mcl_build (Z.to_nat i) st = mcl_build_step (mcl_build (Z.to_nat (i - 1)) st) i.
Proof.
  intros Hi. replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. cbn [mcl_build].
  f_equal. lia.
Qed.

Lemma mcl_lens_Z parent mx i st :
  1 <= i ->
  mcl_lens parent mx (Z.to_nat i) st = mcl_len_step parent mx (mcl_lens parent mx (Z.to_nat (i - 1)) st) i.
Proof.
  intros Hi. replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. cbn [mcl_lens].
  f_equal. lia.
Qed.

Lemma mcl_scale_Z i w :
  1 <= i -> mcl_scale (Z.to_nat i) w = mcl_scale_step (mcl_scale (Z.to_nat (i - 1)) w) i.
Proof.
  intros Hi. replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia. cbn [mcl_scale].
  f_equal. lia.
Qed.

(** A pass of the lengths' loop (huffman.c:116-120): [len[i-1]] is the walk's count, and
    [tooLong] is set if it is above [maxLen]. *)
Lemma mcl_len_step_eq parent mx st i :
  mcl_len_step parent mx st i =
    (mcl_set st.1 (i - 1) (mcl_walk parent (length parent) i 0),
     (st.2 || (mx <? mcl_walk parent (length parent) i 0))%bool).
Proof.
  unfold mcl_len_step. f_equal. f_equal.
  destruct (Z.ltb_spec mx (mcl_walk parent (length parent) i 0));
    [apply bool_decide_true | apply bool_decide_false]; lia.
Qed.

Lemma mcl_len_step_length parent mx st i : length (mcl_len_step parent mx st i).1 = length st.1.
Proof. unfold mcl_len_step. simpl. apply mcl_set_length. Qed.

Lemma mcl_scale_step_eq w i : mcl_scale_step w i = mcl_set w i (scale_val (mcl_get w i)).
Proof. reflexivity. Qed.

(** [length parent] of the copy, in [Z]. *)
Lemma length_Z (l : list Z) n : length l = n -> Zlength l = Z.of_nat n.
Proof. intros <-. apply Zlength_correct. Qed.

(** * What a round's state satisfies, for the C's array accesses

    [heap_ok h nh nn]: the sentinel [heap[0]] is 0 and the heap's entries [1..nh] are nodes
    [1..nn]. [weights_ok w nn]: [weight[0]] is 0 and the weights of the nodes [0..nn] are in
    [0 .. 2^31), so that the C's [Int32] weights are the copy's. [parent_ok p nn]: a node's
    parent is none (0) or a node numbered higher, at most [nn], and nodes above [nn] have none
    yet. *)
Definition heap_ok (h : list Z) (nh nn : Z) : Prop :=
  mcl_get h 0 = 0 /\ forall p, 1 <= p <= nh -> 1 <= mcl_get h p <= nn.

Definition weights_ok (w : list Z) (nn : Z) : Prop :=
  mcl_get w 0 = 0 /\ forall j, 0 <= j <= nn -> 0 <= mcl_get w j < 2 ^ 31.

Definition parent_ok (p : list Z) (nn : Z) : Prop :=
  (forall j, 1 <= j <= nn -> mcl_get p j = 0 \/ j < mcl_get p j <= nn) /\
  (forall j, nn < j -> mcl_get p j = 0).

Lemma heap_ok_mono h nh nn nh' nn' :
  heap_ok h nh nn -> nh' <= nh -> nn <= nn' -> heap_ok h nh' nn'.
Proof. intros [H0 H] ? ?. split; [exact H0|]. intros p Hp. specialize (H p ltac:(lia)). lia. Qed.

Lemma heap_ok_set h nh nn p x :
  heap_ok h nh nn -> 1 <= p -> (Z.to_nat p < length h)%nat -> 1 <= x <= nn ->
  heap_ok (mcl_set h p x) nh nn.
Proof.
  intros [H0 H] Hp Hl Hx. split.
  - rewrite mcl_get_set by lia. destruct (Z.eqb_spec p 0); [lia|exact H0].
  - intros q Hq. rewrite mcl_get_set by lia. destruct (Z.eqb_spec p q); [lia|apply H; lia].
Qed.

Lemma heap_ok_push h p nn x :
  heap_ok h (p - 1) nn -> 1 <= p -> (Z.to_nat p < length h)%nat -> 1 <= x <= nn ->
  heap_ok (mcl_set h p x) p nn.
Proof.
  intros [H0 H] Hp Hl Hx. split.
  - rewrite mcl_get_set by lia. destruct (Z.eqb_spec p 0); [lia|exact H0].
  - intros q Hq. rewrite mcl_get_set by lia.
    destruct (Z.eqb_spec p q); [lia|apply H; lia].
Qed.

Lemma heap_ok_get h nh nn p : heap_ok h nh nn -> 0 <= nn -> 0 <= p <= nh -> 0 <= mcl_get h p <= nn.
Proof.
  intros [H0 H] Hnn Hp. destruct (Z.eq_dec p 0) as [->|]; [lia|].
  specialize (H p ltac:(lia)). lia.
Qed.

Lemma weights_ok_get w nn j : weights_ok w nn -> 0 <= j <= nn -> 0 <= mcl_get w j < 2 ^ 31.
Proof. intros [_ H] Hj. apply H. exact Hj. Qed.

Lemma weights_ok_push w nn x :
  weights_ok w nn -> 0 <= nn -> (Z.to_nat (nn + 1) < length w)%nat -> 0 <= x < 2 ^ 31 ->
  weights_ok (mcl_set w (nn + 1) x) (nn + 1).
Proof.
  intros [H0 H] Hnn Hl Hx. split.
  - rewrite mcl_get_set by lia. destruct (Z.eqb_spec (nn + 1) 0); [lia|exact H0].
  - intros j Hj. rewrite mcl_get_set by lia.
    destruct (Z.eqb_spec (nn + 1) j); [lia|apply H; lia].
Qed.

Lemma parent_ok_merge p nn n1 n2 :
  parent_ok p nn -> 0 <= nn -> 1 <= n1 <= nn -> 1 <= n2 <= nn -> (Z.to_nat nn < length p)%nat ->
  parent_ok (mcl_set (mcl_set p n1 (nn + 1)) n2 (nn + 1)) (nn + 1).
Proof.
  intros [H1 H2] Hnn Hn1 Hn2 Hl. split.
  - intros j Hj. rewrite !mcl_get_set by (rewrite ?mcl_set_length; lia).
    destruct (Z.eqb_spec n2 j); [right; lia|].
    destruct (Z.eqb_spec n1 j); [right; lia|].
    destruct (Z.eq_dec j (nn + 1)) as [->|]; [left; apply H2; lia|].
    destruct (H1 j ltac:(lia)); [left|right]; lia.
  - intros j Hj. rewrite !mcl_get_set by (rewrite ?mcl_set_length; lia).
    destruct (Z.eqb_spec n2 j); [lia|]. destruct (Z.eqb_spec n1 j); [lia|]. apply H2. lia.
Qed.

(** The heap after the pass for [i] of the heap-building loop: [heap[i] = i], then [UPHEAP(i)]
    (huffman.c:94-95), whose loop ends at [R]. *)
Lemma build_heap_eq i st0 :
  1 <= i -> ms_nheap st0 = 0 ->
  (Z.to_nat i < length (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)))%nat ->
  ms_heap (mcl_build (Z.to_nat i) st0) =
    mcl_set (mcl_up_loop (ms_weight st0) i (Z.to_nat i)
               (mcl_set (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)) i i) i).1
            (mcl_up_loop (ms_weight st0) i (Z.to_nat i)
               (mcl_set (ms_heap (mcl_build (Z.to_nat (i - 1)) st0)) i i) i).2 i.
Proof.
  intros Hi H0 Hl. rewrite mcl_build_Z by exact Hi. unfold mcl_build_step. cbn [ms_heap].
  destruct (mcl_build_fields (Z.to_nat (i - 1)) st0) as (Hw & _ & _ & Hn).
  rewrite Hw, Hn, H0. replace (0 + Z.of_nat (Z.to_nat (i - 1)) + 1) with i by lia.
  rewrite mcl_upheap_eq. rewrite mcl_get_set_eq by exact Hl. reflexivity.
Qed.

(** * The lengths (huffman.c:114-121) *)

Lemma mcl_walk_ge parent n k j : j <= mcl_walk parent n k j.
Proof.
  revert k j. induction n as [|n IH]; intros k j; simpl; [lia|].
  case_bool_decide; [specialize (IH (mcl_get parent k) (j + 1)); lia | lia].
Qed.

Lemma mcl_lens_length parent mx k st : length (mcl_lens parent mx k st).1 = length st.1.
Proof.
  induction k as [|k IH]; simpl; [reflexivity|].
  unfold mcl_len_step. simpl. rewrite mcl_set_length. exact IH.
Qed.

(** What the lengths' loop has written when the C's [i] is [k + 1]: entries [0..k) are depths
    (at least 0), and at most [mx] while [tooLong] is unset. *)
Definition lens_ok (mx : Z) (st : list Z * bool) (k : Z) : Prop :=
  forall q, 0 <= q < k -> 0 <= mcl_get st.1 q /\ (st.2 = false -> mcl_get st.1 q <= mx).

Lemma lens_ok_0 mx st : lens_ok mx st 0.
Proof. intros q Hq. lia. Qed.

Lemma lens_ok_step parent mx st i :
  1 <= i -> (Z.to_nat (i - 1) < length st.1)%nat ->
  lens_ok mx st (i - 1) -> lens_ok mx (mcl_len_step parent mx st i) i.
Proof.
  intros Hi Hl H q Hq. rewrite mcl_len_step_eq. cbn [fst snd].
  pose proof (mcl_walk_ge parent (length parent) i 0) as Hw.
  rewrite mcl_get_set by lia. destruct (Z.eqb_spec (i - 1) q) as [<-|Hne].
  - split; [lia|]. intros Hf. apply orb_false_iff in Hf as [_ Hf]. apply Z.ltb_ge in Hf. lia.
  - destruct (H q ltac:(lia)) as [H1 H2]. split; [exact H1|].
    intros Hf. apply orb_false_iff in Hf as [Hf _]. apply H2. exact Hf.
Qed.

Lemma lens_ok_all mx l k :
  lens_ok mx (l, false) k -> Z.of_nat (length l) <= k -> Forall (fun x => 0 <= x <= mx) l.
Proof.
  intros H Hk. apply List.Forall_forall. intros x Hx.
  apply (In_nth l x 0) in Hx as (q & Hq & <-).
  destruct (H (Z.of_nat q) ltac:(lia)) as [H1 H2]. cbn [fst snd] in H1, H2.
  rewrite mcl_get_nth, Nat2Z.id in H1, H2. specialize (H2 eq_refl). lia.
Qed.

(** The walk from a leaf [i] to the root (huffman.c:118), over parents that are none (0) or a
    node numbered higher, at most [nn]: with [nn + 1 - k] passes left, its result is reached. *)
Lemma walk_bound parent nn i :
  parent_ok parent nn -> 1 <= i <= nn -> (Z.to_nat nn < length parent)%nat ->
  0 <= mcl_walk parent (length parent) i 0 <= nn - i.
Proof.
  intros [H1 _] Hi Hl.
  assert (Hgen : forall n k j, 1 <= k <= nn -> 0 <= j -> nn + 1 - k <= Z.of_nat n ->
            j <= mcl_walk parent n k j <= j + nn - k).
  { induction n as [|n IH]; intros k j Hk Hj Hn; [lia|]. simpl.
    destruct (H1 k Hk) as [E|E].
    - rewrite bool_decide_false by (intros C; exact (C E)). lia.
    - rewrite bool_decide_true by lia.
      specialize (IH (mcl_get parent k) (j + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  specialize (Hgen (length parent) i 0 Hi ltac:(lia) ltac:(lia)). lia.
Qed.
