(** The Rocq copy of the Oracle function, [Bzip2Spec.CreateDecodeTables]
    (rocqspec/theories/CreateDecodeTables.v), in the terms VST's proof works with: [Znth],
    [upd_Znth], [Zlength], [sublist] from VST's zlist library, where the copy uses std++'s [!!],
    [<[_ := _]>], [length] and [replicate]. Kept in its own file, without VST's separation logic,
    because std++ and VST both define [!!].

    For each loop of [BZ2_hbCreateDecodeTables] (upstream/huffman.c:170-200) it names the copy's
    state when the C's loop variable has a given value ([perm_st], [cnt_st], [sum_st],
    [lim_st], [fix_st]), says what one more pass does to it in VST's terms, and gives the
    closed forms that bound the values (no signed overflow, every index in range):
    - [base] after the counting pass holds at [k] the number of symbols of length [k - 1], and
      after the prefix sums the number of symbols of length less than [k] ([sum_st_Znth]);
    - [pp], when the outer loop is at [i] and the inner at [j], is the number of symbols with a
      length in [minLen .. i - 1] plus those before [j] of length [i] ([perm_st_pp]);
    - [vec] is at most [2 ^ (i - minLen)] times the number of symbols with a length in
      [minLen .. i - 1] ([lim_st_vec]).
    [create_decode_tables_st] puts the states back together into the Oracle function on the
    first [alphaSize] lengths. *)
From stdpp Require Import prelude.
From VST.zlist Require Import sublist list_solver.
From Bzip2Spec Require Import CreateDecodeTables.
Local Open Scope Z_scope.

(** * std++ lists in VST's terms *)

Lemma lookup_Znth (l : list Z) j :
  0 <= j < Zlength l -> l !! Z.to_nat j = Some (Znth j l).
Proof.
  intros Hj. rewrite Zlength_correct in Hj.
  destruct (lookup_lt_is_Some_2 l (Z.to_nat j)) as [x Hx]; [lia|].
  rewrite Hx. f_equal. unfold Znth. destruct (Z_lt_dec j 0); [lia|].
  symmetry. by apply nth_lookup_Some.
Qed.

Lemma insert_upd_Znth (l : list Z) j v :
  0 <= j < Zlength l -> <[Z.to_nat j := v]> l = upd_Znth j l v.
Proof.
  intros Hj. pose proof Hj as Hj'. rewrite Zlength_correct in Hj'.
  rewrite insert_take_drop by lia.
  rewrite upd_Znth_unfold by lia.
  rewrite sublist_firstn. rewrite sublist_skip by lia.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia. reflexivity.
Qed.

Lemma cdt_get_Znth (l : list Z) j : 0 <= j < Zlength l -> cdt_get l (Z.to_nat j) = Znth j l.
Proof. intros. apply cdt_get_lookup. by apply lookup_Znth. Qed.

Lemma Zlength_replicate (n : nat) (x : Z) : Zlength (replicate n x) = Z.of_nat n.
Proof. rewrite Zlength_correct, length_replicate. reflexivity. Qed.

(** * Counting

    [cnt f l]: the number of elements of [l] that satisfy [f]. *)
Definition cnt (f : Z -> bool) (l : list Z) : Z := Zlength (List.filter f l).

Lemma cnt_nil f : cnt f [] = 0.
Proof. reflexivity. Qed.

Lemma cnt_cons f x l : cnt f (x :: l) = (if f x then 1 else 0) + cnt f l.
Proof. unfold cnt. simpl. destruct (f x); rewrite ?Zlength_cons; lia. Qed.

Lemma cnt_app f l1 l2 : cnt f (l1 ++ l2) = cnt f l1 + cnt f l2.
Proof. unfold cnt. rewrite List.filter_app, Zlength_app. reflexivity. Qed.

Lemma cnt_one f x : cnt f [x] = if f x then 1 else 0.
Proof. rewrite cnt_cons, cnt_nil. lia. Qed.

Lemma cnt_bounds f l : 0 <= cnt f l <= Zlength l.
Proof.
  induction l as [|x l IH]; [rewrite cnt_nil, Zlength_nil; lia|].
  rewrite cnt_cons, Zlength_cons. destruct (f x); lia.
Qed.

Lemma cnt_ext f g l : (forall x, In x l -> f x = g x) -> cnt f l = cnt g l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  rewrite !cnt_cons, H by (left; reflexivity). rewrite IH; [reflexivity|].
  intros y Hy. apply H. right. exact Hy.
Qed.

Lemma cnt_none f l : (forall x, In x l -> f x = false) -> cnt f l = 0.
Proof.
  intros H. rewrite (cnt_ext f (fun _ => false)) by exact H. clear H.
  induction l as [|x l IH]; [reflexivity|]. rewrite cnt_cons, IH. reflexivity.
Qed.

Lemma cnt_le f g l : (forall x, In x l -> f x = true -> g x = true) -> cnt f l <= cnt g l.
Proof.
  induction l as [|x l IH]; intros H; [rewrite !cnt_nil; lia|].
  rewrite !cnt_cons. assert (cnt f l <= cnt g l) by (apply IH; intros; apply H; [right|]; auto).
  destruct (f x) eqn:Ef; [rewrite (H x) by (auto; left; auto)|]; destruct (g x); lia.
Qed.

(** Two tests that no element satisfies both: the count of either is the sum. *)
Lemma cnt_or f g l :
  (forall x, In x l -> f x = true -> g x = false) ->
  cnt f l + cnt g l = cnt (fun x => f x || g x)%bool l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  rewrite !cnt_cons. rewrite <- IH by (intros; apply H; [right|]; auto).
  destruct (f x) eqn:Ef; [rewrite (H x) by (auto; left; auto)|]; destruct (g x); simpl; lia.
Qed.

Lemma cnt_sublist_succ f l j :
  0 <= j < Zlength l ->
  cnt f (sublist 0 (j + 1) l) = cnt f (sublist 0 j l) + (if f (Znth j l) then 1 else 0).
Proof.
  intros. rewrite (sublist_split 0 j (j + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite cnt_app, cnt_one. reflexivity.
Qed.

Lemma cnt_sublist_le f l j : 0 <= j <= Zlength l -> cnt f (sublist 0 j l) <= cnt f l.
Proof.
  intros. rewrite <- (sublist_same 0 (Zlength l) l) at 2 by reflexivity.
  rewrite (sublist_split 0 j (Zlength l)) by lia. rewrite cnt_app.
  pose proof (cnt_bounds f (sublist j (Zlength l) l)). lia.
Qed.

(** The symbols of length [n]; of length less than [n]; of length in [lo .. hi]. *)
Definition cnt_eq (n : Z) (l : list Z) : Z := cnt (fun x => x =? n) l.
Definition cnt_lt (n : Z) (l : list Z) : Z := cnt (fun x => x <? n) l.
Definition cnt_in (lo hi : Z) (l : list Z) : Z := cnt (fun x => (lo <=? x) && (x <=? hi))%bool l.

Lemma cnt_lt_succ n l : cnt_lt n l + cnt_eq n l = cnt_lt (n + 1) l.
Proof.
  unfold cnt_lt, cnt_eq. rewrite cnt_or.
  - apply cnt_ext. intros x _. destruct (Z.ltb_spec x n), (Z.eqb_spec x n), (Z.ltb_spec x (n + 1));
      simpl; lia.
  - intros x _ H. apply Z.ltb_lt in H. apply Z.eqb_neq. lia.
Qed.

Lemma cnt_lt_mono n m l : n <= m -> cnt_lt n l <= cnt_lt m l.
Proof.
  intros Hnm. apply cnt_le. intros x _ H. apply Z.ltb_lt in H. apply Z.ltb_lt. lia.
Qed.

Lemma cnt_in_succ lo hi l :
  lo <= hi + 1 -> cnt_in lo hi l + cnt_eq (hi + 1) l = cnt_in lo (hi + 1) l.
Proof.
  intros Hlo. unfold cnt_in, cnt_eq. rewrite cnt_or.
  - apply cnt_ext. intros x _.
    destruct (Z.leb_spec lo x), (Z.leb_spec x hi), (Z.eqb_spec x (hi + 1)), (Z.leb_spec x (hi + 1));
      simpl; lia.
  - intros x _ H. apply andb_true_iff in H. destruct H as [_ H]. apply Z.leb_le in H.
    apply Z.eqb_neq. lia.
Qed.

Lemma cnt_in_pred lo n l : lo <= n -> cnt_in lo (n - 1) l + cnt_eq n l = cnt_in lo n l.
Proof.
  intros Hlo. pose proof (cnt_in_succ lo (n - 1) l ltac:(lia)) as H.
  replace (n - 1 + 1) with n in H by lia. exact H.
Qed.

Lemma cnt_in_empty lo hi l : hi < lo -> cnt_in lo hi l = 0.
Proof.
  intros. apply cnt_none. intros x _.
  destruct (Z.leb_spec lo x), (Z.leb_spec x hi); simpl; auto; lia.
Qed.

(** * [perm] (huffman.c:180-183)

    [perm_st L a mn i j]: the copy's [(perm, pp)] when the C's outer loop is at [i] and its inner
    loop at [j], on the first [a] lengths of [L], from [perm] = 258 zeros as the Oracle starts. *)
Definition perm_st (L : list Z) (a mn i j : Z) : list Z * Z :=
  cdt_perm_inner (sublist 0 a L) i (Z.to_nat j)
    (cdt_perm_before (sublist 0 a L) (Z.to_nat a) mn i (replicate cdt_max_alpha_size 0, 0)).

Lemma Zlength_perm_st L a mn i j : Zlength (perm_st L a mn i j).1 = 258.
Proof.
  unfold perm_st. rewrite Zlength_correct, cdt_perm_inner_length, cdt_perm_before_length.
  reflexivity.
Qed.

Lemma perm_inner_pp (l : list Z) n (j : nat) st :
  (j <= length l)%nat -> (cdt_perm_inner l n j st).2 = st.2 + cnt (fun x => x =? n) (take j l).
Proof.
  induction j as [|j IH]; intros Hj; simpl.
  - rewrite cnt_nil. lia.
  - unfold cdt_perm_step.
    destruct (lookup_lt_is_Some_2 l j) as [x Hx]; [lia|]. rewrite Hx.
    rewrite (take_S_r l j x Hx), cnt_app, cnt_one.
    destruct (Z.eqb_spec x n).
    + rewrite bool_decide_true by auto. simpl. rewrite IH by lia. lia.
    + rewrite bool_decide_false by auto. rewrite IH by lia. lia.
Qed.

Lemma perm_outer_pp (l : list Z) mn (k : nat) st :
  (cdt_perm_outer l (length l) mn k st).2 = st.2 + cnt_in mn (mn + Z.of_nat k - 1) l.
Proof.
  induction k as [|k IH]; cbn [cdt_perm_outer].
  - rewrite cnt_in_empty by lia. lia.
  - rewrite perm_inner_pp by lia. rewrite firstn_all, IH.
    replace (mn + Z.of_nat (S k) - 1) with (mn + Z.of_nat k - 1 + 1) by lia.
    rewrite <- (cnt_in_succ mn (mn + Z.of_nat k - 1) l) by lia.
    unfold cnt_eq. replace (mn + Z.of_nat k - 1 + 1) with (mn + Z.of_nat k) by lia. lia.
Qed.

Lemma length_sublist_0 (L : list Z) a : 0 <= a <= Zlength L -> length (sublist 0 a L) = Z.to_nat a.
Proof.
  intros. rewrite <- (Nat2Z.id (length (sublist 0 a L))), <- Zlength_correct, Zlength_sublist
    by lia. f_equal. lia.
Qed.

(** [pp]: the symbols (of the first [a]) with a length in [mn .. i - 1], and those before [j]
    of length [i]. *)
Lemma perm_st_pp L a mn i j :
  0 <= a <= Zlength L -> mn <= i -> 0 <= j <= a ->
  (perm_st L a mn i j).2 =
    cnt_in mn (i - 1) (sublist 0 a L) + cnt_eq i (sublist 0 j (sublist 0 a L)).
Proof.
  intros. unfold perm_st.
  rewrite perm_inner_pp by (rewrite length_sublist_0 by lia; lia).
  unfold cdt_perm_before. rewrite <- (length_sublist_0 L a) at 1 by lia.
  rewrite perm_outer_pp. simpl.
  rewrite <- sublist_firstn. unfold cnt_eq.
  replace (mn + Z.of_nat (Z.to_nat (i - mn)) - 1) with (i - 1) by lia.
  replace (Z.of_nat (Z.to_nat j)) with j by lia. lia.
Qed.

Lemma perm_st_pp_bounds L a mn i j :
  0 <= a <= Zlength L -> mn <= i -> 0 <= j <= a ->
  0 <= (perm_st L a mn i j).2 <= a.
Proof.
  intros. rewrite perm_st_pp by lia.
  assert (Hlen : Zlength (sublist 0 a L) = a) by (rewrite Zlength_sublist; lia).
  pose proof (cnt_sublist_le (fun x => x =? i) (sublist 0 a L) j ltac:(lia)).
  pose proof (cnt_bounds (fun x => x =? i) (sublist 0 j (sublist 0 a L))).
  pose proof (cnt_in_pred mn i (sublist 0 a L) ltac:(lia)).
  pose proof (cnt_bounds (fun x => (mn <=? x) && (x <=? i))%bool (sublist 0 a L)).
  pose proof (cnt_bounds (fun x => (mn <=? x) && (x <=? i - 1))%bool (sublist 0 a L)).
  unfold cnt_in, cnt_eq in *. lia.
Qed.

(** A symbol of length [i] at [j]: [pp] is below [a], so the C's [perm[pp] = j] is in bounds. *)
Lemma perm_st_pp_hit L a mn i j :
  0 <= a <= Zlength L -> mn <= i -> 0 <= j < a -> Znth j L = i ->
  (perm_st L a mn i j).2 + 1 <= a.
Proof.
  intros. rewrite perm_st_pp by lia.
  assert (Hlen : Zlength (sublist 0 a L) = a) by (rewrite Zlength_sublist; lia).
  pose proof (cnt_sublist_succ (fun x => x =? i) (sublist 0 a L) j ltac:(lia)) as Hs.
  rewrite Znth_sublist, Z.add_0_r in Hs by lia.
  replace (Znth j L =? i) with true in Hs by (symmetry; apply Z.eqb_eq; auto).
  pose proof (cnt_sublist_le (fun x => x =? i) (sublist 0 a L) (j + 1) ltac:(lia)).
  pose proof (cnt_in_pred mn i (sublist 0 a L) ltac:(lia)).
  pose proof (cnt_bounds (fun x => (mn <=? x) && (x <=? i))%bool (sublist 0 a L)).
  unfold cnt_in, cnt_eq in *. lia.
Qed.

Lemma perm_st_start L a mn : perm_st L a mn mn 0 = (replicate cdt_max_alpha_size 0, 0).
Proof.
  unfold perm_st. change (Z.to_nat 0) with O. cbn [cdt_perm_inner].
  apply cdt_perm_before_start. lia.
Qed.

(** One pass of the inner loop, at [j = j]. *)
Lemma perm_st_step L a mn i j :
  0 <= j < a -> a <= Zlength L -> a <= 258 -> mn <= i ->
  perm_st L a mn i (j + 1) =
    if Znth j L =? i
    then (upd_Znth (perm_st L a mn i j).2 (perm_st L a mn i j).1 j, (perm_st L a mn i j).2 + 1)
    else perm_st L a mn i j.
Proof.
  intros. unfold perm_st at 1.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia. cbn [cdt_perm_inner].
  fold (perm_st L a mn i j). unfold cdt_perm_step.
  rewrite lookup_Znth by (rewrite Zlength_sublist; lia).
  rewrite Znth_sublist, Z.add_0_r by lia.
  destruct (Z.eqb_spec (Znth j L) i) as [Hji|Hji].
  - rewrite bool_decide_true by auto.
    pose proof (perm_st_pp_hit L a mn i j ltac:(lia) ltac:(lia) ltac:(lia) Hji).
    pose proof (perm_st_pp_bounds L a mn i j ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite insert_upd_Znth by (rewrite Zlength_perm_st; lia).
    replace (Z.of_nat (Z.to_nat j)) with j by lia. reflexivity.
  - rewrite bool_decide_false by auto. reflexivity.
Qed.

(** The end of a pass of the outer loop. *)
Lemma perm_st_next L a mn i :
  0 <= a -> mn <= i -> perm_st L a mn (i + 1) 0 = perm_st L a mn i a.
Proof.
  intros. unfold perm_st. change (Z.to_nat 0) with O. cbn [cdt_perm_inner].
  rewrite cdt_perm_before_succ by lia. reflexivity.
Qed.

(** When the outer loop stops at [i]: the state after the pass for [mx], or the start if
    [mn > mx]. *)
Lemma perm_st_exit L a mn mx i :
  mn <= i <= Z.max mn (mx + 1) -> mx < i -> perm_st L a mn i 0 = perm_st L a mn (mx + 1) 0.
Proof.
  intros. destruct (Z_le_gt_dec mn (mx + 1)).
  - replace i with (mx + 1) by lia. reflexivity.
  - replace i with mn by lia. unfold perm_st. change (Z.to_nat 0) with O. cbn [cdt_perm_inner].
    rewrite !cdt_perm_before_start by lia. reflexivity.
Qed.

(** [pp] at the end: the symbols with a length in [mn .. mx]. *)
Lemma perm_st_final_pp L a mn mx :
  0 <= a <= Zlength L -> (perm_st L a mn (mx + 1) 0).2 = cnt_in mn mx (sublist 0 a L).
Proof.
  intros. destruct (Z_le_gt_dec mn (mx + 1)).
  - rewrite perm_st_pp by lia. rewrite sublist_nil. unfold cnt_eq. rewrite cnt_nil.
    replace (mx + 1 - 1) with mx by lia. lia.
  - rewrite cnt_in_empty by lia. unfold perm_st. change (Z.to_nat 0) with O.
    cbn [cdt_perm_inner]. rewrite cdt_perm_before_start by lia. reflexivity.
Qed.

(** * The counts in [base] (huffman.c:185-186)

    [cnt_st L a i]: the copy's [base] after the clearing loop (23 zeros) and the first [i]
    passes of the counting loop, on the first [a] lengths of [L]. *)
Definition cnt_st (L : list Z) (a i : Z) : list Z :=
  cdt_count (sublist 0 a L) (Z.to_nat i) (replicate cdt_max_code_len 0).

Lemma Zlength_cnt_st L a i : Zlength (cnt_st L a i) = 23.
Proof. unfold cnt_st. rewrite Zlength_correct, cdt_count_length. reflexivity. Qed.

Lemma replicate_Zrepeat (n : nat) (x : Z) : replicate n x = Zrepeat x (Z.of_nat n).
Proof.
  unfold Zrepeat. rewrite Nat2Z.id.
  induction n as [|n IH]; [reflexivity|]. simpl. rewrite IH. reflexivity.
Qed.

Lemma Znth_zeros (n : nat) k : 0 <= k < Z.of_nat n -> Znth k (replicate n 0) = 0.
Proof. intros. rewrite replicate_Zrepeat. apply Znth_Zrepeat. lia. Qed.

Lemma cnt_st_0 L a : cnt_st L a 0 = replicate cdt_max_code_len 0.
Proof. reflexivity. Qed.

(** The 23 zeros that [limit] and [base] start from, in VST's terms. *)
Lemma zeros23 : replicate cdt_max_code_len 0 = Zrepeat 0 23.
Proof. apply replicate_Zrepeat. Qed.

(** One pass: [base[length[i] + 1]++]. *)
Lemma cnt_st_succ L a i :
  0 <= i < a -> a <= Zlength L -> 0 <= Znth i L <= 21 ->
  cnt_st L a (i + 1) =
    upd_Znth (Znth i L + 1) (cnt_st L a i) (Znth (Znth i L + 1) (cnt_st L a i) + 1).
Proof.
  intros. unfold cnt_st at 1.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia. cbn [cdt_count].
  fold (cnt_st L a i). unfold cdt_count_step.
  rewrite lookup_Znth by (rewrite Zlength_sublist; lia).
  rewrite Znth_sublist, Z.add_0_r by lia.
  rewrite cdt_get_Znth by (rewrite Zlength_cnt_st; lia).
  rewrite insert_upd_Znth by (rewrite Zlength_cnt_st; lia). reflexivity.
Qed.

Lemma Forall_sublist_Znth (L : list Z) a i (P : Z -> Prop) :
  Forall P (sublist 0 a L) -> 0 <= i < a -> a <= Zlength L -> P (Znth i L).
Proof.
  intros H ? ?. replace (Znth i L) with (Znth i (sublist 0 a L)).
  - assert (0 <= i < Zlength (sublist 0 a L)) by (rewrite Zlength_sublist; lia).
    exact (sublist.Forall_Znth P (sublist 0 a L) i ltac:(assumption) H).
  - rewrite Znth_sublist by lia. f_equal. lia.
Qed.

(** After [i] passes, entry [k] counts the symbols before [i] of length [k - 1]. *)
Lemma cnt_st_Znth L a (n : nat) k :
  Z.of_nat n <= a -> a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k < 23 ->
  Znth k (cnt_st L a (Z.of_nat n)) = cnt_eq (k - 1) (sublist 0 (Z.of_nat n) (sublist 0 a L)).
Proof.
  intros Hn Ha HL Hk. induction n as [|n IH].
  - rewrite sublist_nil. unfold cnt_eq. rewrite cnt_nil. apply Znth_zeros.
    change (Z.of_nat cdt_max_code_len) with 23. lia.
  - rewrite Nat2Z.inj_succ. unfold Z.succ.
    pose proof (Forall_sublist_Znth L a (Z.of_nat n) _ HL ltac:(lia) Ha) as HLn. simpl in HLn.
    rewrite cnt_st_succ by lia.
    unfold cnt_eq. rewrite cnt_sublist_succ by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist, Z.add_0_r by lia.
    destruct (Z.eq_dec k (Znth (Z.of_nat n) L + 1)) as [->|Hne].
    + rewrite Znth_upd_Znth_same by (rewrite ?Zlength_cnt_st; lia).
      rewrite IH by lia. unfold cnt_eq.
      replace (Znth (Z.of_nat n) L + 1 - 1) with (Znth (Z.of_nat n) L) by lia.
      rewrite Z.eqb_refl. reflexivity.
    + rewrite Znth_upd_Znth_diff by auto. rewrite IH by lia. unfold cnt_eq.
      destruct (Z.eqb_spec (Znth (Z.of_nat n) L) (k - 1)); [lia|]. lia.
Qed.

Lemma cnt_st_bounds L a i k :
  0 <= i <= a -> a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k < 23 -> 0 <= Znth k (cnt_st L a i) <= i.
Proof.
  intros Hi Ha HL Hk. replace i with (Z.of_nat (Z.to_nat i)) by lia.
  rewrite cnt_st_Znth by (auto; lia). unfold cnt_eq.
  pose proof (cnt_bounds (fun x => x =? k - 1) (sublist 0 (Z.of_nat (Z.to_nat i)) (sublist 0 a L)))
    as Hb.
  rewrite Zlength_sublist in Hb by (rewrite ?Zlength_sublist; lia). lia.
Qed.

(** * The prefix sums (huffman.c:188)

    [sum_st L a i]: [base] when the loop reaches [i]. *)
Definition sum_st (L : list Z) (a i : Z) : list Z := cdt_sums_before i (cnt_st L a a).

Lemma Zlength_sum_st L a i : Zlength (sum_st L a i) = 23.
Proof.
  unfold sum_st. rewrite Zlength_correct, cdt_sums_before_length, <- Zlength_correct.
  apply Zlength_cnt_st.
Qed.

Lemma sum_st_1 L a : sum_st L a 1 = cnt_st L a a.
Proof. unfold sum_st. apply cdt_sums_before_start. lia. Qed.

(** One pass: [base[i] += base[i-1]]. *)
Lemma sum_st_succ L a i :
  1 <= i < 23 ->
  sum_st L a (i + 1) =
    upd_Znth i (sum_st L a i) (Znth i (sum_st L a i) + Znth (i - 1) (sum_st L a i)).
Proof.
  intros. unfold sum_st at 1. rewrite cdt_sums_before_succ by lia. fold (sum_st L a i).
  unfold cdt_sum_step.
  replace (Z.to_nat i - 1)%nat with (Z.to_nat (i - 1)) by lia.
  rewrite !cdt_get_Znth by (rewrite Zlength_sum_st; lia).
  rewrite insert_upd_Znth by (rewrite Zlength_sum_st; lia). reflexivity.
Qed.

(** When the loop reaches [i], entry [k] below [i] is the number of symbols of length less than
    [k]; from [i] on it is still the count of length [k - 1]. *)
Lemma sum_st_Znth L a (n : nat) :
  Z.of_nat n <= 22 -> 0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  forall k, 0 <= k < 23 ->
  Znth k (sum_st L a (1 + Z.of_nat n)) =
    if k <? 1 + Z.of_nat n then cnt_lt k (sublist 0 a L) else cnt_eq (k - 1) (sublist 0 a L).
Proof.
  intros Hn Ha HL. induction n as [|n IH]; intros k Hk.
  - change (1 + Z.of_nat 0) with 1. rewrite sum_st_1.
    assert (E : cnt_st L a a = cnt_st L a (Z.of_nat (Z.to_nat a))) by (f_equal; lia).
    rewrite E, cnt_st_Znth by (auto; lia). replace (Z.of_nat (Z.to_nat a)) with a by lia.
    rewrite sublist_same by (rewrite ?Zlength_sublist; lia).
    destruct (Z.ltb_spec k 1); [|reflexivity].
    replace k with 0 by lia. unfold cnt_eq, cnt_lt.
    rewrite !cnt_none; [reflexivity| |];
      intros x Hx; rewrite List.Forall_forall in HL; specialize (HL x Hx);
      [apply Z.ltb_ge | apply Z.eqb_neq]; lia.
  - rewrite Nat2Z.inj_succ. unfold Z.succ.
    replace (1 + (Z.of_nat n + 1)) with (1 + Z.of_nat n + 1) by lia.
    rewrite sum_st_succ by lia.
    destruct (Z.eq_dec k (1 + Z.of_nat n)) as [->|Hne].
    + rewrite Znth_upd_Znth_same by (rewrite ?Zlength_sum_st; lia).
      rewrite !IH by lia.
      rewrite Z.ltb_irrefl. replace (1 + Z.of_nat n - 1 <? 1 + Z.of_nat n) with true
        by (symmetry; apply Z.ltb_lt; lia).
      replace (1 + Z.of_nat n <? 1 + Z.of_nat n + 1) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Z.add_comm. rewrite cnt_lt_succ.
      replace (1 + Z.of_nat n - 1 + 1) with (1 + Z.of_nat n) by lia. reflexivity.
    + rewrite Znth_upd_Znth_diff by auto. rewrite IH by lia.
      destruct (Z.ltb_spec k (1 + Z.of_nat n)), (Z.ltb_spec k (1 + Z.of_nat n + 1));
        reflexivity || lia.
Qed.

Lemma sum_st_bounds L a i k :
  1 <= i <= 23 -> 0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k < 23 -> 0 <= Znth k (sum_st L a i) <= a.
Proof.
  intros. replace i with (1 + Z.of_nat (Z.to_nat (i - 1))) by lia.
  rewrite sum_st_Znth by (auto; lia).
  assert (Zlength (sublist 0 a L) = a) by (rewrite Zlength_sublist; lia).
  destruct (_ <? _); unfold cnt_lt, cnt_eq;
    [pose proof (cnt_bounds (fun x => x <? k) (sublist 0 a L))
    |pose proof (cnt_bounds (fun x => x =? k - 1) (sublist 0 a L))]; lia.
Qed.

(** The finished prefix sums: [base[k]] is the number of symbols of length less than [k]. *)
Definition B_of (L : list Z) (a : Z) : list Z := sum_st L a 23.

Lemma B_of_def L a : B_of L a = sum_st L a 23.
Proof. reflexivity. Qed.

Lemma Zlength_B_of L a : Zlength (B_of L a) = 23.
Proof. apply Zlength_sum_st. Qed.

Lemma B_of_Znth L a k :
  0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k < 23 -> Znth k (B_of L a) = cnt_lt k (sublist 0 a L).
Proof.
  intros. unfold B_of. change 23 with (1 + Z.of_nat 22).
  rewrite sum_st_Znth by (auto; lia). destruct (Z.ltb_spec k (1 + Z.of_nat 22)); [reflexivity | lia].
Qed.

Lemma B_of_bounds L a k :
  0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k < 23 -> 0 <= Znth k (B_of L a) <= a.
Proof. intros. apply sum_st_bounds; auto; lia. Qed.

Lemma B_of_mono L a k l :
  0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= k <= l -> l < 23 -> Znth k (B_of L a) <= Znth l (B_of L a).
Proof. intros. rewrite !B_of_Znth by (auto; lia). apply cnt_lt_mono. lia. Qed.

(** * [limit] (huffman.c:190-197)

    [lim_st L a mn i]: the copy's [(limit, vec)] when the loop reaches [i], from [limit] = 23
    zeros (the clearing loop, huffman.c:190) and [vec = 0]. *)
Definition lim_st (L : list Z) (a mn i : Z) : list Z * Z :=
  cdt_limit_before (B_of L a) mn i (replicate cdt_max_code_len 0, 0).

Lemma Zlength_lim_st L a mn i : Zlength (lim_st L a mn i).1 = 23.
Proof. unfold lim_st. rewrite Zlength_correct, cdt_limit_before_length. reflexivity. Qed.

Lemma lim_st_start L a mn : lim_st L a mn mn = (replicate cdt_max_code_len 0, 0).
Proof. unfold lim_st. apply cdt_limit_before_start. lia. Qed.

(** One pass: [vec += base[i+1] - base[i]; limit[i] = vec - 1; vec <<= 1]. *)
Lemma lim_st_succ L a mn i :
  0 <= mn <= i -> i < 22 ->
  lim_st L a mn (i + 1) =
    (upd_Znth i (lim_st L a mn i).1
       ((lim_st L a mn i).2 + (Znth (i + 1) (B_of L a) - Znth i (B_of L a)) - 1),
     ((lim_st L a mn i).2 + (Znth (i + 1) (B_of L a) - Znth i (B_of L a))) * 2).
Proof.
  intros. unfold lim_st at 1. rewrite cdt_limit_before_succ by lia. fold (lim_st L a mn i).
  unfold cdt_limit_step.
  rewrite !cdt_get_Znth by (rewrite Zlength_B_of; lia).
  rewrite insert_upd_Znth by (rewrite Zlength_lim_st; lia).
  rewrite cdt_shiftl_1. reflexivity.
Qed.

(** [vec] when the loop reaches [i]: at most [2 ^ (i - mn)] times the number of symbols with a
    length in [mn .. i - 1]. *)
Lemma lim_st_vec_nat L a mn (n : nat) :
  0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= mn -> mn + Z.of_nat n <= 22 ->
  0 <= (lim_st L a mn (mn + Z.of_nat n)).2 <=
    2 ^ (Z.of_nat n) * (Znth (mn + Z.of_nat n) (B_of L a) - Znth mn (B_of L a)).
Proof.
  intros Ha HL Hmn. induction n as [|n IH]; intros Hn.
  - rewrite Z.add_0_r, lim_st_start. simpl. lia.
  - rewrite Nat2Z.inj_succ. unfold Z.succ.
    replace (mn + (Z.of_nat n + 1)) with (mn + Z.of_nat n + 1) by lia.
    rewrite lim_st_succ by lia. cbn [snd].
    specialize (IH ltac:(lia)).
    pose proof (B_of_mono L a mn (mn + Z.of_nat n) Ha HL ltac:(lia) ltac:(lia)).
    pose proof (B_of_mono L a (mn + Z.of_nat n) (mn + Z.of_nat n + 1) Ha HL ltac:(lia) ltac:(lia)).
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat n) ltac:(lia) ltac:(lia)).
    nia.
Qed.

Lemma lim_st_vec L a mn i :
  0 <= a <= Zlength L -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= mn <= i -> i <= 22 ->
  0 <= (lim_st L a mn i).2 <= 2 ^ (i - mn) * (Znth i (B_of L a) - Znth mn (B_of L a)).
Proof.
  intros Ha HL Hmn Hi.
  pose proof (lim_st_vec_nat L a mn (Z.to_nat (i - mn)) Ha HL ltac:(lia) ltac:(lia)) as H.
  replace (mn + Z.of_nat (Z.to_nat (i - mn))) with i in H by lia.
  replace (Z.of_nat (Z.to_nat (i - mn))) with (i - mn) in H by lia. exact H.
Qed.

(** In the loop ([mn <= i <= 21]): the counts read, [base[i+1] - base[i]], are at most [a], and
    [vec] with them added, the value [limit[i]] is one less than and [vec <<= 1] doubles, is at
    most [258 * 2 ^ 21]. *)
Lemma lim_st_bounds L a mn i :
  0 <= a <= Zlength L -> a <= 258 -> Forall (fun x => 0 <= x <= 21) (sublist 0 a L) ->
  0 <= mn <= i -> i <= 21 ->
  0 <= (lim_st L a mn i).2 /\
  0 <= Znth (i + 1) (B_of L a) - Znth i (B_of L a) <= a /\
  (lim_st L a mn i).2 + (Znth (i + 1) (B_of L a) - Znth i (B_of L a)) <= 258 * 2 ^ 21.
Proof.
  intros Ha Ha' HL Hmn Hi.
  pose proof (lim_st_vec L a mn i Ha HL Hmn ltac:(lia)) as Hv.
  pose proof (B_of_mono L a mn i Ha HL ltac:(lia) ltac:(lia)).
  pose proof (B_of_mono L a i (i + 1) Ha HL ltac:(lia) ltac:(lia)).
  pose proof (B_of_bounds L a (i + 1) Ha HL ltac:(lia)).
  pose proof (B_of_bounds L a i Ha HL ltac:(lia)).
  pose proof (B_of_bounds L a mn Ha HL ltac:(lia)).
  assert (1 <= 2 ^ (i - mn) <= 2 ^ 21).
  { split; [pose proof (Z.pow_pos_nonneg 2 (i - mn) ltac:(lia) ltac:(lia)); lia|].
    apply Z.pow_le_mono_r; lia. }
  change (2 ^ 21) with 2097152 in *. nia.
Qed.

(** The entry [limit[l]] set by the pass for [l], not changed by later passes. *)
Lemma lim_st_Znth L a mn l (n : nat) :
  0 <= mn <= l -> l + 1 + Z.of_nat n <= 22 ->
  Znth l (lim_st L a mn (l + 1 + Z.of_nat n)).1 =
    (lim_st L a mn l).2 + (Znth (l + 1) (B_of L a) - Znth l (B_of L a)) - 1.
Proof.
  intros Hl. induction n as [|n IH]; intros Hn.
  - rewrite Z.add_0_r, lim_st_succ by lia. cbn [fst].
    rewrite Znth_upd_Znth_same by (rewrite ?Zlength_lim_st; lia). reflexivity.
  - rewrite Nat2Z.inj_succ. unfold Z.succ.
    replace (l + 1 + (Z.of_nat n + 1)) with (l + 1 + Z.of_nat n + 1) by lia.
    rewrite lim_st_succ by lia. cbn [fst].
    rewrite Znth_upd_Znth_diff by lia. apply IH. lia.
Qed.

(** When the loop stops at [i]: the state after the pass for [mx], or the start if
    [mn > mx]. *)
Lemma lim_st_exit L a mn mx i :
  mn <= i <= Z.max mn (mx + 1) -> mx < i -> lim_st L a mn i = lim_st L a mn (mx + 1).
Proof.
  intros. destruct (Z_le_gt_dec mn (mx + 1)).
  - replace i with (mx + 1) by lia. reflexivity.
  - replace i with mn by lia. unfold lim_st. rewrite !cdt_limit_before_start by lia. reflexivity.
Qed.

(** The finished [limit]. *)
Definition lim_of (L : list Z) (a mn mx : Z) : list Z := (lim_st L a mn (mx + 1)).1.

Lemma lim_of_def L a mn mx : lim_of L a mn mx = (lim_st L a mn (mx + 1)).1.
Proof. reflexivity. Qed.

Lemma Zlength_lim_of L a mn mx : Zlength (lim_of L a mn mx) = 23.
Proof. apply Zlength_lim_st. Qed.

(** [(limit[i - 1] + 1) << 1] (huffman.c:199) is [vec] when the loop of huffman.c:193 reached
    [i]. *)
Lemma lim_of_Znth L a mn mx i :
  0 <= mn -> mn + 1 <= i <= mx -> mx <= 21 ->
  (Znth (i - 1) (lim_of L a mn mx) + 1) * 2 = (lim_st L a mn i).2.
Proof.
  intros. unfold lim_of.
  replace (mx + 1) with (i - 1 + 1 + Z.of_nat (Z.to_nat (mx + 1 - i))) by lia.
  rewrite lim_st_Znth by lia.
  assert (E : lim_st L a mn i = lim_st L a mn (i - 1 + 1)) by (f_equal; lia).
  rewrite E, lim_st_succ by lia. cbn [snd]. lia.
Qed.

(** * The fix-up of [base] (huffman.c:198-199)

    [fix_st L a mn mx i]: [base] when the loop reaches [i], from the prefix sums. *)
Definition fix_st (L : list Z) (a mn mx i : Z) : list Z :=
  cdt_base_before (lim_of L a mn mx) mn i (B_of L a).

Lemma Zlength_fix_st L a mn mx i : Zlength (fix_st L a mn mx i) = 23.
Proof.
  unfold fix_st. rewrite Zlength_correct, cdt_base_before_length, <- Zlength_correct.
  apply Zlength_B_of.
Qed.

Lemma fix_st_start L a mn mx : fix_st L a mn mx (mn + 1) = B_of L a.
Proof. unfold fix_st. apply cdt_base_before_start. lia. Qed.

(** One pass: [base[i] = ((limit[i-1] + 1) << 1) - base[i]]. *)
Lemma fix_st_succ L a mn mx i :
  0 <= mn -> mn + 1 <= i < 23 ->
  fix_st L a mn mx (i + 1) =
    upd_Znth i (fix_st L a mn mx i)
      ((Znth (i - 1) (lim_of L a mn mx) + 1) * 2 - Znth i (fix_st L a mn mx i)).
Proof.
  intros. unfold fix_st at 1. rewrite cdt_base_before_succ by lia. fold (fix_st L a mn mx i).
  unfold cdt_base_step.
  rewrite (cdt_get_Znth (lim_of L a mn mx)) by (rewrite Zlength_lim_of; lia).
  rewrite (cdt_get_Znth (fix_st L a mn mx i)) by (rewrite Zlength_fix_st; lia).
  rewrite insert_upd_Znth by (rewrite Zlength_fix_st; lia).
  rewrite cdt_shiftl_1. reflexivity.
Qed.

Lemma fix_st_Znth_ge L a mn mx (n : nat) k :
  0 <= mn -> mn + 1 + Z.of_nat n <= k -> k < 23 ->
  Znth k (fix_st L a mn mx (mn + 1 + Z.of_nat n)) = Znth k (B_of L a).
Proof.
  intros Hmn. induction n as [|n IH]; intros Hk Hk'.
  - rewrite Z.add_0_r, fix_st_start. reflexivity.
  - rewrite Nat2Z.inj_succ. unfold Z.succ.
    replace (mn + 1 + (Z.of_nat n + 1)) with (mn + 1 + Z.of_nat n + 1) by lia.
    rewrite fix_st_succ by lia. rewrite Znth_upd_Znth_diff by lia. apply IH; lia.
Qed.

(** In the loop, [base[i]] still holds the prefix sum. *)
Lemma fix_st_Znth_here L a mn mx i :
  0 <= mn -> mn + 1 <= i < 23 -> Znth i (fix_st L a mn mx i) = Znth i (B_of L a).
Proof.
  intros.
  assert (E : fix_st L a mn mx i = fix_st L a mn mx (mn + 1 + Z.of_nat (Z.to_nat (i - mn - 1))))
    by (f_equal; lia).
  rewrite E. apply fix_st_Znth_ge; lia.
Qed.

Lemma fix_st_exit L a mn mx i :
  mn + 1 <= i <= Z.max (mn + 1) (mx + 1) -> mx < i ->
  fix_st L a mn mx i = fix_st L a mn mx (mx + 1).
Proof.
  intros. destruct (Z_le_gt_dec (mn + 1) (mx + 1)).
  - replace i with (mx + 1) by lia. reflexivity.
  - replace i with (mn + 1) by lia. unfold fix_st. rewrite !cdt_base_before_start by lia.
    reflexivity.
Qed.

(** * The Oracle function

    [create_decode_tables] (the copy of [createDecodeTables]) on the first [a] lengths, in the
    names above: the loops of [cdt_loops] run on those [a] lengths from the Oracle's initial
    state. *)
Lemma create_decode_tables_st L a mn mx :
  0 <= a <= Zlength L ->
  create_decode_tables (sublist 0 a L) mn mx =
    {| dt_limit := lim_of L a mn mx;
       dt_base := fix_st L a mn mx (mx + 1);
       dt_perm := (perm_st L a mn (mx + 1) 0).1;
       dt_min_len := mn |}.
Proof.
  intros. unfold create_decode_tables, cdt_loops. cbv zeta.
  rewrite length_sublist_0 by lia.
  unfold fix_st, lim_of, lim_st, B_of, sum_st, cnt_st, perm_st.
  change (Z.to_nat 0) with O. cbn [cdt_perm_inner].
  change (Z.of_nat cdt_max_code_len) with 23.
  reflexivity.
Qed.

(** The states above are what the VST proof's invariants are written in; [simpl] (which VST's
    [forward] runs on the arrays it reads) must not unfold them: on the 23 entries of [base] and
    [limit] it would expand every pass of the copy's loops, each of which mentions the array
    before it several times. *)
Arguments perm_st : simpl never.
Arguments cnt_st : simpl never.
Arguments sum_st : simpl never.
Arguments B_of : simpl never.
Arguments lim_st : simpl never.
Arguments lim_of : simpl never.
Arguments fix_st : simpl never.
