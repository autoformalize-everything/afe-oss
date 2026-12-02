import Bzip2.Proofs.Compress.MainSort.Basic

/-!
# The scan of a big bucket, on lists

This module proves `scan_spec : Basic.ScanSpec`: what the scan of a big bucket `ss` does
(`blocksort.c:923-934`), said of lists in place of arrays. The scan reads the places of the big
bucket in turn: the forward scan (`blocksort.c:923-928`) from the start of the bucket up to
`copyStart[ss]`, which moves on whenever the scan writes to the small bucket `[ss, ss]`, and the
backward scan (`blocksort.c:929-934`) from the end of the bucket down to `copyEnd[ss]`. For the
rotation `a` that a place holds, it takes the rotation `pred a` before it, whose byte is
`c1 = col a` (`blocksort.c:924-925`, `blocksort.c:930-931`), and unless the big bucket of `c1` is
done (`blocksort.c:926`, `blocksort.c:932`), writes it to the next free place of the small bucket
`[c1, ss]` (`blocksort.c:927`, `blocksort.c:933`). `Basic.ScanStep` is one such step, on the list
`stream` of the places of the big bucket and one list `out c` for each small bucket `[c, ss]`.

The proof is by induction along the steps of the scan (`Relation.ReflTransGen.tail`), with
`ScanInv`, the eight conclusions of `Basic.ScanSpec` for a state `(S, o, t)`, as the invariant: it
holds at the start (`ScanInv.init`), and each of the three kinds of step keeps it
(`ScanInv.skip`, `ScanInv.self`, `ScanInv.other`; `ScanInv.step`). The steps that write append
`pred a`, for the entry `a = S[t]` read, to the stream or to an out list, and what they have to
show is that the list stays in order and has no repeat. The list is the entries `L0` at the start
(for the stream) followed by `pred b` for the entries `b` read before `a` that went to it
(`ScanInv.stream_eq`, `ScanInv.out_eq`). Such a `b` is `R`-below `a`, as the stream is in order and
`b` is before `a`, and has the same byte before it as `a`, so `R (pred b) (pred a)` by
monotonicity (`filterMap_le_pred`); and `b ≠ a` as the stream has no repeat, so
`pred b ≠ pred a` as `pred` is one-to-one (`pred_not_mem_filterMap`). The entries at the start are
`R`-below `pred a`, and not equal to it, by the hypotheses on them (`stream_le_pred`,
`stream_not_mem_pred`).

Edge cases: the scan may read an entry that it appended itself (that is how `[ss, ss]` gets its
order), so the stream is read up to its present length only (`ScanInv.le`, and the steps need
`t < S.length`); and when the big bucket of `col a` is done nothing is written (`ScanInv.skip`).
The proof does not need the order `R` to be transitive or total: the stream is in order in the
sense of `List.Pairwise R` for the entries in the order they are read, and `ScanHyp.mono` compares
an entry with each of the entries before it. -/

namespace Bzip2.Proofs.Compress.MainSort.ListScan

/-- What reading the place `a` writes to the list of the bucket `c`: `pred a` if the big bucket of
`col a` is not done and `col a = c`, and nothing otherwise. The lists the scan builds are the
`filterMap` of this over the places read. -/
def entry (pred col : Nat → Nat) (done : Nat → Bool) (c a : Nat) : Option Nat :=
  if done (col a) = false ∧ col a = c then some (pred a) else none

/-- The hypotheses of `Basic.ScanSpec` that the proof uses, bundled: the scan is monotone, `pred`
keeps `Elem` for the entries that go to the stream and is one-to-one on `Elem`, and the entries
`L0` at the start are `Elem`, in order, without repeat, `R`-below the entries that `pred` makes of
the entries that go to the stream, and not equal to them. -/
structure ScanHyp (pred col : Nat → Nat) (ss : Nat) (R : Nat → Nat → Prop) (Elem : Nat → Prop)
    (L0 : List Nat) : Prop where
  /-- `R a b` and the same byte before them give `R (pred a) (pred b)` -/
  mono : ∀ a b, Elem a → Elem b → R a b → col a = col b → R (pred a) (pred b)
  /-- `pred` keeps `Elem` for an entry that goes to the stream -/
  closed : ∀ a, Elem a → col a = ss → Elem (pred a)
  /-- the entries at the start are `Elem` -/
  elem0 : ∀ l ∈ L0, Elem l
  /-- the entries at the start are in order -/
  sorted0 : L0.Pairwise R
  /-- the entries at the start are `R`-below what goes to the stream -/
  base : ∀ l ∈ L0, ∀ a, Elem a → col a = ss → R l (pred a)
  /-- the entries at the start have no repeat -/
  nodup0 : L0.Nodup
  /-- `pred` is one-to-one on `Elem` -/
  inj : ∀ a b, Elem a → Elem b → pred a = pred b → a = b
  /-- what goes to the stream is not an entry at the start -/
  disj : ∀ l ∈ L0, ∀ a, Elem a → col a = ss → pred a ≠ l

/-- What holds of the state `(S, o, t)` of a scan that started with the stream `L0`: the
conclusions of `Basic.ScanSpec`. -/
structure ScanInv (pred col : Nat → Nat) (done : Nat → Bool) (ss : Nat) (R : Nat → Nat → Prop)
    (Elem : Nat → Prop) (L0 : List Nat) (S : List Nat) (o : Nat → List Nat) (t : Nat) :
    Prop where
  /-- no more places were read than there are -/
  le : t ≤ S.length
  /-- the stream is in order -/
  sorted : S.Pairwise R
  /-- every entry of the stream is `Elem` -/
  elem : ∀ a ∈ S, Elem a
  /-- the stream has no repeat -/
  nodup : S.Nodup
  /-- the stream is `L0` and what the places read wrote to `[ss, ss]` -/
  stream_eq : S = L0 ++ (S.take t).filterMap (entry pred col done ss)
  /-- the out list of `c ≠ ss` is what the places read wrote to `[c, ss]` -/
  out_eq : ∀ c, c ≠ ss → o c = (S.take t).filterMap (entry pred col done c)
  /-- every out list is in order -/
  out_sorted : ∀ c, (o c).Pairwise R
  /-- a property of the entries at the start that `pred` keeps for what goes to the stream is
  had by the whole stream -/
  closure : ∀ P : Nat → Prop, (∀ l ∈ L0, P l) →
    (∀ a, Elem a → P a → col a = ss → P (pred a)) → ∀ a ∈ S, P a

variable {pred col : Nat → Nat} {done : Nat → Bool} {ss : Nat} {R : Nat → Nat → Prop}
  {Elem : Nat → Prop} {L0 : List Nat} {S : List Nat} {o : Nat → List Nat} {t : Nat}

/-! ### Lists -/

/-- A list is its first `t` entries, the entry `t` and the rest. -/
theorem split_at (S : List Nat) {t : Nat} (ht : t < S.length) :
    S = S.take t ++ S[t] :: S.drop (t + 1) := by
  rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]

/-- In a list in order the entries before the entry `t` are `R`-below it. -/
theorem pairwise_before {S : List Nat} (h : S.Pairwise R) {t : Nat} (ht : t < S.length) :
    ∀ a ∈ S.take t, R a S[t] := by
  intro a ha
  have h' : (S.take t ++ S[t] :: S.drop (t + 1)).Pairwise R := by
    rw [← split_at S ht]; exact h
  exact (List.pairwise_append.1 h').2.2 a ha S[t] (List.mem_cons_self ..)

/-- In a list without repeat the entry `t` is not among the entries before it. -/
theorem getElem_not_mem_take {S : List Nat} (h : S.Nodup) {t : Nat} (ht : t < S.length) :
    S[t] ∉ S.take t := by
  intro hmem
  have h' : (S.take t ++ S[t] :: S.drop (t + 1)).Nodup := by
    rw [← split_at S ht]; exact h
  exact (List.nodup_append.1 h').2.2 _ hmem S[t] (List.mem_cons_self ..) rfl

/-- The first `t + 1` entries are the first `t` and the entry `t`. -/
theorem take_succ_getElem {S : List Nat} {t : Nat} (ht : t < S.length) :
    S.take (t + 1) = S.take t ++ [S[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]; rfl

/-- A `filterMap` over one more entry is the same if the entry is dropped. -/
theorem filterMap_take_succ_none (f : Nat → Option Nat) {S : List Nat} {t : Nat}
    (ht : t < S.length) (h : f S[t] = none) :
    (S.take (t + 1)).filterMap f = (S.take t).filterMap f := by
  rw [take_succ_getElem ht, List.filterMap_append]; simp [h]

/-- A `filterMap` over one more entry has what the entry gives at its end. -/
theorem filterMap_take_succ_some (f : Nat → Option Nat) {S : List Nat} {t : Nat}
    (ht : t < S.length) {y : Nat} (h : f S[t] = some y) :
    (S.take (t + 1)).filterMap f = (S.take t).filterMap f ++ [y] := by
  rw [take_succ_getElem ht, List.filterMap_append]; simp [h]

/-! ### What a place read writes -/

/-- Reading a place writes `pred a` to the list of the bucket of `col a`, if its big bucket is not
done. -/
theorem entry_some {a c : Nat} (hd : done (col a) = false) (hc : col a = c) :
    entry pred col done c a = some (pred a) := by
  subst hc; simp [entry, hd]

/-- Reading a place writes nothing to the list of a bucket other than the one of `col a`. -/
theorem entry_of_ne {a c : Nat} (h : col a ≠ c) : entry pred col done c a = none := by
  simp [entry, h]

/-- Reading a place whose big bucket is done writes nothing. -/
theorem entry_of_done {a c : Nat} (hd : done (col a) = true) :
    entry pred col done c a = none := by
  simp [entry, hd]

/-- What reading `a` writes to the list of `c`, in terms of `a`. -/
theorem entry_eq_some {a c y : Nat} :
    entry pred col done c a = some y ↔ (done (col a) = false ∧ col a = c) ∧ pred a = y := by
  unfold entry
  by_cases h : done (col a) = false ∧ col a = c <;> simp [h]

/-! ### What is written is in order, and new -/

/-- What the places before the entry `t` wrote to the list of `col S[t]` is `R`-below what reading
the entry `t` writes to it, if the stream is in order and the scan is monotone. -/
theorem filterMap_le_pred (H : ScanHyp pred col ss R Elem L0) {S : List Nat} {t : Nat}
    (hsorted : S.Pairwise R) (helem : ∀ a ∈ S, Elem a) (ht : t < S.length) {c : Nat}
    (hc : col S[t] = c) :
    ∀ y ∈ (S.take t).filterMap (entry pred col done c), R y (pred S[t]) := by
  intro y hy
  obtain ⟨a, ha, hea⟩ := List.mem_filterMap.1 hy
  obtain ⟨⟨_, hca⟩, hpa⟩ := entry_eq_some.1 hea
  have := H.mono a S[t] (helem a (List.mem_of_mem_take ha)) (helem _ (List.getElem_mem ht))
    (pairwise_before hsorted ht a ha) (by rw [hca, hc])
  rwa [hpa] at this

/-- What reading the entry `t` writes is not among what the places before it wrote, if the stream
has no repeat and `pred` is one-to-one. -/
theorem pred_not_mem_filterMap (H : ScanHyp pred col ss R Elem L0) {S : List Nat} {t : Nat}
    (hnodup : S.Nodup) (helem : ∀ a ∈ S, Elem a) (ht : t < S.length) {c : Nat} :
    pred S[t] ∉ (S.take t).filterMap (entry pred col done c) := by
  intro hy
  obtain ⟨a, ha, hea⟩ := List.mem_filterMap.1 hy
  obtain ⟨_, hpa⟩ := entry_eq_some.1 hea
  have h := H.inj a S[t] (helem a (List.mem_of_mem_take ha)) (helem _ (List.getElem_mem ht)) hpa
  exact getElem_not_mem_take hnodup ht (by rw [← h]; exact ha)

/-- Every entry of the stream is `R`-below what reading the entry `t` writes to the stream. -/
theorem stream_le_pred (H : ScanHyp pred col ss R Elem L0)
    (h : ScanInv pred col done ss R Elem L0 S o t) (ht : t < S.length) (hc : col S[t] = ss) :
    ∀ y ∈ S, R y (pred S[t]) := by
  intro y hy
  have hy' : y ∈ L0 ++ (S.take t).filterMap (entry pred col done ss) := by
    rw [← h.stream_eq]; exact hy
  rcases List.mem_append.1 hy' with hy0 | hy1
  · exact H.base y hy0 S[t] (h.elem _ (List.getElem_mem ht)) hc
  · exact filterMap_le_pred H h.sorted h.elem ht hc y hy1

/-- What reading the entry `t` writes to the stream is not in the stream. -/
theorem stream_not_mem_pred (H : ScanHyp pred col ss R Elem L0)
    (h : ScanInv pred col done ss R Elem L0 S o t) (ht : t < S.length) (hc : col S[t] = ss) :
    pred S[t] ∉ S := by
  intro hy
  have hy' : pred S[t] ∈ L0 ++ (S.take t).filterMap (entry pred col done ss) := by
    rw [← h.stream_eq]; exact hy
  rcases List.mem_append.1 hy' with hy0 | hy1
  · exact H.disj _ hy0 S[t] (h.elem _ (List.getElem_mem ht)) hc rfl
  · exact pred_not_mem_filterMap H h.nodup h.elem ht hy1

/-! ### The invariant, step by step -/

/-- At the start the invariant holds. -/
theorem ScanInv.init (H : ScanHyp pred col ss R Elem L0) :
    ScanInv pred col done ss R Elem L0 L0 (fun _ => []) 0 where
  le := Nat.zero_le _
  sorted := H.sorted0
  elem := H.elem0
  nodup := H.nodup0
  stream_eq := by simp
  out_eq := fun _ _ => by simp
  out_sorted := fun _ => List.Pairwise.nil
  closure := fun _ h0 _ => h0

/-- A step that reads a place whose big bucket is done keeps the invariant. -/
theorem ScanInv.skip (h : ScanInv pred col done ss R Elem L0 S o t) {a : Nat}
    (ht : t < S.length) (ha : S[t]! = a) (hd : done (col a) = true) :
    ScanInv pred col done ss R Elem L0 S o (t + 1) := by
  have ha' : S[t] = a := (getElem!_pos S t ht).symm.trans ha
  subst ha'
  exact
    { le := ht
      sorted := h.sorted
      elem := h.elem
      nodup := h.nodup
      stream_eq := by rw [filterMap_take_succ_none _ ht (entry_of_done hd)]; exact h.stream_eq
      out_eq := fun c hc => by
        rw [filterMap_take_succ_none _ ht (entry_of_done hd)]; exact h.out_eq c hc
      out_sorted := h.out_sorted
      closure := h.closure }

/-- A step that reads a place whose byte before it is `ss`, with its big bucket not done, and
appends the rotation before it to the stream keeps the invariant. -/
theorem ScanInv.self (H : ScanHyp pred col ss R Elem L0)
    (h : ScanInv pred col done ss R Elem L0 S o t) {a : Nat} (ht : t < S.length)
    (ha : S[t]! = a) (hd : done (col a) = false) (hc : col a = ss) :
    ScanInv pred col done ss R Elem L0 (S ++ [pred a]) o (t + 1) := by
  have ha' : S[t] = a := (getElem!_pos S t ht).symm.trans ha
  subst ha'
  have hmem : S[t] ∈ S := List.getElem_mem ht
  have htake : (S ++ [pred S[t]]).take (t + 1) = S.take (t + 1) :=
    List.take_append_of_le_length ht
  exact
    { le := by simp only [List.length_append, List.length_singleton]; omega
      sorted := by
        rw [List.pairwise_append]
        refine ⟨h.sorted, List.pairwise_singleton _ _, fun y hy b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact stream_le_pred H h ht hc y hy
      elem := fun b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · exact h.elem b hb
        · rw [List.mem_singleton] at hb; subst hb
          exact H.closed _ (h.elem _ hmem) hc
      nodup := by
        rw [List.nodup_append]
        refine ⟨h.nodup, List.pairwise_singleton _ _, fun y hy b hb => ?_⟩
        rw [List.mem_singleton] at hb; subst hb
        exact fun e => stream_not_mem_pred H h ht hc (e ▸ hy)
      stream_eq := by
        rw [htake, filterMap_take_succ_some _ ht (entry_some hd hc), ← List.append_assoc,
          ← h.stream_eq]
      out_eq := fun c hcs => by
        rw [htake, filterMap_take_succ_none _ ht (entry_of_ne (by rw [hc]; exact Ne.symm hcs))]
        exact h.out_eq c hcs
      out_sorted := h.out_sorted
      closure := fun P h0 hstep b hb => by
        rcases List.mem_append.1 hb with hb | hb
        · exact h.closure P h0 hstep b hb
        · rw [List.mem_singleton] at hb; subst hb
          exact hstep _ (h.elem _ hmem) (h.closure P h0 hstep _ hmem) hc }

/-- A step that reads a place whose byte before it is not `ss`, with its big bucket not done, and
appends the rotation before it to the out list of the byte keeps the invariant. -/
theorem ScanInv.other (H : ScanHyp pred col ss R Elem L0)
    (h : ScanInv pred col done ss R Elem L0 S o t) {a : Nat} (ht : t < S.length)
    (ha : S[t]! = a) (hd : done (col a) = false) (hc : col a ≠ ss) :
    ScanInv pred col done ss R Elem L0 S
      (Function.update o (col a) (o (col a) ++ [pred a])) (t + 1) := by
  have ha' : S[t] = a := (getElem!_pos S t ht).symm.trans ha
  subst ha'
  exact
    { le := ht
      sorted := h.sorted
      elem := h.elem
      nodup := h.nodup
      stream_eq := by rw [filterMap_take_succ_none _ ht (entry_of_ne hc)]; exact h.stream_eq
      out_eq := fun c hcs => by
        by_cases hcc : c = col S[t]
        · subst hcc
          rw [Function.update_self, h.out_eq _ hcs,
            filterMap_take_succ_some _ ht (entry_some hd rfl)]
        · rw [Function.update_of_ne hcc, h.out_eq c hcs,
            filterMap_take_succ_none _ ht (entry_of_ne (Ne.symm hcc))]
      out_sorted := fun c => by
        by_cases hcc : c = col S[t]
        · subst hcc
          rw [Function.update_self, List.pairwise_append]
          refine ⟨h.out_sorted _, List.pairwise_singleton _ _, fun y hy b hb => ?_⟩
          rw [List.mem_singleton] at hb; subst hb
          rw [h.out_eq _ hc] at hy
          exact filterMap_le_pred H h.sorted h.elem ht rfl y hy
        · rw [Function.update_of_ne hcc]; exact h.out_sorted c
      closure := h.closure }

/-- Every step of the scan keeps the invariant. -/
theorem ScanInv.step (H : ScanHyp pred col ss R Elem L0) {s s' : Basic.ScanState}
    (hs : Basic.ScanStep pred col done ss s s')
    (h : ScanInv pred col done ss R Elem L0 s.stream s.out s.t) :
    ScanInv pred col done ss R Elem L0 s'.stream s'.out s'.t := by
  cases hs with
  | skip S o t ht hd => exact h.skip ht rfl hd
  | self S o t ht hd hc => exact h.self H ht rfl hd hc
  | other S o t ht hd hc => exact h.other H ht rfl hd hc

/-- Every state a scan reaches from the entries `L0` has the invariant. -/
theorem ScanInv.of_reach (H : ScanHyp pred col ss R Elem L0) {s : Basic.ScanState}
    (hs : Relation.ReflTransGen (Basic.ScanStep pred col done ss) ⟨L0, fun _ => [], 0⟩ s) :
    ScanInv pred col done ss R Elem L0 s.stream s.out s.t := by
  induction hs with
  | refl => exact ScanInv.init H
  | tail _ hs ih => exact ScanInv.step H hs ih

/-- What the scan of a big bucket does, on lists (`blocksort.c:923-934`): see `Basic.ScanSpec`. -/
theorem scan_spec : Basic.ScanSpec := by
  unfold Basic.ScanSpec
  intro pred col done ss R Elem L0 _htrans _htotal hmono hclosed helem0 hsorted0 hbase hnodup0
    hinj hdisj s hs
  have H : ScanHyp pred col ss R Elem L0 :=
    ⟨hmono, hclosed, helem0, hsorted0, hbase, hnodup0, hinj, hdisj⟩
  have h := ScanInv.of_reach H hs
  exact ⟨h.le, h.sorted, h.elem, h.nodup, h.stream_eq, h.out_eq, h.out_sorted, h.closure⟩

end Bzip2.Proofs.Compress.MainSort.ListScan
