import fn.sendMTFValues.State

/-!
# `sendMTFValues`, choosing the tables: the Oracle's loops

The Oracle's `choose` (restated in `Bzip2.Proofs.Huffman.Choose`) as folds that the lifted loops
follow one iteration at a time:

* `initialLens_eq`: the initial tables (`compress.c:283-316`) as `parts`/`grow`;
* `grps`, `groupsLoop_eq`: the loop over the groups of 50 symbols (`compress.c:342-435`);
* `groupCosts_get`: the cost of a group under table `t` is the sum `gsum` (`compress.c:389-392`);
* `bestTable_eq`: the choice of the table (`compress.c:399-401`);
* `countRange`, `bump_get`, `CountsOK`: the symbol counts, and their bounds
  (`compress.c:430-431`).

Nothing here is about the lifted code.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Oracle.Compress.Huffman
open Bzip2.Proofs.Huffman.Choose
open Bzip2.Proofs.Huffman.Loops
open private initialLens from Bzip2.Oracle.Compress.Huffman

/-! ## Sums over a stretch of symbols -/

/-- `f a + f (a + 1) + ... + f (a + n - 1)`. -/
def gsum (f : Nat → Nat) (a n : Nat) : Nat := ((List.range' a n).map f).sum

theorem gsum_zero (f : Nat → Nat) (a : Nat) : gsum f a 0 = 0 := rfl

theorem gsum_succ (f : Nat → Nat) (a n : Nat) : gsum f a (n + 1) = gsum f a n + f (a + n) := by
  unfold gsum
  rw [List.range'_concat]
  simp

theorem gsum_le (f : Nat → Nat) (a n B : Nat) (h : ∀ i, a ≤ i → i < a + n → f i ≤ B) :
    gsum f a n ≤ n * B := by
  induction n with
  | zero => simp [gsum_zero]
  | succ n ih =>
    rw [gsum_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i h1 h2 => h i h1 (by omega)) (h _ (by omega) (by omega))

theorem gsum_split (f : Nat → Nat) (a n k : Nat) :
    gsum f a (n + k) = gsum f a n + gsum f (a + n) k := by
  induction k with
  | zero => simp [gsum_zero]
  | succ k ih =>
    rw [show n + (k + 1) = n + k + 1 from rfl, gsum_succ, ih, gsum_succ, Nat.add_assoc a n k]
    omega

theorem gsum_mono (f : Nat → Nat) (a n k : Nat) (h : n ≤ k) : gsum f a n ≤ gsum f a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gsum_split]
  omega

/-! ## The symbol counts of the block -/

private theorem sum_modify_range (a : Array Nat) (k : Nat) (hk : k < a.size) :
    gsum (fun v => (a.modify k (· + 1))[v]!) 0 a.size = gsum (fun v => a[v]!) 0 a.size + 1 := by
  have key : ∀ n, gsum (fun v => (a.modify k (· + 1))[v]!) 0 n =
      gsum (fun v => a[v]!) 0 n + (if k < n then 1 else 0) := by
    intro n
    induction n with
    | zero => simp [gsum_zero]
    | succ n ih =>
      rw [gsum_succ, gsum_succ, ih, getElem!_modify, Nat.zero_add]
      by_cases h : k = n
      · subst h
        simp [hk]
        omega
      · have : (k < n + 1) = (k < n) := by
          apply propext; omega
        simp [h, this]
        omega
  rw [key, if_pos hk]

private theorem freq_fold (l : List UInt16) (a : Array Nat) (h : ∀ s ∈ l, s.toNat < a.size) :
    (l.foldl (fun acc s => acc.modify s.toNat (· + 1)) a).size = a.size ∧
      gsum (fun v => (l.foldl (fun acc s => acc.modify s.toNat (· + 1)) a)[v]!) 0 a.size =
        gsum (fun v => a[v]!) 0 a.size + l.length := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (a.modify x.toNat (· + 1)) (fun s hs => by
      rw [Array.size_modify]; exact h s (by simp [hs]))
    rw [Array.size_modify] at this
    refine ⟨this.1, ?_⟩
    rw [List.foldl_cons, this.2, sum_modify_range a _ hx]
    simp only [List.length_cons]
    omega

theorem symbolFreq_eq_fold (mtfv : Array UInt16) (alpha : Nat) :
    symbolFreq mtfv alpha =
      mtfv.toList.foldl (fun acc s => acc.modify s.toNat (· + 1)) (Array.replicate alpha 0) := by
  unfold symbolFreq
  simp only [Id.run, ← Array.forIn_toList, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl

/-- The counts of the symbols add up to the number of symbols. -/
theorem symbolFreq_sum (mtfv : Array UInt16) (alpha : Nat)
    (h : ∀ i < mtfv.size, (mtfv[i]!).toNat < alpha) :
    gsum (fun v => (symbolFreq mtfv alpha)[v]!) 0 alpha = mtfv.size := by
  have hl : ∀ s ∈ mtfv.toList, s.toNat < (Array.replicate alpha 0 : Array Nat).size := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    have hi' : i < mtfv.size := by simpa using hi
    have := h i hi'
    rw [getElem!_pos mtfv i hi'] at this
    simpa using this
  have := (freq_fold mtfv.toList (Array.replicate alpha 0) hl).2
  rw [← symbolFreq_eq_fold, Array.size_replicate] at this
  rw [this]
  have z : ∀ n, gsum (fun v => (Array.replicate alpha 0 : Array Nat)[v]!) 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [gsum_succ, ih, getElem!_replicate]
      split <;> rfl
  rw [z]
  simp

/-! ## The initial tables (`compress.c:283-316`) -/

/-- The range grows while its frequency is below the target (`compress.c:288-293`): `e` is one
past its last symbol (the C's `ge + 1`), `a` its frequency. -/
def grow (f : Nat → Nat) (alpha tFreq : Nat) (e a : Nat) : Nat × Nat :=
  if _ : a < tFreq ∧ e < alpha then grow f alpha tFreq (e + 1) (a + f e) else (e, a)
termination_by alpha - e

/-- On odd steps the last symbol is given back (`compress.c:295-300`). -/
def giveBack (f : Nat → Nat) (nG nPart gs : Nat) (p : Nat × Nat) : Nat × Nat :=
  if gs + 1 < p.1 ∧ nPart ≠ nG ∧ nPart ≠ 1 ∧ (nG - nPart) % 2 = 1 then
    (p.1 - 1, p.2 - f (p.1 - 1))
  else p

/-- The end and the frequency of the range of part `nPart`, which starts at `gs`
(`compress.c:287-300`). -/
def cutAt (f : Nat → Nat) (alpha nG nPart gs remF : Nat) : Nat × Nat :=
  giveBack f nG nPart gs (grow f alpha (remF / nPart) gs 0)

/-- The initial lengths of the table of the range `[gs, e)` (`compress.c:308-311`). -/
def rangeLens (alpha gs e : Nat) : Array Nat :=
  (Array.range alpha).map fun v => if gs ≤ v ∧ v < e then 0 else 15

/-- The loop over the parts (`compress.c:285-316`). -/
def parts (f : Nat → Nat) (alpha nG : Nat) : Nat → Nat → Nat → Array (Array Nat) →
    Array (Array Nat)
  | 0, _, _, len => len
  | p + 1, gs, remF, len =>
    let r := cutAt f alpha nG (p + 1) gs remF
    parts f alpha nG p r.1 (remF - r.2) (len.set! p (rangeLens alpha gs r.1))

theorem grow_spec (f : Nat → Nat) (alpha tFreq gs : Nat) (e a : Nat) (h1 : gs ≤ e) (h2 : e ≤ alpha)
    (ha : a = gsum f gs (e - gs)) :
    gs ≤ (grow f alpha tFreq e a).1 ∧ (grow f alpha tFreq e a).1 ≤ alpha ∧
      (grow f alpha tFreq e a).2 = gsum f gs ((grow f alpha tFreq e a).1 - gs) := by
  induction e, a using grow.induct f alpha tFreq with
  | case1 e a h ih =>
    rw [grow, dif_pos h]
    refine ih (by omega) (by omega) ?_
    rw [show e + 1 - gs = e - gs + 1 by omega, gsum_succ, ha, show gs + (e - gs) = e by omega]
  | case2 e a h =>
    rw [grow, dif_neg h]
    exact ⟨h1, h2, ha⟩

theorem cutAt_spec (f : Nat → Nat) (alpha nG nPart gs remF : Nat) (h : gs ≤ alpha) :
    gs ≤ (cutAt f alpha nG nPart gs remF).1 ∧ (cutAt f alpha nG nPart gs remF).1 ≤ alpha ∧
      (cutAt f alpha nG nPart gs remF).2 =
        gsum f gs ((cutAt f alpha nG nPart gs remF).1 - gs) := by
  have g := grow_spec f alpha (remF / nPart) gs gs 0 le_rfl h (by simp [gsum_zero])
  unfold cutAt giveBack
  generalize grow f alpha (remF / nPart) gs 0 = p at g ⊢
  split
  · rename_i hc
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    simp only
    have e : p.1 - gs = (p.1 - 1 - gs) + 1 := by omega
    rw [g.2.2, e, gsum_succ, show gs + (p.1 - 1 - gs) = p.1 - 1 by omega]
    omega
  · exact g

/-! ### `parts` is the Oracle's `initialLens` -/

/-- The body of the inner loop of `initialLens`, on `(ge, aFreq)`. -/
private def growBody (mtfFreq : Array Nat) (alphaSize tFreq : Nat) (_ : Unit)
    (s : Int × Nat) : Id (ForInStep (Int × Nat)) :=
  if (decide (s.2 < tFreq) && decide (s.1 < (alphaSize : Int) - 1)) = true then
    pure (ForInStep.yield (s.1 + 1, s.2 + mtfFreq[(s.1 + 1).toNat]!))
  else pure (ForInStep.done (s.1, s.2))

private theorem grow_loop (mtfFreq : Array Nat) (alpha tFreq : Nat) (e a : Nat) :
    forIn Lean.Loop.mk ((e : Int) - 1, a) (growBody mtfFreq alpha tFreq) =
      (pure (((grow (fun v => mtfFreq[v]!) alpha tFreq e a).1 : Int) - 1,
        (grow (fun v => mtfFreq[v]!) alpha tFreq e a).2) : Id _) := by
  induction e, a using grow.induct (fun v => mtfFreq[v]!) alpha tFreq with
  | case1 e a h ih =>
    rw [forIn_loop_unfold, grow, dif_pos h]
    have c : (decide (a < tFreq) && decide ((e : Int) - 1 < (alpha : Int) - 1)) = true := by
      simp; omega
    simp only [growBody, c, ↓reduceIte, pure, Int.sub_add_cancel, Int.toNat_natCast]
    rw [show (e : Int) = ((e + 1 : Nat) : Int) - 1 by omega]
    exact ih
  | case2 e a h =>
    rw [forIn_loop_unfold, grow, dif_neg h]
    have c : (decide (a < tFreq) && decide ((e : Int) - 1 < (alpha : Int) - 1)) = false := by
      simp; omega
    simp only [growBody, c, Bool.false_eq_true, ↓reduceIte, pure]

/-- The body of the outer loop of `initialLens`, on `(len, nPart, remF, gs)`. -/
private def partBody (mtfFreq : Array Nat) (alphaSize nGroups : Nat) (_ : Unit)
    (s : Array (Array Nat) × Nat × Nat × Int) :
    Id (ForInStep (Array (Array Nat) × Nat × Nat × Int)) :=
  if s.2.1 > 0 then do
    let len := s.1
    let nPart := s.2.1
    let remF := s.2.2.1
    let gs := s.2.2.2
    let r ← forIn Lean.Loop.mk (gs - 1, 0) (growBody mtfFreq alphaSize (remF / nPart))
    let jp := fun (ge : Int) (aFreq : Nat) =>
      (pure (ForInStep.yield (
        len.set! (nPart - 1)
          ((Array.range alphaSize).map fun (v : Nat) =>
            if (decide (Int.ofNat v ≥ gs) && decide (Int.ofNat v ≤ ge)) = true then 0 else 15),
        nPart - 1, remF - aFreq, ge + 1)) :
        Id (ForInStep (Array (Array Nat) × Nat × Nat × Int)))
    if (decide (r.1 > gs) && nPart != nGroups && nPart != 1 && (nGroups - nPart) % 2 == 1)
        = true then
      jp (r.1 - 1) (r.2 - mtfFreq[r.1.toNat]!)
    else jp r.1 r.2
  else pure (ForInStep.done (s.1, s.2.1, s.2.2.1, s.2.2.2))

private theorem part_loop (mtfFreq : Array Nat) (alpha nG : Nat) (p : Nat) :
    ∀ (gs remF : Nat) (len : Array (Array Nat)),
      (forIn Lean.Loop.mk (len, p, remF, (gs : Int)) (partBody mtfFreq alpha nG) : Id _).1 =
        parts (fun v => mtfFreq[v]!) alpha nG p gs remF len := by
  induction p with
  | zero =>
    intro gs remF len
    rw [forIn_loop_unfold]
    simp [partBody, parts, pure]
  | succ p ih =>
    intro gs remF len
    rw [forIn_loop_unfold]
    have hg := grow_loop mtfFreq alpha (remF / (p + 1)) gs 0
    have gs_le : gs ≤ (grow (fun v => mtfFreq[v]!) alpha (remF / (p + 1)) gs 0).1 := by
      have : ∀ e a, e ≤ (grow (fun v => mtfFreq[v]!) alpha (remF / (p + 1)) e a).1 := by
        intro e a
        induction e, a using grow.induct (fun v => mtfFreq[v]!) alpha (remF / (p + 1)) with
        | case1 e a h ih => rw [grow, dif_pos h]; omega
        | case2 e a h => rw [grow, dif_neg h]
      exact this _ _
    simp only [partBody, gt_iff_lt, Nat.zero_lt_succ, ↓reduceIte, hg, pure_bind]
    simp only [parts]
    unfold cutAt giveBack
    generalize grow (fun v => mtfFreq[v]!) alpha (remF / (p + 1)) gs 0 = r at gs_le ⊢
    obtain ⟨e, a⟩ := r
    simp only at gs_le ⊢
    have cond : (decide ((gs : Int) < (e : Int) - 1) && (p + 1 != nG) && (p + 1 != 1) &&
        ((nG - (p + 1)) % 2 == 1)) = true ↔
        (gs + 1 < e ∧ p + 1 ≠ nG ∧ p + 1 ≠ 1 ∧ (nG - (p + 1)) % 2 = 1) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, and_assoc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    have lens : ∀ e' : Nat, (Array.range alpha).map (fun (v : Nat) =>
        if (decide (Int.ofNat v ≥ (gs : Int)) && decide (Int.ofNat v ≤ (e' : Int) - 1)) = true
        then 0 else 15) = rangeLens alpha gs e' := by
      intro e'
      unfold rangeLens
      congr 1
      funext v
      have : (decide (Int.ofNat v ≥ (gs : Int)) && decide (Int.ofNat v ≤ (e' : Int) - 1)) = true
          ↔ (gs ≤ v ∧ v < e') := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
        omega
      simp only [this]
    by_cases hc : gs + 1 < e ∧ p + 1 ≠ nG ∧ p + 1 ≠ 1 ∧ (nG - (p + 1)) % 2 = 1
    · rw [if_pos (cond.mpr hc), if_pos hc]
      have e1 : (e : Int) - 1 - 1 = ((e - 1 : Nat) : Int) - 1 := by omega
      have e2 : ((e : Int) - 1).toNat = e - 1 := by omega
      simp only [e1, e2, lens, Int.sub_add_cancel, Nat.add_sub_cancel, pure]
      exact ih _ _ _
    · rw [if_neg (mt cond.mp hc), if_neg hc]
      simp only [lens, Int.sub_add_cancel, Nat.add_sub_cancel, pure]
      exact ih _ _ _

theorem initialLens_eq (mtfFreq : Array Nat) (alpha nMTF nG : Nat) :
    initialLens mtfFreq alpha nMTF nG =
      parts (fun v => mtfFreq[v]!) alpha nG nG 0 nMTF
        (Array.replicate nG (Array.replicate alpha 15)) := by
  have h := part_loop mtfFreq alpha nG nG 0 nMTF
    (Array.replicate nG (Array.replicate alpha 15))
  rw [← h]
  unfold initialLens partBody growBody
  rfl

/-! ### The shape of tables of lengths -/

/-- `len` is `nG` tables of `alpha` lengths, none above 17. -/
structure LenOK (len : Array (Array Nat)) (nG alpha : Nat) : Prop where
  size : len.size = nG
  row : ∀ t < nG, (len[t]!).size = alpha
  le : ∀ t < nG, ∀ v < alpha, (len[t]!)[v]! ≤ 17

theorem rangeLens_get (alpha gs e v : Nat) (h : v < alpha) :
    (rangeLens alpha gs e)[v]! = if gs ≤ v ∧ v < e then 0 else 15 := by
  unfold rangeLens
  rw [getElem!_pos _ v (by simpa using h)]
  simp

theorem rangeLens_size (alpha gs e : Nat) : (rangeLens alpha gs e).size = alpha := by
  simp [rangeLens]

theorem parts_ok (f : Nat → Nat) (alpha nG : Nat) (p : Nat) :
    ∀ gs remF len, LenOK len nG alpha → LenOK (parts f alpha nG p gs remF len) nG alpha := by
  induction p with
  | zero => intro gs remF len h; exact h
  | succ p ih =>
    intro gs remF len h
    refine ih _ _ _ ⟨by simp [h.size], fun t ht => ?_, fun t ht v hv => ?_⟩
    · rw [getElem!_set!]
      split
      · exact rangeLens_size _ _ _
      · exact h.row t ht
    · rw [getElem!_set!]
      split
      · rw [rangeLens_get _ _ _ _ hv]
        split <;> omega
      · exact h.le t ht v hv

theorem replicate_ok (nG alpha : Nat) :
    LenOK (Array.replicate nG (Array.replicate alpha 15)) nG alpha := by
  refine ⟨by simp, fun t ht => ?_, fun t ht v hv => ?_⟩
  · rw [getElem!_replicate, if_pos ht]; simp
  · rw [getElem!_replicate, if_pos ht, getElem!_replicate, if_pos hv]; omega

/-! ## A group of 50 symbols -/

/-- The last symbol of the group that starts at `gs` (`compress.c:349-350`). -/
def geOf (n gs : Nat) : Nat := min (gs + 49) (n - 1)

/-- The symbol at `i`. -/
def sym (mtfv : Array UInt16) (i : Nat) : Nat := (mtfv[i]!).toNat

/-- The cost of the symbols `gs .. gs + n - 1` under table `t`. -/
def costOf (mtfv : Array UInt16) (len : Array (Array Nat)) (t gs n : Nat) : Nat :=
  gsum (fun i => (len[t]!)[sym mtfv i]!) gs n

private theorem modify_all (g : Nat → Nat) (nG : Nat) (cost : Array Nat) (n : Nat) (hn : n ≤ nG)
    (hc : cost.size = nG) :
    ((List.range' 0 n).foldl (fun c t => c.modify t (· + g t)) cost).size = nG ∧
    ∀ t < nG, ((List.range' 0 n).foldl (fun c t => c.modify t (· + g t)) cost)[t]! =
      cost[t]! + (if t < n then g t else 0) := by
  induction n with
  | zero => simp [hc]
  | succ n ih =>
    have := ih (by omega)
    rw [List.range'_concat]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
    refine ⟨by rw [Array.size_modify]; exact this.1, fun t ht => ?_⟩
    rw [getElem!_modify, this.1, this.2 t ht]
    by_cases h : n = t
    · subst h
      simp [show n < nG by omega]
    · have e : (t < n + 1) = (t < n) := by apply propext; omega
      simp [h, e]

theorem groupCosts_get (mtfv : Array UInt16) (nG : Nat) (len : Array (Array Nat)) (gs ge : Nat) :
    ∀ t < nG, (groupCosts mtfv nG len gs ge)[t]! = costOf mtfv len t gs (ge + 1 - gs) := by
  have e : groupCosts mtfv nG len gs ge =
      (List.range' gs (ge + 1 - gs)).foldl
        (fun cost i => (List.range' 0 nG).foldl
          (fun c t => c.modify t (· + (len[t]!)[sym mtfv i]!)) cost)
        (Array.replicate nG 0) := by
    unfold groupCosts sym
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rfl
  rw [e]
  have key : ∀ n,
      ((List.range' gs n).foldl (fun cost i => (List.range' 0 nG).foldl
          (fun c t => c.modify t (· + (len[t]!)[sym mtfv i]!)) cost)
        (Array.replicate nG 0)).size = nG ∧
      ∀ t < nG, ((List.range' gs n).foldl (fun cost i => (List.range' 0 nG).foldl
          (fun c t => c.modify t (· + (len[t]!)[sym mtfv i]!)) cost)
        (Array.replicate nG 0))[t]! = costOf mtfv len t gs n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun t ht => ?_⟩
      simp [getElem!_replicate, ht, costOf, gsum_zero]
    | succ n ih =>
      rw [List.range'_concat]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
      have m := modify_all (fun t => (len[t]!)[sym mtfv (gs + n)]!) nG _ nG le_rfl ih.1
      refine ⟨m.1, fun t ht => ?_⟩
      rw [m.2 t ht, ih.2 t ht, if_pos ht]
      unfold costOf
      rw [gsum_succ]
  exact (key _).2

/-- `compress.c:399-401`, one table: keep the least cost and its table. -/
def bestStep (cost : Nat → Nat) (s : Nat × Nat) (t : Nat) : Nat × Nat :=
  if cost t < s.1 then (cost t, t) else s

theorem bestTable_eq (nG : Nat) (cost : Array Nat) :
    bestTable nG cost =
      ((List.range' 0 nG).foldl (bestStep fun t => cost[t]!) (999999999, 0)).2 := by
  unfold bestTable
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have : ∀ (l : List Nat) (bc bt : Nat),
      (forIn (m := Id) l (bc, bt) fun t s =>
        if cost[t]! < s.1 then pure (ForInStep.yield (cost[t]!, t))
        else pure (ForInStep.yield (s.1, s.2))) =
      (pure (l.foldl (bestStep fun t => cost[t]!) (bc, bt)) : Id _) := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro bc bt
      rw [List.forIn_cons, List.foldl_cons]
      unfold bestStep
      by_cases h : cost[x]! < bc
      · simp only [h, ↓reduceIte, pure_bind]
        exact ih _ _
      · simp only [h, ↓reduceIte, pure_bind]
        exact ih _ _
  exact congrArg Prod.snd (this (List.range' 0 nG) 999999999 0)

/-- The least cost and its table after the tables `0 .. n - 1`, for `n ≥ 1`: the C starts with
`bt = -1` and the Oracle with `0`, and the first table takes either. -/
theorem best_fold (cost : Nat → Nat) (b0 : Nat) (h0 : cost 0 < 999999999) (n : Nat) (hn : 0 < n)
    (B : Nat) (hB : ∀ t < n, cost t ≤ B) :
    (List.range' 0 n).foldl (bestStep cost) (999999999, b0) =
      (List.range' 0 n).foldl (bestStep cost) (999999999, 0) ∧
    ((List.range' 0 n).foldl (bestStep cost) (999999999, b0)).1 ≤ B ∧
    ((List.range' 0 n).foldl (bestStep cost) (999999999, b0)).2 < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := hB 0 (by omega)
      simp [bestStep, h0, this]
    · obtain ⟨e, h1, h2⟩ := ih hpos fun t ht => hB t (by omega)
      rw [List.range'_concat]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.one_mul]
      rw [e] at h1 h2 ⊢
      refine ⟨rfl, ?_, ?_⟩
      · unfold bestStep
        split
        · exact hB n (by omega)
        · exact h1
      · unfold bestStep
        split
        · exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt h2

/-! ## The symbol counts of the tables -/

/-- One symbol counted for table `bt` (`compress.c:431`). -/
def bump (bt v : Nat) (rf : Array (Array Nat)) : Array (Array Nat) :=
  rf.modify bt fun r => r.modify v (· + 1)

theorem bump_get (bt v : Nat) (rf : Array (Array Nat)) (t w : Nat) (hbt : bt < rf.size)
    (hv : v < (rf[bt]!).size) :
    ((bump bt v rf)[t]!)[w]! = (rf[t]!)[w]! + if bt = t ∧ v = w then 1 else 0 := by
  unfold bump
  rw [getElem!_modify]
  by_cases h : bt = t
  · subst h
    rw [if_pos ⟨rfl, hbt⟩, getElem!_modify]
    by_cases h2 : v = w
    · subst h2
      simp [hv]
    · simp [h2]
  · simp [h]

/-- The counts of `nG` tables over `alpha` symbols, after `n` symbols have been counted: each
entry is at most `n`, and each row adds up to at most `n`. -/
structure CountsOK (rf : Array (Array Nat)) (nG alpha n : Nat) : Prop where
  shape : Shape nG alpha rf
  le : ∀ t < nG, ∀ v < alpha, (rf[t]!)[v]! ≤ n
  sum : ∀ t < nG, gsum (fun v => (rf[t]!)[v]!) 0 alpha ≤ n

theorem CountsOK.bump {rf : Array (Array Nat)} {nG alpha n : Nat} (h : CountsOK rf nG alpha n)
    (bt v : Nat) (hbt : bt < nG) (hv : v < alpha) : CountsOK (bump bt v rf) nG alpha (n + 1) := by
  have hbt' : bt < rf.size := by rw [h.shape.1]; exact hbt
  have hv' : v < (rf[bt]!).size := by rw [h.shape.2 bt hbt']; exact hv
  refine ⟨h.shape.modify _ _, fun t ht w hw => ?_, fun t ht => ?_⟩
  · rw [bump_get _ _ _ _ _ hbt' hv']
    have := h.le t ht w hw
    split <;> omega
  · have key : ∀ k, gsum (fun w => ((Bzip2.Bridge.Fn.sendMTFValues.bump bt v rf)[t]!)[w]!) 0 k ≤
        gsum (fun w => (rf[t]!)[w]!) 0 k + (if v < k then 1 else 0) := by
      intro k
      induction k with
      | zero => simp [gsum_zero]
      | succ k ih =>
        rw [gsum_succ, gsum_succ, bump_get _ _ _ _ _ hbt' hv', Nat.zero_add]
        by_cases e : v = k
        · subst e
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ih
          rw [if_pos (Nat.lt_succ_self v)]
          split <;> omega
        · have e2 : (v < k + 1) = (v < k) := by apply propext; omega
          simp only [e, and_false, ↓reduceIte, Nat.add_zero, e2]
          omega
    have := key alpha
    rw [if_pos hv] at this
    have := h.sum t ht
    omega

/-- The symbols `gs .. gs + n - 1` counted for table `bt`. -/
def countRange (mtfv : Array UInt16) (bt gs n : Nat) (rf : Array (Array Nat)) :
    Array (Array Nat) :=
  (List.range' gs n).foldl (fun r i => bump bt (sym mtfv i) r) rf

theorem countRange_succ (mtfv : Array UInt16) (bt gs n : Nat) (rf : Array (Array Nat)) :
    countRange mtfv bt gs (n + 1) rf =
      bump bt (sym mtfv (gs + n)) (countRange mtfv bt gs n rf) := by
  unfold countRange
  rw [List.range'_concat]
  simp

theorem addCounts_countRange (mtfv : Array UInt16) (bt gs ge : Nat) (rf : Array (Array Nat)) :
    addCounts mtfv bt gs ge rf = countRange mtfv bt gs (ge + 1 - gs) rf :=
  addCounts_eq mtfv bt gs ge rf

theorem CountsOK.countRange {mtfv : Array UInt16} {rf : Array (Array Nat)} {nG alpha n : Nat}
    (h : CountsOK rf nG alpha n) (bt gs k : Nat) (hbt : bt < nG)
    (hs : ∀ i, gs ≤ i → i < gs + k → sym mtfv i < alpha) :
    CountsOK (countRange mtfv bt gs k rf) nG alpha (n + k) := by
  induction k with
  | zero => simpa [Bzip2.Bridge.Fn.sendMTFValues.countRange] using h
  | succ k ih =>
    rw [countRange_succ]
    exact (ih fun i h1 h2 => hs i h1 (by omega)).bump bt _ hbt (hs _ (by omega) (by omega))

theorem countsOK_zero (nG alpha : Nat) :
    CountsOK (Array.replicate nG (Array.replicate alpha 0)) nG alpha 0 := by
  have z : ∀ t < nG, ∀ v : Nat, ((Array.replicate nG (Array.replicate alpha 0) : Array (Array Nat))[t]!)[v]! = 0 := by
    intro t ht v
    rw [getElem!_replicate, if_pos ht, getElem!_replicate]
    split <;> rfl
  refine ⟨shape_replicate _ _, fun t ht v _ => by rw [z t ht v], fun t ht => ?_⟩
  have : ∀ k, gsum (fun v => ((Array.replicate nG (Array.replicate alpha 0) : Array (Array Nat))[t]!)[v]!)
      0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [gsum_succ, ih, z t ht]
  rw [this]

/-! ## The loop over the groups -/

/-- The table of least cost for group `k`. -/
def btOf (mtfv : Array UInt16) (nG : Nat) (len : Array (Array Nat)) (k : Nat) : Nat :=
  bestTable nG (groupCosts mtfv nG len (50 * k) (geOf mtfv.size (50 * k)))

/-- Group `k`: its selector is pushed and its symbols are counted. -/
def grp (mtfv : Array UInt16) (nG : Nat) (len : Array (Array Nat))
    (s : Array Nat × Array (Array Nat)) (k : Nat) : Array Nat × Array (Array Nat) :=
  (s.1.push (btOf mtfv nG len k),
    countRange mtfv (btOf mtfv nG len k) (50 * k) (geOf mtfv.size (50 * k) + 1 - 50 * k) s.2)

/-- The selectors and the counts after the first `k` groups. -/
def grps (mtfv : Array UInt16) (nG alpha : Nat) (len : Array (Array Nat)) (k : Nat) :
    Array Nat × Array (Array Nat) :=
  (List.range' 0 k).foldl (grp mtfv nG len)
    (#[], Array.replicate nG (Array.replicate alpha 0))

theorem grps_succ (mtfv : Array UInt16) (nG alpha : Nat) (len : Array (Array Nat)) (k : Nat) :
    grps mtfv nG alpha len (k + 1) = grp mtfv nG len (grps mtfv nG alpha len k) k := by
  unfold grps
  rw [List.range'_concat]
  simp

theorem grps_size (mtfv : Array UInt16) (nG alpha : Nat) (len : Array (Array Nat)) (k : Nat) :
    (grps mtfv nG alpha len k).1.size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [grps_succ]; simp [grp, ih]

/-- The Oracle's loop over the groups is `grps` over `(size + 49) / 50` groups. -/
theorem groupsLoop_eq (mtfv : Array UInt16) (nG alpha : Nat) (len : Array (Array Nat)) :
    groupsLoop mtfv nG alpha len =
      ((grps mtfv nG alpha len ((mtfv.size + 49) / 50)).1,
        (grps mtfv nG alpha len ((mtfv.size + 49) / 50)).2, mtfv.size) := by
  have key : ∀ j k, k + j = (mtfv.size + 49) / 50 →
      (forIn Lean.Loop.mk ((grps mtfv nG alpha len k).1, (grps mtfv nG alpha len k).2,
        min (50 * k) mtfv.size) (groupsBody mtfv nG len) : Id _) =
      ((grps mtfv nG alpha len ((mtfv.size + 49) / 50)).1,
        (grps mtfv nG alpha len ((mtfv.size + 49) / 50)).2, mtfv.size) := by
    intro j
    induction j with
    | zero =>
      intro k hk
      have e : min (50 * k) mtfv.size = mtfv.size := by omega
      rw [forIn_loop_unfold, e]
      simp only [groupsBody, Nat.lt_irrefl, ↓reduceIte, pure]
      rw [show k = (mtfv.size + 49) / 50 by omega]
    | succ j ih =>
      intro k hk
      have hlt : 50 * k < mtfv.size := by omega
      have e : min (50 * k) mtfv.size = 50 * k := by omega
      have e2 : geOf mtfv.size (50 * k) + 1 = min (50 * (k + 1)) mtfv.size := by
        unfold geOf; omega
      rw [forIn_loop_unfold, e]
      have hgs : groupSize = 50 := rfl
      have hge : min (50 * k + groupSize - 1) (mtfv.size - 1) = geOf mtfv.size (50 * k) := by
        rw [hgs]; unfold geOf; omega
      simp only [groupsBody, hlt, ↓reduceIte, pure, hge]
      have h := ih (k + 1) (by omega)
      rw [grps_succ] at h
      simp only [grp, btOf] at h
      rw [← e2, ← addCounts_countRange] at h
      exact h
  have := key ((mtfv.size + 49) / 50) 0 (by omega)
  rw [Nat.mul_zero, Nat.zero_min] at this
  exact this

end Bzip2.Bridge.Fn.sendMTFValues
