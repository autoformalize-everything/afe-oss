import fn.mainGtU.Spec

/-!
# The Oracle's `gt` is `gtRun`

`gt_eq_gtRun`: for every input, the Oracle's `gt` (`Bzip2.Oracle.Compress.MainSort.gt`,
`oracle/Bzip2/Oracle/Compress/MainSort.lean:27-52`) is `Model.gtRun` of its arrays' reads,
`(block.get! i).toNat` and `quadrant[i]!`. No precondition: both read `0` past the end.

How. `gt` is written with `for` loops that `return` early and a `repeat` loop. `gtM` and the
functions it uses (`step12`, `cmp12`, `step8`, `cmp8`, `endRound`, `round`, `rounds`, `verdict`)
are those loops as functions of their own, and `gt_eq` shows by `rfl` that `gt` is `gtM`. The early
`return`s of `do` notation end in `Break.runK`, whose matcher `rfl` needs to see: with a `match` of
our own the elaborator cannot unify the two matchers. (The same decomposition is
`Bzip2.Proofs.Compress.MainSort.Gt.gt_eq`, `proofs/Bzip2/Proofs/Compress/MainSort/Gt.lean:136`,
in Lean 4.36 + Mathlib; `../proofs` cannot be imported here: no Mathlib.) Then:

* `cmp12_fst`, `cmp12_snd` and `cmp8_fst`, `cmp8_snd`: the `for` loops, by induction over their
  ranges (`List.forIn_cons`), are `cmpRun` and `cmpRound`;
* `rounds_run`: the `repeat` loop, unfolded one round at a time with
  `Lean.Loop.forIn_eq_of_monadTail` (Lean's own unfolding of `repeat` for any `MonadTail`, here
  `Id`), is `roundsRun`, by induction on the rounds left; with `k = n % 8 + 8 r` the loop has
  `r + 1` rounds left, so from `k = n + 8` it runs `n / 8 + 2`.
-/

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.mainGtU

/-! ## `gt` as functions of its loops -/

/-- The state of the loops that compare bytes: the answer once there is one, and the two places to
read next. -/
abbrev Cmp : Type := Option (Bool × Int) × Nat × Nat

/-- The state of the rounds: the answer once there is one, the two places, `k` and the budget. -/
abbrev Rounds : Type := Option (Bool × Int) × Nat × Nat × Int × Int

/-- One of the first twelve comparisons (`blocksort.c:360-406`), the body of `gt`'s first `for`. -/
def step12 (block : ByteArray) (budget : Int) (_ : Nat) (s : Cmp) : Id (ForInStep Cmp) :=
  if ((block.get! s.2.1).toNat != (block.get! s.2.2).toNat) = true then
    pure (ForInStep.done (some (decide ((block.get! s.2.1).toNat > (block.get! s.2.2).toNat),
      budget), s.2.1, s.2.2))
  else pure (ForInStep.yield (none, s.2.1 + 1, s.2.2 + 1))

/-- One of the eight comparisons of a round (`blocksort.c:412-416`), the body of the inner `for`. -/
def step8 (block : ByteArray) (quadrant : Array Nat) (budget : Int) (_ : Nat) (s : Cmp) :
    Id (ForInStep Cmp) :=
  if ((block.get! s.2.1).toNat != (block.get! s.2.2).toNat) = true then
    pure (ForInStep.done (some (decide ((block.get! s.2.1).toNat > (block.get! s.2.2).toNat),
      budget), s.2.1, s.2.2))
  else
    if (quadrant[s.2.1]! != quadrant[s.2.2]!) = true then
      pure (ForInStep.done (some (decide (quadrant[s.2.1]! > quadrant[s.2.2]!), budget),
        s.2.1, s.2.2))
    else pure (ForInStep.yield (none, s.2.1 + 1, s.2.2 + 1))

/-- The first twelve comparisons from `a` and `b`. -/
def cmp12 (block : ByteArray) (budget : Int) (a b : Nat) : Cmp :=
  forIn (m := Id) [:12] ((none, a, b) : Cmp) (step12 block budget)

/-- The eight comparisons of a round from `i` and `j`. -/
def cmp8 (block : ByteArray) (quadrant : Array Nat) (budget : Int) (i j : Nat) : Cmp :=
  forIn (m := Id) [:8] ((none, i, j) : Cmp) (step8 block quadrant budget)

/-- The end of a round: `k` and the budget fall, and the rounds end if `k` is then negative
(`blocksort.c:463-466`). -/
def endRound (k budget : Int) (i j : Nat) : Id (ForInStep Rounds) :=
  if k - 8 < 0 then pure (ForInStep.done (none, i, j, k - 8, budget - 1))
  else pure (ForInStep.yield (none, i, j, k - 8, budget - 1))

/-- One round (`blocksort.c:410-466`), the body of `gt`'s `repeat`. -/
def round (block : ByteArray) (quadrant : Array Nat) (n : Nat) (_ : Unit) (s : Rounds) :
    Id (ForInStep Rounds) :=
  let r := cmp8 block quadrant s.2.2.2.2 s.2.1 s.2.2.1
  Break.runK r.1
    (fun _ =>
      if r.2.1 ≥ n then
        if r.2.2 ≥ n then endRound s.2.2.2.1 s.2.2.2.2 (r.2.1 - n) (r.2.2 - n)
        else endRound s.2.2.2.1 s.2.2.2.2 (r.2.1 - n) r.2.2
      else
        if r.2.2 ≥ n then endRound s.2.2.2.1 s.2.2.2.2 r.2.1 (r.2.2 - n)
        else endRound s.2.2.2.1 s.2.2.2.2 r.2.1 r.2.2)
    (fun v => pure (ForInStep.done (some v, r.2.1, r.2.2, s.2.2.2.1, s.2.2.2.2)))

/-- The rounds from `i` and `j`, `k` starting at `n + 8`. -/
def rounds (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (budget : Int) : Rounds :=
  forIn (m := Id) Lean.Loop.mk ((none, i, j, (n : Int) + 8, budget) : Rounds)
    (round block quadrant n)

/-- What the rounds answer: the early answer, else `false` with the budget left. -/
def verdict (s : Rounds) : Bool × Int :=
  Break.runK s.1 (fun _ => (false, s.2.2.2.2)) (fun r => r)

/-- `gt` as the functions above. -/
def gtM (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) : Bool × Int :=
  let r1 := cmp12 block budget a b
  Break.runK r1.1 (fun _ => verdict (rounds block quadrant n r1.2.1 r1.2.2 budget))
    (fun r => r)

/-- The Oracle's `gt` is `gtM`. -/
theorem gt_eq (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    oracle_gt% block quadrant n a b budget = gtM block quadrant n a b budget := by
  unfold gtM cmp12 rounds verdict round endRound cmp8 step8 step12
  dsimp only [Id.run, bind, pure]
  rfl

/-! ## The loops -/

/-- A `for` loop in `Id` whose body goes on at the first element. -/
theorem forIn_cons_yield {α β : Type} (f : α → β → Id (ForInStep β)) (a : α) (xs : List α)
    (b b' : β) (h : f a b = ForInStep.yield b') :
    (forIn (m := Id) (a :: xs) b f) = forIn (m := Id) xs b' f := by
  rw [List.forIn_cons, h]
  rfl

/-- A `for` loop in `Id` whose body ends the loop at the first element. -/
theorem forIn_cons_done {α β : Type} (f : α → β → Id (ForInStep β)) (a : α) (xs : List α)
    (b b' : β) (h : f a b = ForInStep.done b') :
    (forIn (m := Id) (a :: xs) b f) = b' := by
  rw [List.forIn_cons, h]
  rfl

/-- `m` iterations of `step12` from `(none, i, j)`: the answer is `cmpRun`'s, with the budget. -/
theorem forIn_step12 (block : ByteArray) (budget : Int) :
    ∀ (m s i j : Nat),
      (forIn (m := Id) (List.range' s m) ((none, i, j) : Cmp) (step12 block budget)).1 =
        (cmpRun (fun p => (block.get! p).toNat) m i j).map (fun v => (v, budget)) ∧
      (cmpRun (fun p => (block.get! p).toNat) m i j = none →
        (forIn (m := Id) (List.range' s m) ((none, i, j) : Cmp) (step12 block budget)).2 =
          (i + m, j + m)) := by
  intro m
  induction m with
  | zero => intro s i j; exact ⟨rfl, fun _ => rfl⟩
  | succ m ih =>
    intro s i j
    rw [List.range'_succ]
    by_cases h : (block.get! i).toNat = (block.get! j).toNat
    · have hs : step12 block budget s ((none, i, j) : Cmp) = ForInStep.yield (none, i + 1, j + 1) := by
        simp [step12, h]
        rfl
      rw [forIn_cons_yield _ _ _ _ _ hs, cmpRun_succ_eq _ _ _ _ h]
      obtain ⟨h1, h2⟩ := ih (s + 1) (i + 1) (j + 1)
      refine ⟨h1, fun hn => ?_⟩
      rw [h2 hn]
      simp only [Prod.mk.injEq]
      omega
    · have hs : step12 block budget s ((none, i, j) : Cmp) = ForInStep.done
          (some (decide ((block.get! i).toNat > (block.get! j).toNat), budget), i, j) := by
        simp [step12, h]
        rfl
      rw [forIn_cons_done _ _ _ _ _ hs, cmpRun_succ_ne _ _ _ _ h]
      refine ⟨rfl, fun hn => ?_⟩
      simp at hn

theorem cmp12_fst (block : ByteArray) (budget : Int) (a b : Nat) :
    (cmp12 block budget a b).1 =
      (cmpRun (fun p => (block.get! p).toNat) 12 a b).map (fun v => (v, budget)) := by
  unfold cmp12
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forIn_step12 block budget 12 0 a b).1

theorem cmp12_snd (block : ByteArray) (budget : Int) (a b : Nat)
    (h : cmpRun (fun p => (block.get! p).toNat) 12 a b = none) :
    (cmp12 block budget a b).2 = (a + 12, b + 12) := by
  unfold cmp12
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forIn_step12 block budget 12 0 a b).2 h

/-- `m` iterations of `step8` from `(none, i, j)`: the answer is `cmpRound`'s, with the budget. -/
theorem forIn_step8 (block : ByteArray) (quadrant : Array Nat) (budget : Int) :
    ∀ (m s i j : Nat),
      (forIn (m := Id) (List.range' s m) ((none, i, j) : Cmp) (step8 block quadrant budget)).1 =
        (cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) m i j).map
          (fun v => (v, budget)) ∧
      (cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) m i j = none →
        (forIn (m := Id) (List.range' s m) ((none, i, j) : Cmp) (step8 block quadrant budget)).2 =
          (i + m, j + m)) := by
  intro m
  induction m with
  | zero => intro s i j; exact ⟨rfl, fun _ => rfl⟩
  | succ m ih =>
    intro s i j
    rw [List.range'_succ]
    by_cases hx : (block.get! i).toNat = (block.get! j).toNat
    · by_cases hy : quadrant[i]! = quadrant[j]!
      · have hs : step8 block quadrant budget s ((none, i, j) : Cmp) =
            ForInStep.yield (none, i + 1, j + 1) := by
          simp [step8, hx, hy]
          rfl
        rw [forIn_cons_yield _ _ _ _ _ hs, cmpRound_succ_eq _ _ _ _ _ hx hy]
        obtain ⟨h1, h2⟩ := ih (s + 1) (i + 1) (j + 1)
        refine ⟨h1, fun hn => ?_⟩
        rw [h2 hn]
        simp only [Prod.mk.injEq]
        omega
      · have hs : step8 block quadrant budget s ((none, i, j) : Cmp) = ForInStep.done
            (some (decide (quadrant[i]! > quadrant[j]!), budget), i, j) := by
          simp [step8, hx, hy]
          rfl
        rw [forIn_cons_done _ _ _ _ _ hs, cmpRound_succ_ne_y _ _ _ _ _ hx hy]
        refine ⟨rfl, fun hn => ?_⟩
        simp at hn
    · have hs : step8 block quadrant budget s ((none, i, j) : Cmp) = ForInStep.done
          (some (decide ((block.get! i).toNat > (block.get! j).toNat), budget), i, j) := by
        simp [step8, hx]
        rfl
      rw [forIn_cons_done _ _ _ _ _ hs, cmpRound_succ_ne_x _ _ _ _ _ hx]
      refine ⟨rfl, fun hn => ?_⟩
      simp at hn

theorem cmp8_fst (block : ByteArray) (quadrant : Array Nat) (budget : Int) (i j : Nat) :
    (cmp8 block quadrant budget i j).1 =
      (cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j).map
        (fun v => (v, budget)) := by
  unfold cmp8
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forIn_step8 block quadrant budget 8 0 i j).1

theorem cmp8_snd (block : ByteArray) (quadrant : Array Nat) (budget : Int) (i j : Nat)
    (h : cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j = none) :
    (cmp8 block quadrant budget i j).2 = (i + 8, j + 8) := by
  unfold cmp8
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact (forIn_step8 block quadrant budget 8 0 i j).2 h

/-- The end of a round brings the places back with `wrap`. -/
theorem wrap_ite (n i j : Nat) (k budget : Int) :
    (if i ≥ n then
        if j ≥ n then endRound k budget (i - n) (j - n) else endRound k budget (i - n) j
      else
        if j ≥ n then endRound k budget i (j - n) else endRound k budget i j) =
      endRound k budget (wrap n i) (wrap n j) := by
  unfold wrap
  by_cases hi : n ≤ i <;> by_cases hj : n ≤ j <;> simp [hi, hj]

/-- One round of the `repeat` loop from `(none, i, j, k, bud)`. -/
theorem round_eq (block : ByteArray) (quadrant : Array Nat) (n i j : Nat) (k bud : Int) :
    round block quadrant n () ((none, i, j, k, bud) : Rounds) =
      match cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j with
      | some v => ForInStep.done (some (v, bud), (cmp8 block quadrant bud i j).2.1,
          (cmp8 block quadrant bud i j).2.2, k, bud)
      | none => endRound k bud (wrap n (i + 8)) (wrap n (j + 8)) := by
  unfold round
  dsimp only
  rw [cmp8_fst]
  cases h : cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j with
  | some v => rfl
  | none =>
    dsimp only [Option.map, Break.runK]
    rw [cmp8_snd block quadrant bud i j h]
    exact wrap_ite n (i + 8) (j + 8) k bud

/-- The `repeat` loop with `r + 1` rounds left (`k = n % 8 + 8 r`) is `roundsRun`. -/
theorem rounds_run (block : ByteArray) (quadrant : Array Nat) (n : Nat) :
    ∀ (r i j : Nat) (bud : Int),
      verdict (forIn (m := Id) Lean.Loop.mk
          ((none, i, j, ((n % 8 + 8 * r : Nat) : Int), bud) : Rounds) (round block quadrant n)) =
        roundsRun (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) n (r + 1) i j bud := by
  intro r
  induction r with
  | zero =>
    intro i j bud
    show verdict (Lean.Loop.forIn (m := Id) Lean.Loop.mk _ _) = _
    rw [Lean.Loop.forIn_eq_of_monadTail, round_eq]
    cases h : cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j with
    | some v =>
      rw [roundsRun_some _ _ _ _ _ _ _ _ h]
      rfl
    | none =>
      rw [roundsRun_none _ _ _ _ _ _ _ h, roundsRun_zero]
      have hk : ((n % 8 + 8 * 0 : Nat) : Int) - 8 < 0 := by omega
      simp only [endRound, hk, ↓reduceIte]
      rfl
  | succ r ih =>
    intro i j bud
    show verdict (Lean.Loop.forIn (m := Id) Lean.Loop.mk _ _) = _
    rw [Lean.Loop.forIn_eq_of_monadTail, round_eq]
    cases h : cmpRound (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) 8 i j with
    | some v =>
      rw [roundsRun_some _ _ _ _ _ _ _ _ h]
      rfl
    | none =>
      rw [roundsRun_none _ _ _ _ _ _ _ h]
      have hk : ¬ (((n % 8 + 8 * (r + 1) : Nat) : Int) - 8 < 0) := by omega
      have hk' : ((n % 8 + 8 * (r + 1) : Nat) : Int) - 8 = ((n % 8 + 8 * r : Nat) : Int) := by
        omega
      simp only [endRound, hk, ↓reduceIte]
      rw [hk']
      exact ih _ _ _

/-- **The Oracle's `gt` is `gtRun` of its reads**, for every input. -/
theorem gt_eq_gtRun (block : ByteArray) (quadrant : Array Nat) (n a b : Nat) (budget : Int) :
    oracle_gt% block quadrant n a b budget =
      gtRun (fun p => (block.get! p).toNat) (fun p => quadrant[p]!) n a b budget := by
  rw [gt_eq]
  unfold gtM
  dsimp only
  rw [cmp12_fst]
  cases h : cmpRun (fun p => (block.get! p).toNat) 12 a b with
  | some v =>
    rw [gtRun_some _ _ _ _ _ _ _ h]
    rfl
  | none =>
    rw [gtRun_none _ _ _ _ _ _ h]
    dsimp only [Option.map, Break.runK]
    rw [cmp12_snd block budget a b h]
    unfold rounds
    have hk : (n : Int) + 8 = ((n % 8 + 8 * (n / 8 + 1) : Nat) : Int) := by omega
    rw [hk]
    exact rounds_run block quadrant n (n / 8 + 1) (a + 12) (b + 12) budget

/-! ## The reads of the decoded memory -/

/-- `block.get! p` of the decoded bytes is `bAt` (`0` past the end: `UInt8`'s default). -/
theorem byteArrayOf_get (B : List (BitVec 8)) (p : Nat) :
    ((byteArrayOf B).get! p).toNat = bAt B p := by
  unfold byteArrayOf bAt
  by_cases h : p < B.length
  · simp [ByteArray.get!, h, List.getD_eq_getElem?_getD]
  · simp [ByteArray.get!, h, List.getD_eq_getElem?_getD]
    rfl

/-- `quadrant[p]!` of the decoded entries is `qAt` (`0` past the end: `Nat`'s default). -/
theorem quadOf_get (Q : List (BitVec 16)) (p : Nat) : (quadOf Q)[p]! = qAt Q p := by
  unfold quadOf qAt
  by_cases h : p < Q.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

/-- The Oracle's `gt` on the decoded memory is `gtRun` of the memory's reads. -/
theorem gt_eq_gtRun_mem (B : List (BitVec 8)) (Q : List (BitVec 16)) (n a b : Nat) (bud : Int) :
    oracle_gt% (byteArrayOf B) (quadOf Q) n a b bud = gtRun (bAt B) (qAt Q) n a b bud := by
  rw [gt_eq_gtRun]
  have h1 : (fun p => ((byteArrayOf B).get! p).toNat) = bAt B := funext (byteArrayOf_get B)
  have h2 : (fun p => (quadOf Q)[p]!) = qAt Q := funext (quadOf_get Q)
  rw [h1, h2]

end Bzip2ProofLib.Fn.mainGtU
