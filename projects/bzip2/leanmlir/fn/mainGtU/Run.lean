import mainGtU.Steps
import mainGtU.Oracle

/-!
# `mainGtU` runs as the Oracle's `gt`

The run of the imported program (`Steps.lean`, one lemma per node) is matched with the Oracle's
`gt`, taken apart one comparison at a time (`Oracle.lean`). Everything is about `Final X I s0 pc
st s v`: from node `pc`, with the slots `st` and the memory `s`, the run returns (no UB, and it
terminates) the byte `rv v.1` (1 for `True`, 0 for `False`), leaving a memory where the budget is
`v.2` and nothing else has changed since `s0`, the memory on entry.

* `Inp`: what the run reads besides `i1` and `i2`: the pointers `block`, `quadrant` and `budget`,
  the bytes `B` and the quadrant values `Q` there, and `nblock`; `Inp.Ok`: the bounds the proof
  needs (`8 ≤ nblock`, `nblock + 8 < 2^31`, the 34 bytes and quadrant values after the end, the
  budget apart from both arrays).
* `ArgsOK`: the argument slots 2 to 5 hold `block`, `quadrant`, `nblock` and `budget` (no node
  writes them); `MemOK`: the memory holds `B`, `Q` and a budget `bud`, and only the budget changed.
* The rounds (`blocksort.c:410-466`): `rnd0` to `rnd7` are the eight comparisons of a round
  (`blocksort.c:412-458`), each from the node of its byte comparison; `rnd7` ends at the end of
  the round (node 57), which they take as the hypothesis `End57`. `loop` is the rounds, by
  induction on `k`: it proves `End57` for the round's `k` from `step57_go` or `step57_exit` and
  the induction hypothesis for `k - 8`.
* The first twelve comparisons (`blocksort.c:360-406`): `pre0` to `pre11`, then `pre12`
  (node 24, `k = nblock + 8`), which enters the rounds.

Each comparison lemma states its target as the rest of the Oracle's `for` loop over
`List.range'`, from the places it reads, and peels one iteration off it (`forIn_cons_yield`,
`forIn_cons_done`) with the project's `step12_of_eq`, `step8_of_eq` and the like. The
budget's `(*budget)--` (`blocksort.c:464`) is a signed decrement: every lemma assumes that the
budget the Oracle returns is at least `-2^31`, and the end of a round gets from it, by
`contR_le`, that the decrement does not overflow.
-/

namespace Bzip2LeanMLIR.Fn.mainGtU

open LeanMLIR Bzip2LeanMLIR.CFG Bzip2.Proofs.Compress.MainSort Bzip2.Proofs.Compress.MainSort.Gt

set_option maxRecDepth 4000

/-- What `mainGtU` reads besides `i1` and `i2`: the pointers `block` (`pB`), `quadrant` (`pQ`)
and `budget` (`pU`), the bytes `B` from `pB`, the quadrant values `Q` from `pQ`, and
`nblock` (`n`). -/
structure Inp where
  pB : Pointer
  pQ : Pointer
  pU : Pointer
  B : ByteArray
  Q : Array Nat
  n : Nat

/-- The bounds the proof needs. -/
structure Inp.Ok (I : Inp) : Prop where
  /-- `nblock ≥ 8`: a place at most `nblock + 34`, less `nblock` if it reached `nblock`
  (`blocksort.c:460-461`), is at most `nblock + 26`, so the places of a round stay below
  `nblock + 34`. -/
  n8 : 8 ≤ I.n
  /-- `k = nblock + 8` is a nonnegative `Int32` (`blocksort.c:408`). -/
  n31 : I.n + 8 < 2 ^ 31
  /-- The block and the quadrant values reach 34 places past `nblock` (`BZ_N_OVERSHOOT`,
  `bzlib_private.h:186-189`). -/
  bsize : I.n + 34 ≤ I.B.size
  qsize : I.n + 34 ≤ I.Q.size
  /-- The arrays do not pass the end of the 64-bit offsets. -/
  bend : I.pB.offset.toNat + I.B.size ≤ 2 ^ 64
  qend : I.pQ.offset.toNat + 2 * I.Q.size ≤ 2 ^ 64
  /-- Quadrant values are `UInt16`s. -/
  q16 : ∀ i, i < I.Q.size → I.Q[i]! < 2 ^ 16
  /-- The budget does not overlap the block or the quadrant values. -/
  dB : Disj I.pU.id (8 * I.pU.offset.toNat) (8 * I.pU.offset.toNat + 32)
    I.pB.id (8 * I.pB.offset.toNat) (8 * (I.pB.offset.toNat + I.B.size))
  dQ : Disj I.pU.id (8 * I.pU.offset.toNat) (8 * I.pU.offset.toNat + 32)
    I.pQ.id (8 * I.pQ.offset.toNat) (8 * (I.pQ.offset.toNat + 2 * I.Q.size))

/-- The bits the run may change: the four bytes of the budget. -/
def BudW (I : Inp) (b : BlockId) (k : Nat) : Prop :=
  b = I.pU.id ∧ 8 * I.pU.offset.toNat ≤ k ∧ k < 8 * I.pU.offset.toNat + 32

/-- The memory `s`, reached from `s0`: the block and the quadrant values are still there, the
budget is the `Int32` `bud`, and nothing but the budget changed. -/
structure MemOK (I : Inp) (s0 s : GlobalState) (bud : Int) : Prop where
  blk : Blk s I.pB I.B
  quad : Quad s I.pQ I.Q
  bu : Bud s I.pU bud
  frame : Frame s0 s (BudW I)
  lo : -2 ^ 31 ≤ bud
  hi : bud < 2 ^ 31

/-- The argument slots 2 to 5 hold `block`, `quadrant`, `nblock` and `budget`. -/
structure ArgsOK (I : Inp) (st : St) : Prop where
  b : st 2 = (PoisonOr.value I.pB : SLLVM.Ptr)
  q : st 3 = (PoisonOr.value I.pQ : SLLVM.Ptr)
  n : st 4 = v32 I.n
  u : st 5 = (PoisonOr.value I.pU : SLLVM.Ptr)

/-- The return value: the byte of the `Bool` `c`. -/
def retv (c : Bool) : HVector TyDenote.toType fn.retTys :=
  (show LLVM.IntW 8 from PoisonOr.value (rv c)) ::ₕ .nil

/-- From node `pc`, with slots `st` and memory `s`, the run returns `v.1` without UB, leaving a
memory where the budget is `v.2` and nothing else changed since `s0`. -/
def Final (X : Env) (I : Inp) (s0 : GlobalState) (pc : Nat) (st : St) (s : GlobalState)
    (v : Bool × Int) : Prop :=
  ∃ m s', (fn.runFuel (env X) m pc st : StateT GlobalState PoisonOr _) s =
    .value (some (retv v.1), s') ∧ Bud s' I.pU v.2 ∧ Frame s0 s' (BudW I)

/-! ### Slots -/

theorem write_ne {tys : List Ty} : ∀ (st : State tys) (l : List Nat)
    (vs : HVector TyDenote.toType (l.map (slotTy tys))) (k : Nat), k ∉ l →
      write st l vs k = st k
  | _, [], .nil, _, _ => rfl
  | st, i :: l, .cons x xs, k, h => by
    rw [write_cons, write_ne _ l xs k (fun hk => h (List.mem_cons_of_mem _ hk))]
    exact Function.update_of_ne (fun e => h (List.mem_cons.mpr (Or.inl e))) _ _

/-- Writes to slots above 5 keep the arguments. -/
theorem ArgsOK.write {I : Inp} {st : St} (h : ArgsOK I st) (l : List Nat)
    (vs : HVector TyDenote.toType (l.map (slotTy fn.tys))) (hl : ∀ m ∈ l, 5 < m) :
    ArgsOK I (CFG.write st l vs) :=
  ⟨(write_ne st l vs 2 (fun h2 => absurd (hl 2 h2) (by decide))).trans h.b,
    (write_ne st l vs 3 (fun h3 => absurd (hl 3 h3) (by decide))).trans h.q,
    (write_ne st l vs 4 (fun h4 => absurd (hl 4 h4) (by decide))).trans h.n,
    (write_ne st l vs 5 (fun h5 => absurd (hl 5 h5) (by decide))).trans h.u⟩

/-- In a round: the arguments, `k` (slot 6) and the places `i1`, `i2` the round started from
(slots 8 and 7). -/
structure RndOK (I : Inp) (st : St) (k i0 j0 : Nat) : Prop where
  args : ArgsOK I st
  k : st 6 = v32 k
  i : st 8 = v32 i0
  j : st 7 = v32 j0

/-- Writes to slots above 8 keep `RndOK`. -/
theorem RndOK.write {I : Inp} {st : St} {k i0 j0 : Nat} (h : RndOK I st k i0 j0) (l : List Nat)
    (vs : HVector TyDenote.toType (l.map (slotTy fn.tys))) (hl : ∀ m ∈ l, 8 < m) :
    RndOK I (CFG.write st l vs) k i0 j0 :=
  ⟨h.args.write l vs (fun m hm => by have := hl m hm; omega),
    (write_ne st l vs 6 (fun h6 => absurd (hl 6 h6) (by decide))).trans h.k,
    (write_ne st l vs 8 (fun h8 => absurd (hl 8 h8) (by decide))).trans h.i,
    (write_ne st l vs 7 (fun h7 => absurd (hl 7 h7) (by decide))).trans h.j⟩

/-- Read a slot after `write`s of known values. -/
macro "slot_simp" : tactic => `(tactic|(
  simp (config := { decide := true }) only [write_cons, write_nil, Function.update_self,
    ne_eq, not_false_eq_true, Function.update_of_ne]))

/-! ### `Final` -/

section
variable {X : Env} {I : Inp} {s0 : GlobalState}

/-- A step that goes on to another node. -/
theorem Final.step {pc pc' : Nat} {st st' : St} {s s' : GlobalState} {v : Bool × Int}
    (h : (fn.step (env X) pc st : StateT GlobalState PoisonOr _) s = .value (.inl (pc', st'), s'))
    (hF : Final X I s0 pc' st' s' v) : Final X I s0 pc st s v := by
  obtain ⟨m, s'', h1, h2, h3⟩ := hF
  refine ⟨m + 1, s'', ?_, h2, h3⟩
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [h]
  exact h1

/-- `ret` (node 59) with the byte of `v.1` in slot 102. -/
theorem Final.ret {st : St} {s : GlobalState} {v : Bool × Int}
    (h102 : st 102 = (PoisonOr.value (rv v.1) : LLVM.IntW 8)) (hU : Bud s I.pU v.2)
    (hF : Frame s0 s (BudW I)) : Final X I s0 59 st s v := by
  refine ⟨1, s, ?_, hU, hF⟩
  rw [Fn.runFuel_succ]
  simp only [EffectM.bind_eq]
  rw [step59]
  show PoisonOr.value (some (pick st [102]), s) = _
  simp only [pick_cons, pick_nil, h102]
  rfl

/-- Node 58 (the return's phi) with the byte of `v.1` in slot 9. -/
theorem Final.out {st : St} {s : GlobalState} {v : Bool × Int}
    (h9 : st 9 = (PoisonOr.value (rv v.1) : LLVM.IntW 8)) (hU : Bud s I.pU v.2)
    (hF : Frame s0 s (BudW I)) : Final X I s0 58 st s v :=
  Final.step (step58 (env X) st s _ h9) (Final.ret (by slot_simp) hU hF)

/-- A step to one of two nodes. -/
theorem Final.step_if {c : Prop} [Decidable c] {pc p1 p2 : Nat} {st st' : St} {s : GlobalState}
    {v : Bool × Int}
    (h : (fn.step (env X) pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (if c then p1 else p2, st'), s))
    (h1 : c → Final X I s0 p1 st' s v) (h2 : ¬ c → Final X I s0 p2 st' s v) :
    Final X I s0 pc st s v := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    exact Final.step h (h1 hc)
  · rw [ite_eq_right hc] at h
    exact Final.step h (h2 hc)

/-- A `return (c1 > c2)` or `return (s1 > s2)` node, which writes the byte of `c'` to slot 9 and
goes on to node 58: the run returns `c = c'` with the budget `bud`. -/
theorem Final.ret9 {pc : Nat} {st : St} {s : GlobalState} {c c' : Bool} {bud : Int}
    (h : (fn.step (env X) pc st : StateT GlobalState PoisonOr _) s =
      .value (.inl (58, write st [9] ((show LLVM.IntW 8 from .value (rv c')) ::ₕ .nil)), s))
    (hc : c' = c) (hM : MemOK I s0 s bud) : Final X I s0 pc st s (c, bud) := by
  subst hc
  exact Final.step h (Final.out (by slot_simp) hM.bu hM.frame)

end

/-- The store of `(*budget)--` keeps `MemOK`, with the budget one less. -/
theorem MemOK.store {I : Inp} (hI : I.Ok) {s0 s s' : GlobalState} {bud : Int}
    (hM : MemOK I s0 s bud)
    (hS : Stored s s' I.pU.id (8 * I.pU.offset.toNat) 32 (BitVec.ofInt 32 (bud - 1)))
    (hlo : -2 ^ 31 ≤ bud - 1) : MemOK I s0 s' (bud - 1) where
  blk := fun i hi => hS.keep (hM.blk i hi) (hI.dB.symm.mono (by omega) (by omega)
    (Nat.le_refl _) (Nat.le_refl _))
  quad := fun i hi => hS.keep (hM.quad i hi) (hI.dQ.symm.mono (by omega) (by omega)
    (Nat.le_refl _) (Nat.le_refl _))
  bu := hS.same
  frame := hM.frame.store hS (fun k h1 h2 => ⟨rfl, h1, h2⟩)
  lo := hlo
  hi := by have := hM.hi; omega

/-! ### Reading the block and the quadrant values -/

theorem byte_ne_iff (x y : UInt8) : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => h ▸ rfl, fun h => UInt8.toNat_inj.mp h⟩

theorem quad_eq_iff {a b : Nat} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) :
    BitVec.ofNat 16 a = BitVec.ofNat 16 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl
    rfl

theorem quad_toNat {a : Nat} (ha : a < 2 ^ 16) : (BitVec.ofNat 16 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ha

/-- A place at most `n + 34` brought back below `n ≥ 8` is at most `n + 26`. -/
theorem wrapped_le' {n i : Nat} (hn : 8 ≤ n) (hi : i ≤ n + 34) : wrapped n i ≤ n + 26 := by
  unfold wrapped
  split_ifs <;> omega

theorem cmp8_range (B : ByteArray) (Q : Array Nat) (bud : Int) (i j : Nat) :
    cmp8 B Q bud i j = forIn (m := Id) (List.range' 0 8) (none, i, j) (Gt.step8 B Q bud) := by
  unfold cmp8
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

/-- What the end of a round (node 57) is to give, for the round's `k` and budget `bud`: from the
last places read, `x` and `y` (slots 96 and 97), the answer `contR` of a round that found
none. -/
def End57 (X : Env) (I : Inp) (s0 : GlobalState) (k : Nat) (bud : Int) : Prop :=
  ∀ (st : St) (s : GlobalState) (i0 j0 x y : Nat), RndOK I st k i0 j0 → MemOK I s0 s bud →
    st 96 = v32 x → st 97 = v32 y → x + 1 ≤ I.n + 34 → y + 1 ≤ I.n + 34 →
    -2 ^ 31 ≤ (contR I.B I.Q I.n k bud (none, x + 1, y + 1)).2 →
    Final X I s0 57 st s (contR I.B I.Q I.n k bud (none, x + 1, y + 1))

section
variable {X : Env} {I : Inp} {s0 : GlobalState}

/-- Comparison 8 of a round (`blocksort.c:452-457`): node 53 (`i1++; i2++;` of comparison 7,
`blocksort.c:452`, then the bytes), node 54 (`return (c1 > c2);`), node 55 (the quadrant values)
and node 56 (`return (s1 > s2);`); equal, on to the end of the round (node 57). -/
theorem rnd7 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 90 = v32 x) (hY : st 91 = v32 y) (hx : x + 2 ≤ I.n + 34) (hy : y + 2 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 7 1) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 53 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 7 1) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 7 1 = [7] from rfl] at hlo ⊢
  refine Final.step_if (step53 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step55 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe), forIn_nil'] at hlo ⊢
      exact hE _ s i0 j0 (x + 1) (y + 1) ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step56 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step54 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM


/-- Comparison 7 of a round: node 49 (`i1++; i2++;` of comparison 6, `blocksort.c:446`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:448-449`), node 50
(`return (c1 > c2);`), node 51 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:450-451`) and node 52 (`return (s1 > s2);`); equal, on to comparison 8. -/
theorem rnd6 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 84 = v32 x) (hY : st 85 = v32 y) (hx : x + 3 ≤ I.n + 34)
    (hy : y + 3 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 6 2) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 49 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 6 2) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 6 2 = 6 :: List.range' 7 1 from rfl] at hlo ⊢
  refine Final.step_if (step49 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step51 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd7 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step52 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step50 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 6 of a round: node 45 (`i1++; i2++;` of comparison 5, `blocksort.c:440`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:442-443`), node 46
(`return (c1 > c2);`), node 47 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:444-445`) and node 48 (`return (s1 > s2);`); equal, on to comparison 7. -/
theorem rnd5 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 78 = v32 x) (hY : st 79 = v32 y) (hx : x + 4 ≤ I.n + 34)
    (hy : y + 4 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 5 3) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 45 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 5 3) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 5 3 = 5 :: List.range' 6 2 from rfl] at hlo ⊢
  refine Final.step_if (step45 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step47 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd6 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step48 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step46 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 5 of a round: node 41 (`i1++; i2++;` of comparison 4, `blocksort.c:434`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:436-437`), node 42
(`return (c1 > c2);`), node 43 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:438-439`) and node 44 (`return (s1 > s2);`); equal, on to comparison 6. -/
theorem rnd4 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 72 = v32 x) (hY : st 73 = v32 y) (hx : x + 5 ≤ I.n + 34)
    (hy : y + 5 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 4 4) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 41 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 4 4) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 4 4 = 4 :: List.range' 5 3 from rfl] at hlo ⊢
  refine Final.step_if (step41 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step43 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd5 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step44 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step42 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 4 of a round: node 37 (`i1++; i2++;` of comparison 3, `blocksort.c:428`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:430-431`), node 38
(`return (c1 > c2);`), node 39 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:432-433`) and node 40 (`return (s1 > s2);`); equal, on to comparison 5. -/
theorem rnd3 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 66 = v32 x) (hY : st 67 = v32 y) (hx : x + 6 ≤ I.n + 34)
    (hy : y + 6 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 3 5) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 37 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 3 5) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 3 5 = 3 :: List.range' 4 4 from rfl] at hlo ⊢
  refine Final.step_if (step37 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step39 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd4 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step40 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step38 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 3 of a round: node 33 (`i1++; i2++;` of comparison 2, `blocksort.c:422`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:424-425`), node 34
(`return (c1 > c2);`), node 35 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:426-427`) and node 36 (`return (s1 > s2);`); equal, on to comparison 4. -/
theorem rnd2 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 60 = v32 x) (hY : st 61 = v32 y) (hx : x + 7 ≤ I.n + 34)
    (hy : y + 7 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 2 6) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 33 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 2 6) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 2 6 = 2 :: List.range' 3 5 from rfl] at hlo ⊢
  refine Final.step_if (step33 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step35 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd3 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step36 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step34 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 2 of a round: node 29 (`i1++; i2++;` of comparison 1, `blocksort.c:416`,
then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`, `blocksort.c:418-419`), node 30
(`return (c1 > c2);`), node 31 (`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`,
`blocksort.c:420-421`) and node 32 (`return (s1 > s2);`); equal, on to comparison 3. -/
theorem rnd1 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i0 j0 x y : Nat} (hR : RndOK I st k i0 j0) (hM : MemOK I s0 s bud)
    (hX : st 8 = v32 x) (hY : st 7 = v32 y) (hx : x + 8 ≤ I.n + 34)
    (hy : y + 8 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 1 7) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 29 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 1 7) (none, x + 1, y + 1) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 1 7 = 1 :: List.range' 2 6 from rfl] at hlo ⊢
  refine Final.step_if (step29 (env X) st s I.pB I.B x y hX hY hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    refine Final.step_if (step31 (env X) _ s I.pQ I.Q (x + 1) (y + 1) (by slot_simp)
      (by slot_simp) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega) (by omega)
      (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[x + 1]! = I.Q[y + 1]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd2 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp) (by slot_simp) (by omega) (by omega) hlo
    · have hqe : I.Q[x + 1]! ≠ I.Q[y + 1]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step32 (env X) _ s (BitVec.ofNat 16 I.Q[x + 1]!)
        (BitVec.ofNat 16 I.Q[y + 1]!) (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step30 (env X) _ s (I.B.get! (x + 1)).toBitVec (I.B.get! (y + 1)).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 1 of a round: node 25 (`c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:412-413`), node 26 (`return (c1 > c2);`), node 27
(`s1 = quadrant[i1]; s2 = quadrant[i2]; if (s1 != s2)`, `blocksort.c:414-415`) and node 28
(`return (s1 > s2);`); equal, on to comparison 2. -/
theorem rnd0 (hI : I.Ok) {k : Nat} {bud : Int} (hE : End57 X I s0 k bud) {st : St}
    {s : GlobalState} {i j : Nat} (hR : RndOK I st k i j) (hM : MemOK I s0 s bud)
    (hi : i + 8 ≤ I.n + 34) (hj : j + 8 ≤ I.n + 34)
    (hlo : -2 ^ 31 ≤ (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 0 8) (none, i, j) (Gt.step8 I.B I.Q bud))).2) :
    Final X I s0 25 st s (contR I.B I.Q I.n k bud
      (forIn (m := Id) (List.range' 0 8) (none, i, j) (Gt.step8 I.B I.Q bud))) := by
  have hs := hI.bsize
  have hq := hI.qsize
  have hn := hI.n31
  rw [show List.range' 0 8 = 0 :: List.range' 1 7 from rfl] at hlo ⊢
  refine Final.step_if (step25 (env X) st s I.pB I.B i j hR.i hR.j hR.args.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! i).toNat = (I.B.get! j).toNat := by rw [hb]
    refine Final.step_if (step27 (env X) _ s I.pQ I.Q i j ((hR.write _ _ (by decide)).i)
      ((hR.write _ _ (by decide)).j) ((hR.args.write _ _ (by decide)).q) hM.quad (by omega)
      (by omega) (by omega) (by omega) hI.qend) (fun hq' => ?_) (fun hq' => ?_)
    · have hqe : I.Q[i]! = I.Q[j]! :=
        (quad_eq_iff (hI.q16 _ (by omega)) (hI.q16 _ (by omega))).mp hq'
      rw [forIn_cons_yield _ _ _ _ _ (step8_of_eq hbn hqe)] at hlo ⊢
      exact rnd1 hI hE ((hR.write _ _ (by decide)).write _ _ (by decide)) hM
        (by slot_simp; exact hR.i) (by slot_simp; exact hR.j) (by omega) (by omega) hlo
    · have hqe : I.Q[i]! ≠ I.Q[j]! := fun h => hq' (by rw [h])
      rw [forIn_cons_done _ _ _ _ _ (step8_of_quad_ne hbn hqe)]
      exact Final.ret9 (step28 (env X) _ s (BitVec.ofNat 16 I.Q[i]!) (BitVec.ofNat 16 I.Q[j]!)
        (by slot_simp) (by slot_simp))
        (by rw [quad_toNat (hI.q16 _ (by omega)), quad_toNat (hI.q16 _ (by omega))]) hM
  · have hbn : (I.B.get! i).toNat ≠ (I.B.get! j).toNat := fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step8_of_byte_ne hbn)]
    exact Final.ret9 (step26 (env X) _ s (I.B.get! i).toBitVec (I.B.get! j).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

/-- The rounds (`blocksort.c:410-466`), by induction on `k`: from node 25 with `k` in slot 6
and the places `i` and `j` (at most `nblock + 26`) in slots 8 and 7, the run returns the
rounds' answer `verdict (loopFrom …)`, provided the budget never drops below `-2^31`. A round
is `rnd0` to `rnd7`; its end (node 57, `End57`) either leaves the loop with `False`
(`k - 8 < 0`) or starts the next round with `k - 8`, by induction. -/
theorem loop (hI : I.Ok) : ∀ (k : Nat), k < 2 ^ 31 → ∀ (i j : Nat) (bud : Int) (st : St)
    (s : GlobalState), RndOK I st k i j → MemOK I s0 s bud → i ≤ I.n + 26 →
    j ≤ I.n + 26 →
    -2 ^ 31 ≤ (verdict (loopFrom I.B I.Q I.n (none, i, j, (k : Int), bud))).2 →
    Final X I s0 25 st s (verdict (loopFrom I.B I.Q I.n (none, i, j, (k : Int), bud))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk i j bud st s hR hM hi hj hlo
    rw [verdict_loopFrom, cmp8_range] at hlo ⊢
    refine rnd0 hI ?_ hR hM (by omega) (by omega) hlo
    intro st' s' i0 j0 x y hR' hM' hX hY hx hy hlo'
    have hb : -2 ^ 31 < bud := by
      have := contR_le I.B I.Q I.n k bud (x + 1) (y + 1)
      omega
    have hbh := hM'.hi
    have hn := hI.n31
    by_cases hk8 : 8 ≤ k
    · obtain ⟨s'', hst, hS⟩ := step57_go (env X) st' s' I.pU x y I.n k bud _ _ _ hX hY
        hR'.args.n hR'.k hR'.args.u hR'.j hR'.i rfl hM'.bu hb hbh hk hk8 (by omega) (by omega)
        (by omega)
      have hk' : ((k - 8 : Nat) : Int) = (k : Int) - 8 := by omega
      have hc : contR I.B I.Q I.n k bud (none, x + 1, y + 1) = verdict (loopFrom I.B I.Q I.n
          (none, wrapped I.n (x + 1), wrapped I.n (y + 1), ((k - 8 : Nat) : Int), bud - 1)) := by
        rw [hk']
        unfold contR
        dsimp only
        rw [ite_eq_right (by omega)]
      rw [hc] at hlo' ⊢
      have hw : ∀ z, wrapped I.n z = if I.n ≤ z then z - I.n else z := fun _ => rfl
      exact Final.step hst (ih (k - 8) (by omega) (by omega) (wrapped I.n (x + 1))
        (wrapped I.n (y + 1)) (bud - 1) _ s''
        ⟨hR'.args.write _ _ (by decide), by slot_simp, by rw [hw]; slot_simp,
          by rw [hw]; slot_simp⟩
        (hM'.store hI hS (by omega)) (wrapped_le' hI.n8 hx) (wrapped_le' hI.n8 hy) hlo')
    · obtain ⟨s'', hst, hS⟩ := step57_exit (env X) st' s' I.pU x y I.n k bud _ _ _ hX hY
        hR'.args.n hR'.k hR'.args.u hR'.j hR'.i rfl hM'.bu hb hbh hk (by omega)
      have hc : contR I.B I.Q I.n k bud (none, x + 1, y + 1) = (false, bud - 1) := by
        unfold contR
        dsimp only
        rw [ite_eq_left (by omega)]
      rw [hc] at hlo' ⊢
      have hM'' := hM'.store hI hS hlo'
      exact Final.step hst (Final.out (by slot_simp) hM''.bu hM''.frame)

/-- The last `i1++; i2++;` of the first twelve comparisons (`blocksort.c:406`) and
`k = nblock + 8;` (`blocksort.c:408`), node 24, then the rounds (`loop`). -/
theorem pre12 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 52 = v32 x) (hY : st 53 = v32 y)
    (hx : x + 1 ≤ I.n + 26) (hy : y + 1 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 12 0) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 24 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 12 0) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hn := hI.n31
  have hk : ((I.n + 8 : Nat) : Int) = (I.n : Int) + 8 := by omega
  rw [show List.range' 12 0 = [] from rfl, forIn_nil'] at hlo ⊢
  show Final X I s0 24 st s
    (verdict (loopFrom I.B I.Q I.n (none, x + 1, y + 1, (I.n : Int) + 8, budget)))
  have hlo' : -2 ^ 31 ≤
      (verdict (loopFrom I.B I.Q I.n
        (none, x + 1, y + 1, ((I.n + 8 : Nat) : Int), budget))).2 := by
    rw [hk]
    exact hlo
  rw [← hk]
  exact Final.step (step24 (env X) st s x y I.n hX hY hA.n)
    (loop hI (I.n + 8) (by omega) (x + 1) (y + 1) budget _ s
      ⟨hA.write _ _ (by decide), by slot_simp, by slot_simp, by slot_simp⟩ hM hx hy hlo')

/-- Comparison 12 of the first twelve: node 22 (`i1++; i2++;` of comparison 11,
`blocksort.c:402`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:404-405`) and node 23 (`return (c1 > c2);`); equal, on to node 24. -/
theorem pre11 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 48 = v32 x)
    (hY : st 49 = v32 y) (hx : x + 2 ≤ I.n + 26) (hy : y + 2 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 11 1) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 22 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 11 1) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 11 1 = 11 :: List.range' 12 0 from rfl] at hlo ⊢
  refine Final.step_if (step22 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre12 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step23 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 11 of the first twelve: node 20 (`i1++; i2++;` of comparison 10,
`blocksort.c:398`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:400-401`) and node 21 (`return (c1 > c2);`); equal, on to comparison 12. -/
theorem pre10 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 44 = v32 x)
    (hY : st 45 = v32 y) (hx : x + 3 ≤ I.n + 26) (hy : y + 3 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 10 2) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 20 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 10 2) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 10 2 = 10 :: List.range' 11 1 from rfl] at hlo ⊢
  refine Final.step_if (step20 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre11 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step21 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 10 of the first twelve: node 18 (`i1++; i2++;` of comparison 9,
`blocksort.c:394`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:396-397`) and node 19 (`return (c1 > c2);`); equal, on to comparison 11. -/
theorem pre9 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 40 = v32 x)
    (hY : st 41 = v32 y) (hx : x + 4 ≤ I.n + 26) (hy : y + 4 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 9 3) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 18 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 9 3) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 9 3 = 9 :: List.range' 10 2 from rfl] at hlo ⊢
  refine Final.step_if (step18 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre10 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step19 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 9 of the first twelve: node 16 (`i1++; i2++;` of comparison 8,
`blocksort.c:390`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:392-393`) and node 17 (`return (c1 > c2);`); equal, on to comparison 10. -/
theorem pre8 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 36 = v32 x)
    (hY : st 37 = v32 y) (hx : x + 5 ≤ I.n + 26) (hy : y + 5 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 8 4) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 16 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 8 4) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 8 4 = 8 :: List.range' 9 3 from rfl] at hlo ⊢
  refine Final.step_if (step16 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre9 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step17 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 8 of the first twelve: node 14 (`i1++; i2++;` of comparison 7,
`blocksort.c:386`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:388-389`) and node 15 (`return (c1 > c2);`); equal, on to comparison 9. -/
theorem pre7 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 32 = v32 x)
    (hY : st 33 = v32 y) (hx : x + 6 ≤ I.n + 26) (hy : y + 6 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 7 5) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 14 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 7 5) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 7 5 = 7 :: List.range' 8 4 from rfl] at hlo ⊢
  refine Final.step_if (step14 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre8 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step15 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 7 of the first twelve: node 12 (`i1++; i2++;` of comparison 6,
`blocksort.c:382`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:384-385`) and node 13 (`return (c1 > c2);`); equal, on to comparison 8. -/
theorem pre6 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 28 = v32 x)
    (hY : st 29 = v32 y) (hx : x + 7 ≤ I.n + 26) (hy : y + 7 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 6 6) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 12 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 6 6) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 6 6 = 6 :: List.range' 7 5 from rfl] at hlo ⊢
  refine Final.step_if (step12 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre7 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step13 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 6 of the first twelve: node 10 (`i1++; i2++;` of comparison 5,
`blocksort.c:378`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:380-381`) and node 11 (`return (c1 > c2);`); equal, on to comparison 7. -/
theorem pre5 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 24 = v32 x)
    (hY : st 25 = v32 y) (hx : x + 8 ≤ I.n + 26) (hy : y + 8 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 5 7) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 10 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 5 7) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 5 7 = 5 :: List.range' 6 6 from rfl] at hlo ⊢
  refine Final.step_if (step10 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre6 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step11 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 5 of the first twelve: node 8 (`i1++; i2++;` of comparison 4,
`blocksort.c:374`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:376-377`) and node 9 (`return (c1 > c2);`); equal, on to comparison 6. -/
theorem pre4 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 20 = v32 x)
    (hY : st 21 = v32 y) (hx : x + 9 ≤ I.n + 26) (hy : y + 9 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 4 8) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 8 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 4 8) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 4 8 = 4 :: List.range' 5 7 from rfl] at hlo ⊢
  refine Final.step_if (step8 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre5 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step9 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 4 of the first twelve: node 6 (`i1++; i2++;` of comparison 3,
`blocksort.c:370`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:372-373`) and node 7 (`return (c1 > c2);`); equal, on to comparison 5. -/
theorem pre3 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 16 = v32 x)
    (hY : st 17 = v32 y) (hx : x + 10 ≤ I.n + 26) (hy : y + 10 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 3 9) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 6 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 3 9) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 3 9 = 3 :: List.range' 4 8 from rfl] at hlo ⊢
  refine Final.step_if (step6 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre4 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step7 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 3 of the first twelve: node 4 (`i1++; i2++;` of comparison 2,
`blocksort.c:366`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:368-369`) and node 5 (`return (c1 > c2);`); equal, on to comparison 4. -/
theorem pre2 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 12 = v32 x)
    (hY : st 13 = v32 y) (hx : x + 11 ≤ I.n + 26) (hy : y + 11 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 2 10) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 4 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 2 10) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 2 10 = 2 :: List.range' 3 9 from rfl] at hlo ⊢
  refine Final.step_if (step4 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre3 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step5 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 2 of the first twelve: node 2 (`i1++; i2++;` of comparison 1,
`blocksort.c:362`, then `c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:364-365`) and node 3 (`return (c1 > c2);`); equal, on to comparison 3. -/
theorem pre1 (hI : I.Ok) {st : St} {s : GlobalState} {x y : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 0 = v32 x)
    (hY : st 1 = v32 y) (hx : x + 12 ≤ I.n + 26) (hy : y + 12 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 1 11) (none, x + 1, y + 1) (Gt.step12 I.B budget))).2) :
    Final X I s0 2 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 1 11) (none, x + 1, y + 1) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 1 11 = 1 :: List.range' 2 10 from rfl] at hlo ⊢
  refine Final.step_if (step2 (env X) st s I.pB I.B x y hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! (x + 1)).toNat = (I.B.get! (y + 1)).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre2 hI (hA.write _ _ (by decide)) hM (by slot_simp) (by slot_simp) (by omega)
      (by omega) hlo
  · have hbn : (I.B.get! (x + 1)).toNat ≠ (I.B.get! (y + 1)).toNat :=
      fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step3 (env X) _ s (I.B.get! (x + 1)).toBitVec
      (I.B.get! (y + 1)).toBitVec (by slot_simp) (by slot_simp)) rfl hM

/-- Comparison 1 of the first twelve: node 0 (`c1 = block[i1]; c2 = block[i2]; if (c1 != c2)`,
`blocksort.c:360-361`) and node 1 (`return (c1 > c2);`); equal, on to comparison 2. -/
theorem pre0 (hI : I.Ok) {st : St} {s : GlobalState} {a b : Nat} {budget : Int}
    (hA : ArgsOK I st) (hM : MemOK I s0 s budget) (hX : st 0 = v32 a) (hY : st 1 = v32 b)
    (ha : a + 12 ≤ I.n + 26) (hb : b + 12 ≤ I.n + 26)
    (hlo : -2 ^ 31 ≤ (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 0 12) (none, a, b) (Gt.step12 I.B budget))).2) :
    Final X I s0 0 st s (cont12 I.B I.Q I.n budget
      (forIn (m := Id) (List.range' 0 12) (none, a, b) (Gt.step12 I.B budget))) := by
  have hs := hI.bsize
  have hn := hI.n31
  rw [show List.range' 0 12 = 0 :: List.range' 1 11 from rfl] at hlo ⊢
  refine Final.step_if (step0 (env X) st s I.pB I.B a b hX hY hA.b hM.blk
    (by omega) (by omega) (by omega) (by omega) hI.bend) (fun hb => ?_) (fun hb => ?_)
  · have hbn : (I.B.get! a).toNat = (I.B.get! b).toNat := by rw [hb]
    rw [forIn_cons_yield _ _ _ _ _ (step12_of_eq hbn)] at hlo ⊢
    exact pre1 hI (hA.write _ _ (by decide)) hM ((write_ne _ _ _ 0 (by decide)).trans hX)
      ((write_ne _ _ _ 1 (by decide)).trans hY) (by omega) (by omega) hlo
  · have hbn : (I.B.get! a).toNat ≠ (I.B.get! b).toNat := fun h => hb (UInt8.toNat_inj.mp h)
    rw [forIn_cons_done _ _ _ _ _ (step12_of_ne hbn)]
    exact Final.ret9 (step1 (env X) _ s (I.B.get! a).toBitVec (I.B.get! b).toBitVec
      (by slot_simp) (by slot_simp)) rfl hM

end

end Bzip2LeanMLIR.Fn.mainGtU
