import fn.mainSimpleSort.Mem

/-!
# `mainSimpleSort`: the loops

One lemma per loop of `blocksort.c:500-554`, from the loop's head to its exit, in the memories
`mm m L q B` of `Mem.lean`, each by induction on what is left of the loop, against the Oracle's
loop of `Oracle.lean`:

* `inner_run`: the loop of one insertion (`blocksort.c:514-520`). The C writes the insertion out
  three times ("copy 1" to "copy 3", `blocksort.c:510-550`), so the lifted code has its blocks
  three times, with other values live. `loadBlk`, `cmpBlk` and `shiftBlk` are the three copies'
  common text, and `copy1`, `copy2` and `copy3` say, by `rfl`, that the lifted blocks are
  instances of it; the loop is then proved once, for a `Copy`.
* `insert_run`: `v = ptr[i]`, then that loop.
* `pass_run`: the insertions of a pass from the head of a group of three on
  (`blocksort.c:508-553`): it ends the pass at `bb133`, or the function if the budget is negative
  after a group.
* `passes_run`: the passes (`blocksort.c:504-554`), to the return.
* `search_run`: the search for the first gap (`blocksort.c:500-502`).

Every comparison is a call of `mainGtU`, by its `Spec` (`call_gt`). The budget at the end bounds
the budget after each call from below (`le_shifted`, `passFrom_le`), so `Hyps.budget_ge` gives
the callee's precondition that its decrements do not overflow. The other `nsw` operations stay
in `[-1, hi + 1]`.
-/

namespace Bzip2.Bridge.Fn.mainSimpleSort

open Bzip2.Bridge
open Bzip2.Bridge.Fn.mainGtU (ret8 toInt_ofNat32 toInt_ofInt32)
open Bzip2.Proofs.Compress.MainSort.ShellModel (shiftLoop)
open private simpleSort gaps gt from Bzip2.Oracle.Compress.MainSort

/-! ## The blocks the three copies share -/

/-- `v = ptr[i]; j = i;` (`blocksort.c:512-513`), then the block `k v`. -/
def loadBlk (arg : Ptr) (i : Bits 32) (k : Bits 32 → Label) : M (Step Label Unit) := do
  let i35 := (i.signExtend 64)
  let i36_ix0 ← i35.index
  let i36 ← gep arg [i36_ix0 * 4]
  let i37 ← load 32 i36 4
  pure (.jump (k i37))

/-- The comparison `mainGtU (ptr[j-h]+d, v+d, ...)` (`blocksort.c:514-516`), then the block `b`
if it holds, else `x`. -/
def cmpBlk (E : Env) (arg arg4 arg5 : Ptr) (arg6 arg9 : Bits 32) (arg10 : Ptr) (i29 v j : Bits 32)
    (b x : Label) : M (Step Label Unit) := do
  let i39 ← sub true false j i29
  let i40 := (i39.signExtend 64)
  let i41_ix0 ← i40.index
  let i41 ← gep arg [i41_ix0 * 4]
  let i42 ← load 32 i41 4
  let i43 ← add false false i42 arg9
  let i44 ← add false false v arg9
  let i45 ← E.call "mainGtU" [.int 32 i43, .int 32 i44, .ptr arg4, .ptr arg5, .int 32 arg6, .ptr
    arg10] >>= Val.asInt 8
  let i46 := (Bits.ne i45 (Bits.ofBitVec (0 : BitVec 8)))
  if (← i46.branch) then
    pure (.jump b)
  else
    pure (.jump x)

/-- `ptr[j] = ptr[j-h]; j = j - h;` (`blocksort.c:517-518`), then the block `x` if
`j <= lo + h - 1` (`blocksort.c:519`), else `hd`. -/
def shiftBlk (arg : Ptr) (arg7 i29 j : Bits 32) (x hd : Bits 32 → Label) :
    M (Step Label Unit) := do
  let i48 ← sub true false j i29
  let i49 := (i48.signExtend 64)
  let i50_ix0 ← i49.index
  let i50 ← gep arg [i50_ix0 * 4]
  let i51 ← load 32 i50 4
  let i52 := (j.signExtend 64)
  let i53_ix0 ← i52.index
  let i53 ← gep arg [i53_ix0 * 4]
  store i51 i53 4
  let i54 ← sub true false j i29
  let i55 ← add true false arg7 i29
  let i56 ← sub true false i55 (Bits.ofBitVec (1 : BitVec 32))
  let i57 := (Bits.sle i54 i56)
  if (← i57.branch) then
    pure (.jump (x (Bits.phi i54)))
  else
    pure (.jump (hd (Bits.phi i54)))

/-- One of the three copies: its first block `ld`, and, for the entry `v` and the place `j`, the
loop's head `hd v j`, its body `bd v j` and its exit `ex v j`. -/
structure Copy (E : Env) (arg arg4 arg5 : Ptr) (arg6 arg7 arg9 : Bits 32) (arg10 : Ptr)
    (i29 i : Bits 32) (ld : Label) (hd bd ex : Bits 32 → Bits 32 → Label) : Prop where
  load : step E ld = loadBlk arg i fun v => hd v (Bits.phi i)
  head : ∀ v j, step E (hd v j) =
    cmpBlk E arg arg4 arg5 arg6 arg9 arg10 i29 v j (bd v j) (ex v (Bits.phi j))
  body : ∀ v j, step E (bd v j) = shiftBlk arg arg7 i29 j (ex v) (hd v)

section
variable (E : Env) (arg arg4 arg5 : Ptr) (arg6 arg7 arg8 arg9 : Bits 32) (arg10 : Ptr)
  (x1 i29 i : Bits 32)

/-- "copy 1" (`blocksort.c:510-521`). -/
theorem copy1 : Copy E arg arg4 arg5 arg6 arg7 arg9 arg10 i29 i
    (.bb34 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i)
    (fun v j => .bb38 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v)
    (fun v j => .bb47 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v j)
    (fun v j => .bb60 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- "copy 2" (`blocksort.c:524-535`). -/
theorem copy2 : Copy E arg arg4 arg5 arg6 arg7 arg9 arg10 i29 i
    (.bb66 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i)
    (fun v j => .bb70 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v)
    (fun v j => .bb79 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v j)
    (fun v j => .bb92 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- "copy 3" (`blocksort.c:538-549`). -/
theorem copy3 : Copy E arg arg4 arg5 arg6 arg7 arg9 arg10 i29 i
    (.bb98 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i)
    (fun v j => .bb102 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v)
    (fun v j => .bb111 arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v j)
    (fun v j => .bb124 j arg arg4 arg5 arg6 arg7 arg8 arg9 arg10 x1 i29 i v) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end

theorem run_asInt8 (b : BitVec 8) (M : Mem) :
    (Val.asInt 8 (.int 8 (Bits.ofBitVec b))).run M = .ok (Bits.ofBitVec b, M) := by
  simp only [Val.asInt, ↓reduceDIte, run_pure]

theorem run_add_ofNat (a b : Nat) (M : Mem) :
    (add false false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run
      M = .ok (Bits.ofBitVec (BitVec.ofNat 32 (a + b)), M) := by
  rw [run_add (by simp) (by simp), ← BitVec.ofNat_add]

theorem pred_mul_add (c a : Nat) (h : 1 ≤ c) : (c - 1) * a + a = c * a := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]

section
variable {E : Env} {m : Mem} {L : Lay} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {n lo hi d : Nat} {budget : Int}

/-! ## One insertion -/

/-- The loop of one insertion (`blocksort.c:514-520`), from the place `j` on, is the Oracle's
`shiftLoop`. -/
theorem inner_run (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU")) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) {g : Nat} (hg : 1 ≤ g)
    {i : Bits 32} {ld : Label} {hd bd ex : Bits 32 → Bits 32 → Label}
    (C : Copy E (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n)
      (BitVec.ofNat 32 lo) (BitVec.ofNat 32 d) (.mem L.kd L.od) (BitVec.ofNat 32 g) i ld hd bd ex)
    (v : Nat) (hv : v < n) :
    ∀ (c : Nat) (q : Array Nat) (B : Int) (j : Nat), j - lo = c → lo + g ≤ j → j ≤ hi →
      InWin p n lo hi q → B < 2 ^ 31 →
      -2 ^ 31 ≤ (shiftLoop block quadrant n lo g d v (q, B, j)).2.1 →
      ∃ k, k ≤ 2 * c ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (hd (BitVec.ofNat 32 v) (BitVec.ofNat 32 j))).run
            (mm m L q B) =
          (Step.run (step E) fuel (ex (BitVec.ofNat 32 v)
            (BitVec.ofNat 32 (shiftLoop block quadrant n lo g d v (q, B, j)).2.2))).run
            (mm m L (shiftLoop block quadrant n lo g d v (q, B, j)).1
              (shiftLoop block quadrant n lo g d v (q, B, j)).2.1) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro q B j hj hlo hhi hw hB hge
  have hsz := h.hi_lt
  have hlt := h.lo_lt
  have hps := h.ptr_size
  have hh31 := h.hi_lt31
  have hj31 : j < 2 ^ 31 := by omega
  have hx := hw.lt (j - g) (by omega) (by omega)
  have hle := gt_le block quadrant n (q[j - g]! + d) (v + d) B
  have hge' : -2 ^ 31 ≤ (gt block quadrant n (q[j - g]! + d) (v + d) B).2 := by
    rw [shiftLoop_eq] at hge
    split_ifs at hge
    · exact hge
    · exact Int.le_trans hge (shiftLoop_le block quadrant n lo d hg v _ _ _ (j - g) rfl (by omega))
    · exact hge
  have s1 := fun M => run_sub_nat j g M hj31 (by omega)
  have x1 := toInt_sext (j - g) (by omega)
  have g1 := gep_p (B := B) h hw.size (j - g) (by omega)
  have l1 := load_p (B := B) h hw.size (j - g) (by omega)
  have ca := call_gt (q := q) hc hs h q[j - g]! v hx hv hB hge'
  rw [shiftLoop_eq]
  cases hb : (gt block quadrant n (q[j - g]! + d) (v + d) B).1 with
  | false =>
    refine ⟨1, by omega, fun fuel => ?_⟩
    simp only [run_step_succ, C.head, cmpBlk, run_bind, s1, bits_simp, Bits.run_index, x1, g1, l1,
      run_add_ofNat, ca, run_asInt8, ret8_ne, hb, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  | true =>
    have x2 := toInt_sext j hj31
    have g2 := gep_p (B := (gt block quadrant n (q[j - g]! + d) (v + d) B).2) h hw.size (j - g)
      (by omega)
    have l2 := load_p (B := (gt block quadrant n (q[j - g]! + d) (v + d) B).2) h hw.size (j - g)
      (by omega)
    have g3 := gep_p (B := (gt block quadrant n (q[j - g]! + d) (v + d) B).2) h hw.size j
      (by omega)
    have st := store_p (B := (gt block quadrant n (q[j - g]! + d) (v + d) B).2) h hw.size j
      (by omega) q[j - g]!
    have a1 := fun M => run_add_nat lo g M (by omega)
    have s2 := fun M => run_sub_nat (lo + g) 1 M (by omega) (by omega)
    have c1 := sle_nat (j - g) (lo + g - 1) (by omega) (by omega)
    simp only [↓reduceIte]
    by_cases hj' : j - g ≤ lo + g - 1
    · refine ⟨2, by omega, fun fuel => ?_⟩
      rw [ite_pos hj', show fuel + 2 = fuel + 1 + 1 by rfl]
      simp only [run_step_succ, C.head, C.body, cmpBlk, shiftBlk, run_bind, s1, bits_simp,
        Bits.run_index, x1, g1, l1, run_add_ofNat, ca, run_asInt8, ret8_ne, hb, Bits.run_branch,
        ↓reduceIte, run_pure, x2, g2, l2, g3, st, a1, one32, s2, c1, decide_eq_true hj']
    · rw [ite_neg hj']
      have hge2 := hge
      rw [shiftLoop_eq, ite_pos hb, ite_neg hj'] at hge2
      obtain ⟨k, hk, hrun⟩ := ih (j - g - lo) (by omega) (q.set! j q[j - g]!)
        (gt block quadrant n (q[j - g]! + d) (v + d) B).2 (j - g) rfl (by omega) (by omega)
        (hw.set j _ hx) (by omega) hge2
      refine ⟨k + 2, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega]
      simp only [run_step_succ, C.head, C.body, cmpBlk, shiftBlk, run_bind, s1, bits_simp,
        Bits.run_index, x1, g1, l1, run_add_ofNat, ca, run_asInt8, ret8_ne, hb, Bits.run_branch,
        ↓reduceIte, run_pure, x2, g2, l2, g3, st, a1, one32, s2, c1, decide_eq_false hj',
        Bool.false_eq_true]
      exact hrun fuel

/-- One insertion but its last store (`blocksort.c:512-520`): `v = ptr[i]`, and the loop. -/
theorem insert_run (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU")) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) {g : Nat} (hg : 1 ≤ g) (i : Nat)
    {ld : Label} {hd bd ex : Bits 32 → Bits 32 → Label}
    (C : Copy E (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n)
      (BitVec.ofNat 32 lo) (BitVec.ofNat 32 d) (.mem L.kd L.od) (BitVec.ofNat 32 g)
      (BitVec.ofNat 32 i) ld hd bd ex)
    (q : Array Nat) (B : Int) (hlo : lo + g ≤ i) (hhi : i ≤ hi) (hw : InWin p n lo hi q)
    (hB : B < 2 ^ 31) (hge : -2 ^ 31 ≤ (shifted block quadrant n lo g d i q B).2.1) :
    ∃ k, k ≤ 2 * (hi - lo) + 1 ∧ ∀ fuel,
      (Step.run (step E) (fuel + k) ld).run (mm m L q B) =
        (Step.run (step E) fuel (ex (BitVec.ofNat 32 q[i]!)
          (BitVec.ofNat 32 (shifted block quadrant n lo g d i q B).2.2))).run
          (mm m L (shifted block quadrant n lo g d i q B).1
            (shifted block quadrant n lo g d i q B).2.1) := by
  have hsz := h.hi_lt
  have hlt := h.lo_lt
  have hsl := h.size_le
  have hh31 := h.hi_lt31
  obtain ⟨k, hk, hrun⟩ := inner_run hc hs h hg C q[i]! (hw.lt i (by omega) hhi) _ q B i rfl hlo hhi
    hw hB hge
  refine ⟨k + 1, by omega, fun fuel => ?_⟩
  have x1 := toInt_sext i (by omega)
  have g1 := gep_p (B := B) h hw.size i (by omega)
  have l1 := load_p (B := B) h hw.size i (by omega)
  rw [show fuel + (k + 1) = fuel + k + 1 by omega]
  simp only [run_step_succ, C.load, loadBlk, run_bind, bits_simp, Bits.run_index, x1, g1, l1,
    run_pure]
  exact hrun fuel

/-! ## A pass -/

/-- Where the lifted code is after the insertions `r` of a pass: returned, if they ended early
with a negative budget (`blocksort.c:552`), else at the end of the pass. -/
def passExit (E : Env) (m : Mem) (L : Lay) (n lo hi d : Nat) (x1 : Bits 32) (fuel : Nat)
    (r : Bzip2.Proofs.Compress.MainSort.ShellModel.InsertState) : Except Stop (Unit × Mem) :=
  match r.1 with
  | some v => .ok ((), mm m L v.1 v.2)
  | none => (Step.run (step E) fuel (.bb133 (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq)
      (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d)
      (.mem L.kd L.od) x1)).run (mm m L r.2.1 r.2.2)

/-- The insertions of the pass with the gap `g` from the place `i` on, where a group of three
begins (`blocksort.c:508-553`), are the Oracle's. -/
theorem pass_run (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU")) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) {g : Nat} (hg : 1 ≤ g) (x1 : Bits 32) :
    ∀ (c i : Nat) (q : Array Nat) (B : Int), hi + 1 - i = c → lo + g ≤ i →
      (i - (lo + g)) % 3 = 0 → i ≤ hi + 1 → InWin p n lo hi q → B < 2 ^ 31 →
      -2 ^ 31 ≤ (insFrom block quadrant n lo hi g d i q B).2.2 →
      ∃ k, k ≤ c * (2 * (hi - lo) + 4) + 2 ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb31 (BitVec.ofNat 32 i) (.mem L.kp L.op) (.mem L.kb L.ob)
          (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)
          (BitVec.ofNat 32 d) (.mem L.kd L.od) x1 (BitVec.ofNat 32 g))).run (mm m L q B) =
        passExit E m L n lo hi d x1 fuel (insFrom block quadrant n lo hi g d i q B) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro i q B hci hlo hmod hhi hw hB hge
  have hsz := h.hi_lt
  have hlt := h.lo_lt
  have hsl := h.size_le
  have hh31 := h.hi_lt31
  have c0 := slt_nat hi i (by omega) (by omega)
  by_cases h1 : i ≤ hi
  swap
  · refine ⟨1, by omega, fun fuel => ?_⟩
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega)]
    simp only [run_step_succ, step, bb31, run_bind, bits_simp, c0,
      decide_eq_true (show hi < i by omega), Bits.run_branch, ↓reduceIte, run_pure, passExit]
  -- "copy 1"
  have hge1 := le_shifted block quadrant n lo hi d hg i hlo h1 q B _ hge
  have hB1 : (shifted block quadrant n lo g d i q B).2.1 ≤ B :=
    shiftLoop_le block quadrant n lo d hg q[i]! i q B i rfl hlo
  obtain ⟨hw1, hj1, hj1'⟩ : InWin p n lo hi (shifted block quadrant n lo g d i q B).1 ∧
      lo ≤ (shifted block quadrant n lo g d i q B).2.2 ∧
      (shifted block quadrant n lo g d i q B).2.2 ≤ i :=
    shiftLoop_win block quadrant d hg q[i]! i q B i rfl hlo h1 hw
  obtain ⟨k1, hk1, run1⟩ := insert_run hc hs h hg i
    (copy1 E _ _ _ _ _ (BitVec.ofNat 32 hi) _ _ x1 _ _) q B hlo h1 hw hB hge1
  have hw1' := inserted_win block quadrant n lo hi d hg i hlo h1 q B hw
  have y1 := toInt_sext (shifted block quadrant n lo g d i q B).2.2 (by omega)
  have g1 := gep_p (B := (shifted block quadrant n lo g d i q B).2.1) h hw1.size
    (shifted block quadrant n lo g d i q B).2.2 (by omega)
  have t1 := store_p (B := (shifted block quadrant n lo g d i q B).2.1) h hw1.size
    (shifted block quadrant n lo g d i q B).2.2 (by omega) q[i]!
  have a1 := fun M => run_add_nat i 1 M (by omega)
  have c1 := slt_nat hi (i + 1) (by omega) (by omega)
  rw [insFrom_eq _ _ _ _ _ _ _ _ h1, ite_neg (by omega)] at hge ⊢
  have hm1 : (c - 1) * (2 * (hi - lo) + 4) + (2 * (hi - lo) + 4) = c * (2 * (hi - lo) + 4) :=
    pred_mul_add c _ (by omega)
  by_cases h2 : i + 1 ≤ hi
  swap
  · refine ⟨k1 + 2, by omega, fun fuel => ?_⟩
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega), show fuel + (k1 + 2) = fuel + 1 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb31, run_bind, bits_simp, c0,
      decide_eq_false (show ¬ hi < i by omega), Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    rw [run1]
    simp only [run_step_succ, step, bb60, run_bind, bits_simp, Bits.run_index, y1, g1, t1, one32,
      a1, c1, decide_eq_true (show hi < i + 1 by omega), Bits.run_branch, ↓reduceIte, run_pure,
      passExit]
  -- "copy 2"
  generalize hq1 : inserted block quadrant n lo g d i q B = q1 at *
  generalize hb1 : (shifted block quadrant n lo g d i q B).2.1 = B1 at *
  have hq1' : (shifted block quadrant n lo g d i q B).1.set!
      (shifted block quadrant n lo g d i q B).2.2 q[i]! = q1 := hq1
  have hge2 := le_shifted block quadrant n lo hi d hg (i + 1) (by omega) h2 q1 B1 _ hge
  have hB2 : (shifted block quadrant n lo g d (i + 1) q1 B1).2.1 ≤ B1 :=
    shiftLoop_le block quadrant n lo d hg q1[i + 1]! (i + 1) q1 B1 (i + 1) rfl (by omega)
  obtain ⟨hw2, hj2, hj2'⟩ : InWin p n lo hi (shifted block quadrant n lo g d (i + 1) q1 B1).1 ∧
      lo ≤ (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 ∧
      (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 ≤ (i + 1) :=
    shiftLoop_win block quadrant d hg q1[i + 1]! (i + 1) q1 B1 (i + 1) rfl
    (by omega) h2 hw1'
  obtain ⟨k2, hk2, run2⟩ := insert_run hc hs h hg (i + 1)
    (copy2 E _ _ _ _ _ (BitVec.ofNat 32 hi) _ _ x1 _ _) q1 B1 (by omega) h2 hw1' (by omega) hge2
  have hw2' := inserted_win block quadrant n lo hi d hg (i + 1) (by omega) h2 q1 B1 hw1'
  have y2 := toInt_sext (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 (by omega)
  have g2 := gep_p (B := (shifted block quadrant n lo g d (i + 1) q1 B1).2.1) h hw2.size
    (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 (by omega)
  have t2 := store_p (B := (shifted block quadrant n lo g d (i + 1) q1 B1).2.1) h hw2.size
    (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 (by omega) q1[i + 1]!
  have a2 := fun M => run_add_nat (i + 1) 1 M (by omega)
  have c2 := slt_nat hi (i + 1 + 1) (by omega) (by omega)
  rw [insFrom_eq _ _ _ _ _ _ _ _ h2, ite_neg (by omega)] at hge ⊢
  have hm2 : (c - 2) * (2 * (hi - lo) + 4) + (2 * (hi - lo) + 4) =
      (c - 1) * (2 * (hi - lo) + 4) :=
    pred_mul_add (c - 1) _ (by omega)
  by_cases h3 : i + 1 + 1 ≤ hi
  swap
  · refine ⟨k1 + k2 + 3, by omega, fun fuel => ?_⟩
    rw [insFrom_end _ _ _ _ _ _ _ _ (by omega),
      show fuel + (k1 + k2 + 3) = fuel + 1 + k2 + 1 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb31, run_bind, bits_simp, c0,
      decide_eq_false (show ¬ hi < i by omega), Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    rw [run1]
    simp only [run_step_succ, step, bb60, run_bind, bits_simp, Bits.run_index, y1, g1, t1, one32,
      a1, c1, decide_eq_false (show ¬ hi < i + 1 by omega), Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
    rw [hq1', run2]
    simp only [run_step_succ, step, bb92, run_bind, bits_simp, Bits.run_index, y2, g2, t2, one32,
      a2, c2, decide_eq_true (show hi < i + 1 + 1 by omega), Bits.run_branch, ↓reduceIte, run_pure,
      passExit]
  -- "copy 3", and the check of the budget
  generalize hq2 : inserted block quadrant n lo g d (i + 1) q1 B1 = q2 at *
  generalize hb2 : (shifted block quadrant n lo g d (i + 1) q1 B1).2.1 = B2 at *
  have hq2' : (shifted block quadrant n lo g d (i + 1) q1 B1).1.set!
      (shifted block quadrant n lo g d (i + 1) q1 B1).2.2 q1[i + 1]! = q2 := hq2
  have hge3 := le_shifted block quadrant n lo hi d hg (i + 1 + 1) (by omega) h3 q2 B2 _ hge
  have hB3 : (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1 ≤ B2 :=
    shiftLoop_le block quadrant n lo d hg q2[i + 1 + 1]! (i + 1 + 1) q2 B2 (i + 1 + 1) rfl
    (by omega)
  obtain ⟨hw3, hj3, hj3'⟩ : InWin p n lo hi (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).1 ∧
      lo ≤ (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.2 ∧
      (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.2 ≤ (i + 1 + 1) :=
    shiftLoop_win block quadrant d hg q2[i + 1 + 1]! (i + 1 + 1) q2 B2
    (i + 1 + 1) rfl (by omega) h3 hw2'
  obtain ⟨k3, hk3, run3⟩ := insert_run hc hs h hg (i + 1 + 1)
    (copy3 E _ _ _ _ _ (BitVec.ofNat 32 hi) _ _ x1 _ _) q2 B2 (by omega) h3 hw2' (by omega) hge3
  have hw3' := inserted_win block quadrant n lo hi d hg (i + 1 + 1) (by omega) h3 q2 B2 hw2'
  have y3 := toInt_sext (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.2 (by omega)
  have g3 := gep_p (B := (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1) h hw3.size
    (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.2 (by omega)
  have t3 := store_p (B := (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1) h hw3.size
    (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.2 (by omega) q2[i + 1 + 1]!
  have a3 := fun M => run_add_nat (i + 1 + 1) 1 M (by omega)
  have l3 := load_d (q := inserted block quadrant n lo g d (i + 1 + 1) q2 B2)
    (B := (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1) h
  have c3 := slt_zero_int (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1 (by omega)
    (by omega)
  have hm3 : (c - 3) * (2 * (hi - lo) + 4) + (2 * (hi - lo) + 4) =
      (c - 2) * (2 * (hi - lo) + 4) :=
    pred_mul_add (c - 2) _ (by omega)
  rw [insFrom_eq _ _ _ _ _ _ _ _ h3] at hge ⊢
  by_cases hneg : (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1 < 0
  · refine ⟨k1 + k2 + k3 + 5, by omega, fun fuel => ?_⟩
    rw [ite_pos ⟨by omega, hneg⟩,
      show fuel + (k1 + k2 + k3 + 5) = fuel + 1 + 1 + k3 + 1 + k2 + 1 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb31, run_bind, bits_simp, c0,
      decide_eq_false (show ¬ hi < i by omega), Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    rw [run1]
    simp only [run_step_succ, step, bb60, run_bind, bits_simp, Bits.run_index, y1, g1, t1, one32,
      a1, c1, decide_eq_false (show ¬ hi < i + 1 by omega), Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
    rw [hq1', run2]
    simp only [run_step_succ, step, bb92, run_bind, bits_simp, Bits.run_index, y2, g2, t2, one32,
      a2, c2, decide_eq_false (show ¬ hi < i + 1 + 1 by omega), Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [hq2', run3]
    simp only [run_step_succ, step, bb124, bb135, run_bind, bits_simp, Bits.run_index, y3, g3, t3,
      one32, a3, l3, c3, decide_eq_true hneg, Bits.run_branch, ↓reduceIte, run_pure, passExit]
  · have hge4 := hge
    rw [ite_neg (fun e => hneg e.2)] at hge4
    obtain ⟨k4, hk4, run4⟩ := ih (c - 3) (by omega) (i + 1 + 1 + 1)
      (inserted block quadrant n lo g d (i + 1 + 1) q2 B2)
      (shifted block quadrant n lo g d (i + 1 + 1) q2 B2).2.1 (by omega) (by omega) (by omega)
      (by omega) hw3' (by omega) hge4
    refine ⟨k1 + k2 + k3 + k4 + 4, by omega, fun fuel => ?_⟩
    rw [ite_neg (fun e => hneg e.2),
      show fuel + (k1 + k2 + k3 + k4 + 4) = fuel + k4 + 1 + k3 + 1 + k2 + 1 + k1 + 1 by omega]
    simp only [run_step_succ, step, bb31, run_bind, bits_simp, c0,
      decide_eq_false (show ¬ hi < i by omega), Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    rw [run1]
    simp only [run_step_succ, step, bb60, run_bind, bits_simp, Bits.run_index, y1, g1, t1, one32,
      a1, c1, decide_eq_false (show ¬ hi < i + 1 by omega), Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
    rw [hq1', run2]
    simp only [run_step_succ, step, bb92, run_bind, bits_simp, Bits.run_index, y2, g2, t2, one32,
      a2, c2, decide_eq_false (show ¬ hi < i + 1 + 1 by omega), Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure]
    rw [hq2', run3]
    simp only [run_step_succ, step, bb124, run_bind, bits_simp, Bits.run_index, y3, g3, t3,
      one32, a3, l3, c3, decide_eq_false hneg, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
    exact run4 fuel

/-! ## The passes -/

/-- The passes with the gaps `hp - 1`, ..., 0 (`blocksort.c:504-554`), to the return. The C's
`hp` is one less than the number of gaps left. -/
theorem passes_run (hc : Bzip2.Bridge.Fn.mainGtU.Spec E (E.call "mainGtU")) (hs : StackRoom E m 0)
    (h : Hyps E.glob m L p block quadrant n lo hi d budget) (hlh : lo ≤ hi) :
    ∀ (hp : Nat) (q : Array Nat) (B : Int), hp ≤ 13 → (∀ k < hp, gaps[k]! < hi - lo + 1) →
      InWin p n lo hi q → B < 2 ^ 31 →
      -2 ^ 31 ≤ (passFrom block quadrant n lo hi d hp q B).2 →
      ∃ k, k ≤ hp * ((hi - lo + 1) * (2 * (hi - lo) + 4) + 5) + 2 ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb24 (BitVec.ofInt 32 ((hp : Int) - 1)) (.mem L.kp L.op)
          (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo)
          (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od))).run (mm m L q B) =
        .ok ((), mm m L (passFrom block quadrant n lo hi d hp q B).1
          (passFrom block quadrant n lo hi d hp q B).2) := by
  intro hp
  induction hp with
  | zero =>
    intro q B _ _ _ _ _
    refine ⟨2, by omega, fun fuel => ?_⟩
    have c0 : BitVec.sle (0 : BitVec 32) (BitVec.ofInt 32 (((0 : Nat) : Int) - 1)) = false := rfl
    rw [show fuel + 2 = fuel + 1 + 1 by rfl]
    simp only [run_step_succ, step, bb24, bb135, run_bind, bits_simp, c0, Bits.run_branch,
      Bool.false_eq_true, ↓reduceIte, run_pure, passFrom]
  | succ hp ih =>
    intro q B hp13 hgaps hw hB hge
    have e1 : ((hp + 1 : Nat) : Int) - 1 = (hp : Int) := by omega
    rw [e1]
    have hsz := h.hi_lt
    have hsl := h.size_le
    have hh31 := h.hi_lt31
    have hg := gaps_pos hp (by omega)
    have hgl := hgaps hp (by omega)
    have hle := insFrom_le block quadrant n lo hi d hg _ (lo + gaps[hp]!) q B rfl (Nat.le_refl _)
    have hw' := insFrom_win block quadrant n lo hi d hg _ (lo + gaps[hp]!) q B rfl
      (Nat.le_refl _) hw
    have hge' : -2 ^ 31 ≤
        (insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B).2.2 := by
      unfold passFrom at hge
      dsimp only at hge
      split at hge
      · rename_i v hv
        rw [← hle.2 v hv]
        exact hge
      · exact Int.le_trans hge (passFrom_le block quadrant n lo hi d hp (by omega) _ _)
    obtain ⟨k1, hk1, run1⟩ := pass_run hc hs h hg (BitVec.ofInt 32 (hp : Int)) _
      (lo + gaps[hp]!) q B rfl (Nat.le_refl _) (by omega) (by omega) hw hB hge'
    have hk1' : k1 ≤ (hi - lo + 1) * (2 * (hi - lo) + 4) + 2 :=
      Nat.le_trans hk1 (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    have c0 : BitVec.sle (0 : BitVec 32) (BitVec.ofInt 32 (hp : Int)) = true := by
      rw [Bzip2.Bridge.Fn.mainGtU.sle_zero_ofInt _ (by omega) (by omega)]
      simp
    have x1 := toInt_sext_int (hp : Int) (by omega) (by omega)
    have g1 := gep_g (q := q) (B := B) h hp (by omega)
    have l1 := load_g (q := q) (B := B) h hp (by omega)
    have a1 := fun M => run_add_nat lo gaps[hp]! M (by omega)
    have hm : (hp + 1) * ((hi - lo + 1) * (2 * (hi - lo) + 4) + 5) =
        hp * ((hi - lo + 1) * (2 * (hi - lo) + 4) + 5) +
          ((hi - lo + 1) * (2 * (hi - lo) + 4) + 5) := Nat.succ_mul _ _
    have start : ∀ fuel, (Step.run (step E) (fuel + k1 + 1 + 1)
          (.bb24 (BitVec.ofInt 32 (hp : Int)) (.mem L.kp L.op)
          (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo)
          (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od))).run (mm m L q B) =
        passExit E m L n lo hi d (BitVec.ofInt 32 (hp : Int)) fuel
          (insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B) := by
      intro fuel
      rw [← run1]
      simp only [run_step_succ, step, bb24, bb26, run_bind, bits_simp, c0, Bits.run_branch,
        ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1, a1]
    cases hr : (insFrom block quadrant n lo hi gaps[hp]! d (lo + gaps[hp]!) q B).1 with
    | some v =>
      refine ⟨k1 + 2, by omega, fun fuel => ?_⟩
      rw [show fuel + (k1 + 2) = fuel + k1 + 1 + 1 by omega, start]
      simp only [passExit, passFrom, hr]
    | none =>
      have hge2 := hge
      simp only [passFrom, hr] at hge2
      obtain ⟨k2, hk2, run2⟩ := ih _ _ (by omega) (fun k hk => hgaps k (by omega)) hw'
        (by omega) hge2
      have a2 := fun M => run_add_int (hp : Int) (-1) M (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      refine ⟨k2 + 1 + k1 + 2, by omega, fun fuel => ?_⟩
      rw [show fuel + (k2 + 1 + k1 + 2) = fuel + k2 + 1 + k1 + 1 + 1 by omega, start]
      simp only [passExit, passFrom, hr]
      rw [← run2 fuel, show (hp : Int) - 1 = (hp : Int) + -1 by omega]
      simp only [run_step_succ, step, bb133, run_bind, bits_simp, a2, run_pure]

/-! ## The first gap -/

/-- The search for the first gap that is not below the number of places
(`blocksort.c:500-502`), from the index `hp` on. It stops inside `incs`, as the last gap is not
below that number, and every gap before the one it finds is. -/
theorem search_run (h : Hyps E.glob m L p block quadrant n lo hi d budget) (q : Array Nat)
    (B : Int) : ∀ (c hp : Nat), 13 - hp = c → hp ≤ 13 → (∀ k < hp, gaps[k]! < hi - lo + 1) →
      ∃ k, k ≤ 2 * c + 2 ∧ gapFrom (hi - lo + 1) hp ≤ 13 ∧
        (∀ k < gapFrom (hi - lo + 1) hp, gaps[k]! < hi - lo + 1) ∧ ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb15 (BitVec.ofNat 32 hp) (.mem L.kp L.op)
          (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n) (BitVec.ofNat 32 lo)
          (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od)
          (BitVec.ofNat 32 (hi - lo + 1)))).run (mm m L q B) =
        (Step.run (step E) fuel (.bb24 (BitVec.ofInt 32 ((gapFrom (hi - lo + 1) hp : Int) - 1))
          (.mem L.kp L.op) (.mem L.kb L.ob) (.mem L.kq L.oq) (BitVec.ofNat 32 n)
          (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) (BitVec.ofNat 32 d) (.mem L.kd L.od))).run
          (mm m L q B) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro hp hcp hp13 hgaps
  have hsl := h.size_le
  have hh31 := h.hi_lt31
  have hgl := gaps_le hp (by omega)
  have x1 := toInt_sext hp (by omega)
  have g1 := gep_g (q := q) (B := B) h hp (by omega)
  have l1 := load_g (q := q) (B := B) h hp (by omega)
  have c1 := slt_nat gaps[hp]! (hi - lo + 1) (by omega) (by omega)
  rw [gapFrom_eq]
  by_cases hlt : gaps[hp]! < hi - lo + 1
  · have hne : hp ≠ 13 := by
      rintro rfl
      have : gaps[13]! = 2391484 := rfl
      omega
    have a1 := fun M => run_add_nat hp 1 M (by omega)
    obtain ⟨k, hk, h13, hall, hrun⟩ := ih (13 - (hp + 1)) (by omega) (hp + 1) rfl (by omega)
      (fun k hk => by
        rcases Nat.lt_or_ge k hp with h' | h'
        · exact hgaps k h'
        · rw [show k = hp by omega]; exact hlt)
    rw [ite_pos hlt]
    refine ⟨k + 2, by omega, h13, hall, fun fuel => ?_⟩
    rw [show fuel + (k + 2) = fuel + k + 1 + 1 by omega, ← hrun]
    simp only [run_step_succ, step, bb15, bb20, run_bind, bits_simp, Bits.run_index, x1, g1, l1, c1,
      decide_eq_true hlt, Bits.run_branch, ↓reduceIte, run_pure, one32, a1]
  · rw [ite_neg hlt]
    refine ⟨2, by omega, hp13, hgaps, fun fuel => ?_⟩
    have a1 := fun M => run_add_int (hp : Int) (-1) M (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rw [BitVec.ofInt_natCast] at a1
    rw [show fuel + 2 = fuel + 1 + 1 by rfl]
    simp only [run_step_succ, step, bb15, bb22, run_bind, bits_simp, Bits.run_index, x1, g1, l1, c1,
      decide_eq_false hlt, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, a1]
    rfl

end

end Bzip2.Bridge.Fn.mainSimpleSort
