import fn.mainQSort3.Mem

/-!
# `mainQSort3`: the partition and the block swaps (`blocksort.c:661-697`)

The loops of an iteration that partitions a range `lo .. hi`, each from its head to its exit, as
the Oracle's loops (`Oracle.lean`). The memory is `mm M L q B` for any memory `M` that meets `Base`:
only the rotation map `q` changes.

* `scanLo_run`, `scanHi_run`: the two inner loops (`blocksort.c:665-674`, `675-684`; blocks `bb85`
  to `bb117` and `bb118` to `bb148`);
* `part_run`: the loop around them (`blocksort.c:664-687`), up to `bb166`;
* `swap1_run`, `swap2_run`: the two `mvswap`s (`blocksort.c:696-697`; `bb188`, `bb190` and `bb216`,
  `bb218`).

The indices are signed: `unHi` can end at -1. Each lemma bounds the blocks it runs.
-/

namespace Bzip2.Bridge.Fn.mainQSort3

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort.QuickModel (scanLo scanHi)
open Bzip2.Bridge.Fn.mainGtU (toInt_ofNat32 toInt_ofInt32)
open Bzip2.Bridge.Fn.mainSimpleSort (Lay mm gep_p load_p store_p toInt_sext_int run_add_int
  run_sub_int slt_zero_int InWin)
open private swap from Bzip2.Oracle.Compress.MainSort

/-! ## `Int32` facts -/

theorem slt_int (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) : BitVec.slt (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = decide (x < y) := by
  rw [BitVec.slt, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1]

theorem zero_slt_int (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.slt (0 : BitVec 32) (BitVec.ofInt 32 x) = decide (0 < x) :=
  slt_int 0 x (by omega) (by omega) h0 h1

theorem eq_zero_int (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x == (0 : BitVec 32)) = decide (x = 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have : BitVec.ofInt 32 x ≠ (0 : BitVec 32) := fun e => by
      have := congrArg BitVec.toInt e
      rw [toInt_ofInt32 x h0 h1] at this
      exact h this
    rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.2 this

/-- `x++`. -/
theorem run_inc (x : Int) (M : Mem) (h0 : -2 ^ 31 ≤ x) (h1 : x + 1 < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (1 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (x + 1)), M) :=
  run_add_int x 1 M h0 (by omega) (by omega) (by omega) (by omega) h1

/-- `x--`. -/
theorem run_dec (x : Int) (M : Mem) (h0 : -2 ^ 31 ≤ x - 1) (h1 : x < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x))
        (Bits.ofBitVec (BitVec.ofInt 32 (-1)))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - 1)), M) :=
  run_add_int x (-1) M (by omega) h1 (by omega) (by omega) (by omega) (by omega)

/-- `((Int32)c) - med` for two bytes (`blocksort.c:667`). -/
theorem run_sub_key (x : UInt8) (med : Nat) (hm : med < 256) (M : Mem) :
    (sub true false (Bits.ofBitVec (x.toBitVec.setWidth 32))
        (Bits.ofBitVec (BitVec.ofNat 32 med))).run M =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((x.toNat : Int) - med)), M) := by
  have hx : x.toNat < 256 := x.toBitVec.isLt
  have e : x.toBitVec.setWidth 32 = BitVec.ofInt 32 (x.toNat : Int) := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  rw [e, ← BitVec.ofInt_natCast]
  exact run_sub_int _ _ M (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## The registers -/

/-- The values that live through an iteration: the call's pointers and `nblock` (`L`, `n`), the six
local arrays, `sp`, and the range `lo .. hi` with its depth `d`. -/
structure Regs where
  (L : Lay)
  (n : Nat)
  (i0 i1 i2 i3 i4 i5 : Ptr)
  (sp : Bits 32)
  (lo hi : Int)
  (d : Nat)

/-- The head of the first inner loop (`blocksort.c:665`). -/
def lab85 (R : Regs) (med : Nat) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb85 (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d) (BitVec.ofNat 32 med)
    (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- The head of the second inner loop (`blocksort.c:675`). -/
def lab118 (R : Regs) (med : Nat) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb118 (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi) (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d) (BitVec.ofNat 32 med)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo)

/-- The end of the second inner loop (`blocksort.c:685`). -/
def lab150 (R : Regs) (med : Nat) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb150 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d) (BitVec.ofNat 32 med)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- The end of the partition (`blocksort.c:691`). -/
def lab166 (R : Regs) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb166 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- The head of the first `mvswap` (`blocksort.c:574`, for `696`), with `c` exchanges left. -/
def lab188 (R : Regs) (unLo ltLo unHi gtHi a b c : Int) : Label :=
  .bb188 (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) (BitVec.ofInt 32 c)
    (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- Between the two `mvswap`s (`blocksort.c:697`). -/
def lab204 (R : Regs) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb204 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- The head of the second `mvswap` (`blocksort.c:574`, for `697`), with `c` exchanges left. -/
def lab216 (R : Regs) (unLo ltLo unHi gtHi a b c : Int) : Label :=
  .bb216 (BitVec.ofInt 32 a) (BitVec.ofInt 32 b) (BitVec.ofInt 32 c)
    (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

/-- After the two `mvswap`s (`blocksort.c:699`). -/
def lab232 (R : Regs) (unLo ltLo unHi gtHi : Int) : Label :=
  .bb232 (.mem R.L.kp R.L.op) (.mem R.L.kb R.L.ob)
    (.mem R.L.kq R.L.oq) (BitVec.ofNat 32 R.n) (.mem R.L.kd R.L.od) R.i0 R.i1 R.i2 R.i3 R.i4 R.i5
    R.sp (BitVec.ofInt 32 R.lo) (BitVec.ofInt 32 R.hi) (BitVec.ofNat 32 R.d)
    (BitVec.ofInt 32 ltLo) (BitVec.ofInt 32 unLo) (BitVec.ofInt 32 gtHi) (BitVec.ofInt 32 unHi)

section
variable {E : Env} {M : Mem} {R : Regs} {p : Array Nat} {block : ByteArray} {quadrant : Array Nat}
  {loSt hiSt : Nat} {budget B : Int} {q : Array Nat}

/-- The accesses of `n = ((Int32)block[ptr[j]+d]) - med` (`blocksort.c:667`). -/
theorem key_ops (h : Base E M R.L p block quadrant R.n budget) (hw : InWin p R.n loSt hiSt q)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (hd : R.d ≤ 15) (j : Int) (h0 : (loSt : Int) ≤ j)
    (h1 : j ≤ hiSt) :
    ((BitVec.ofInt 32 j).signExtend 64).toInt = j ∧
    (gep (.mem R.L.kp R.L.op) [j * 4]).run (mm M R.L q B) =
      .ok (.mem R.L.kp ((R.L.op + 4 * j.toNat : Nat) : Int), mm M R.L q B) ∧
    (load 32 (.mem R.L.kp ((R.L.op + 4 * j.toNat : Nat) : Int)) 4).run (mm M R.L q B) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 q[j.toNat]!), mm M R.L q B) ∧
    ((BitVec.ofNat 32 q[j.toNat]! + BitVec.ofNat 32 R.d).setWidth 64).toInt =
      ((q[j.toNat]! + R.d : Nat) : Int) ∧
    (gep (.mem R.L.kb R.L.ob) [((q[j.toNat]! + R.d : Nat) : Int)]).run (mm M R.L q B) =
      .ok (.mem R.L.kb ((R.L.ob + (q[j.toNat]! + R.d) : Nat) : Int), mm M R.L q B) ∧
    (load 8 (.mem R.L.kb ((R.L.ob + (q[j.toNat]! + R.d) : Nat) : Int)) 1).run (mm M R.L q B) =
      .ok (Bits.ofBitVec (block.get! (q[j.toNat]! + R.d)).toBitVec, mm M R.L q B) := by
  have hn := h.n_lt
  have hv := hw.lt j.toNat (by omega) (by omega)
  exact ⟨toInt_sext_int j (by omega) (by omega), gep_i h hw.size j (by omega) (by omega),
    load_p h hw.size j.toNat (by omega), idx_b _ _ (by omega), gep_b h _ (by omega),
    load_b h _ (by omega)⟩

/-- The accesses of `mswap(ptr[a], ptr[b])` (`blocksort.c:567-568`), in the order the lifted code
makes them, and the map they leave. -/
theorem swap_ops (h : Base E M R.L p block quadrant R.n budget) (hq : q.size = p.size)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (a b : Int) (ha0 : (loSt : Int) ≤ a)
    (ha1 : a ≤ hiSt) (hb0 : (loSt : Int) ≤ b) (hb1 : b ≤ hiSt) :
    ((BitVec.ofInt 32 a).signExtend 64).toInt = a ∧ ((BitVec.ofInt 32 b).signExtend 64).toInt = b ∧
    (gep (.mem R.L.kp R.L.op) [a * 4]).run (mm M R.L q B) =
      .ok (.mem R.L.kp ((R.L.op + 4 * a.toNat : Nat) : Int), mm M R.L q B) ∧
    (load 32 (.mem R.L.kp ((R.L.op + 4 * a.toNat : Nat) : Int)) 4).run (mm M R.L q B) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 q[a.toNat]!), mm M R.L q B) ∧
    (gep (.mem R.L.kp R.L.op) [b * 4]).run (mm M R.L q B) =
      .ok (.mem R.L.kp ((R.L.op + 4 * b.toNat : Nat) : Int), mm M R.L q B) ∧
    (load 32 (.mem R.L.kp ((R.L.op + 4 * b.toNat : Nat) : Int)) 4).run (mm M R.L q B) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 q[b.toNat]!), mm M R.L q B) ∧
    (store (Bits.ofBitVec (BitVec.ofNat 32 q[b.toNat]!))
        (.mem R.L.kp ((R.L.op + 4 * a.toNat : Nat) : Int)) 4).run (mm M R.L q B) =
      .ok ((), mm M R.L (q.set! a.toNat q[b.toNat]!) B) ∧
    (gep (.mem R.L.kp R.L.op) [b * 4]).run (mm M R.L (q.set! a.toNat q[b.toNat]!) B) =
      .ok (.mem R.L.kp ((R.L.op + 4 * b.toNat : Nat) : Int),
        mm M R.L (q.set! a.toNat q[b.toNat]!) B) ∧
    (store (Bits.ofBitVec (BitVec.ofNat 32 q[a.toNat]!))
        (.mem R.L.kp ((R.L.op + 4 * b.toNat : Nat) : Int)) 4).run
        (mm M R.L (q.set! a.toNat q[b.toNat]!) B) =
      .ok ((), mm M R.L (swap q a.toNat b.toNat) B) := by
  have hq' : (q.set! a.toNat q[b.toNat]!).size = p.size := by simpa using hq
  exact ⟨toInt_sext_int a (by omega) (by omega), toInt_sext_int b (by omega) (by omega),
    gep_i h hq a (by omega) (by omega), load_p h hq a.toNat (by omega),
    gep_i h hq b (by omega) (by omega), load_p h hq b.toNat (by omega),
    store_p h hq a.toNat (by omega) _, gep_i h hq' b (by omega) (by omega),
    store_p h hq' b.toNat (by omega) _⟩

/-! ## The scans -/

/-- **The first inner loop** (`blocksort.c:665-674`), from `bb85` to the head of the second. -/
theorem scanLo_run (h : Base E M R.L p block quadrant R.n budget)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (hd : R.d ≤ 15) (med : Nat) (hm : med < 256)
    (unHi gtHi : Int) (hu : unHi ≤ hiSt) (hu0 : -1 ≤ unHi) :
    ∀ (c : Nat) (q : Array Nat) (unLo ltLo : Int), (unHi + 1 - unLo).toNat = c →
      InWin p R.n loSt hiSt q → (loSt : Int) ≤ ltLo → ltLo ≤ unLo → unLo ≤ hiSt + 1 →
      ∃ (k : Nat) (r : _), r = scanLo q (keyAt block R.d) med unHi unLo ltLo ∧
        InWin p R.n loSt hiSt r.1 ∧
        ltLo ≤ r.2.2 ∧ r.2.2 ≤ r.2.1 ∧ unLo ≤ r.2.1 ∧ r.2.1 ≤ hiSt + 1 ∧
        (unLo ≤ unHi → r.2.1 ≤ unHi + 1) ∧ (k : Int) ≤ 4 * (r.2.1 - unLo) + 4 ∧
        ∀ fuel : Nat, (Step.run (step E) (fuel + k) (lab85 R med unLo ltLo unHi gtHi)).run
            (mm M R.L q B) =
          (Step.run (step E) fuel (lab118 R med r.2.1 r.2.2 unHi gtHi)).run (mm M R.L r.1 B) := by
  intro c
  induction c with
  | zero =>
    intro q unLo ltLo hc hw h0 h1 h2
    have c1 := slt_int unHi unLo (by omega) (by omega) (by omega) (by omega)
    rw [decide_eq_true (by omega)] at c1
    refine ⟨2, (q, unLo, ltLo), ?_, hw, le_refl _, h1, le_refl _, h2,
      fun h' => absurd h' (by omega), by dsimp only; omega, fun fuel => ?_⟩
    · rw [scanLo_eq, ite_pos (by omega)]
    · rw [show fuel + 2 = fuel + 1 + 1 by rfl]
      simp only [run_step_succ, lab85, lab118, step, bb85, bb117, run_bind, bits_simp,
        Bits.run_branch, c1, ↓reduceIte, run_pure]
  | succ c ih =>
    intro q unLo ltLo hc hw h0 h1 h2
    have c1 := slt_int unHi unLo (by omega) (by omega) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at c1
    obtain ⟨x1, g1, l1, x2, g2, l2⟩ := key_ops (B := B) h hw hhi h30 hd unLo (by omega) (by omega)
    have hk : keyAt block R.d q[unLo.toNat]! < 256 := (block.get! _).toBitVec.isLt
    have s1 := run_sub_key (block.get! (q[unLo.toNat]! + R.d)) med hm (mm M R.L q B)
    have c2 := eq_zero_int ((keyAt block R.d q[unLo.toNat]! : Int) - med) (by omega) (by omega)
    have c3 := zero_slt_int ((keyAt block R.d q[unLo.toNat]! : Int) - med) (by omega) (by omega)
    have a1 := fun q' => run_inc unLo (mm M R.L q' B) (by omega) (by omega)
    have p1 : ∀ M', (add false false (Bits.ofBitVec (BitVec.ofNat 32 q[unLo.toNat]!))
        (Bits.ofBitVec (BitVec.ofNat 32 R.d))).run M' = .ok (Bits.ofBitVec
          (BitVec.ofNat 32 q[unLo.toNat]! + BitVec.ofNat 32 R.d), M') :=
      fun _ => run_add (by simp) (by simp)
    rw [scanLo_eq, ite_neg (by omega)]
    by_cases hcm : keyAt block R.d q[unLo.toNat]! = med
    · -- `n == 0`: `mswap(ptr[unLo], ptr[ltLo]); ltLo++; unLo++; continue;`
      rw [ite_pos hcm]
      rw [decide_eq_true (by omega)] at c2
      obtain ⟨-, xb, -, -, gb, lb, st1, gb', st2⟩ := swap_ops (loSt := loSt) (B := B) h hw.size
        hhi h30 unLo ltLo (by omega) (by omega) (by omega) (by omega)
      have a2 := fun q' => run_inc ltLo (mm M R.L q' B) (by omega) (by omega)
      obtain ⟨k, r, hr, r1, r2, r3, r4, r5, r6, r7, hrun⟩ := ih (swap q unLo.toNat ltLo.toNat)
        (unLo + 1) (ltLo + 1) (by omega)
        (swap_win hw (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      refine ⟨k + 3, r, hr, r1, by omega, r3, by omega, r5, fun _ => ?_, by push_cast; omega,
        fun fuel => ?_⟩
      · by_cases h' : unLo + 1 ≤ unHi
        · exact r6 h'
        · rw [hr, scanLo_eq, ite_pos (by omega)]; dsimp only; omega
      rw [← hrun fuel, show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, lab85, step, bb85, bb88, bb99, run_bind, bits_simp,
        Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1,
        p1, x2, g2, l2, s1, c2, xb, gb, lb, st1, gb', st2, a1, a2]
    · rw [ite_neg hcm]
      rw [decide_eq_false (by omega)] at c2
      by_cases hgt : keyAt block R.d q[unLo.toNat]! > med
      · -- `n > 0`: `break`
        rw [decide_eq_true (by omega)] at c3
        rw [ite_pos hgt]
        refine ⟨4, (q, unLo, ltLo), rfl, hw, le_refl _, h1, le_refl _, h2, fun h' => by
          dsimp only; omega, by dsimp only; omega, fun fuel => ?_⟩
        rw [show fuel + 4 = fuel + 1 + 1 + 1 + 1 by rfl]
        simp only [run_step_succ, lab85, lab118, step, bb85, bb88, bb112, bb117, run_bind,
          bits_simp, Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index,
          x1, g1, l1, p1, x2, g2, l2, s1, c2, c3]
      · -- `n < 0`: `unLo++`
        rw [decide_eq_false (by omega)] at c3
        rw [ite_neg hgt]
        obtain ⟨k, r, hr, r1, r2, r3, r4, r5, r6, r7, hrun⟩ := ih q
          (unLo + 1) ltLo (by omega) hw h0 (by omega) (by omega)
        refine ⟨k + 4, r, hr, r1, by omega, r3, by omega, r5, fun _ => ?_, by push_cast; omega,
          fun fuel => ?_⟩
        · by_cases h' : unLo + 1 ≤ unHi
          · exact r6 h'
          · rw [hr, scanLo_eq, ite_pos (by omega)]; dsimp only; omega
        rw [← hrun fuel, show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
        simp only [run_step_succ, lab85, step, bb85, bb88, bb112, bb115, run_bind, bits_simp,
          Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1,
          l1, p1, x2, g2, l2, s1, c2, c3, a1]

/-- **The second inner loop** (`blocksort.c:675-684`), from `bb118` to `bb150`. -/
theorem scanHi_run (h : Base E M R.L p block quadrant R.n budget)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (hd : R.d ≤ 15) (med : Nat) (hm : med < 256)
    (unLo ltLo : Int) (hu : (loSt : Int) ≤ unLo) (hu0 : unLo ≤ hiSt + 1) :
    ∀ (c : Nat) (q : Array Nat) (unHi gtHi : Int), (unHi + 1 - unLo).toNat = c →
      InWin p R.n loSt hiSt q → (loSt : Int) - 1 ≤ unHi → unHi ≤ gtHi → gtHi ≤ hiSt →
      ∃ (k : Nat) (r : _), r = scanHi q (keyAt block R.d) med unLo unHi gtHi ∧
        InWin p R.n loSt hiSt r.1 ∧
        r.2.2 ≤ gtHi ∧ r.2.1 ≤ r.2.2 ∧ r.2.1 ≤ unHi ∧ (loSt : Int) - 1 ≤ r.2.1 ∧
        (unLo ≤ unHi → unLo ≤ r.2.1 + 1) ∧ (k : Int) ≤ 4 * (unHi - r.2.1) + 4 ∧
        ∀ fuel : Nat, (Step.run (step E) (fuel + k) (lab118 R med unLo ltLo unHi gtHi)).run
            (mm M R.L q B) =
          (Step.run (step E) fuel (lab150 R med unLo ltLo r.2.1 r.2.2)).run (mm M R.L r.1 B) := by
  intro c
  induction c with
  | zero =>
    intro q unHi gtHi hc hw h0 h1 h2
    have c1 := slt_int unHi unLo (by omega) (by omega) (by omega) (by omega)
    rw [decide_eq_true (by omega)] at c1
    refine ⟨1, (q, unHi, gtHi), ?_, hw, le_refl _, h1, le_refl _, h0,
      fun h' => absurd h' (by omega), by dsimp only; omega, fun fuel => ?_⟩
    · rw [scanHi_eq, ite_pos (by omega)]
    · simp only [run_step_succ, lab118, lab150, step, bb118, run_bind, bits_simp,
        Bits.run_branch, c1, ↓reduceIte, run_pure]
  | succ c ih =>
    intro q unHi gtHi hc hw h0 h1 h2
    have c1 := slt_int unHi unLo (by omega) (by omega) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at c1
    obtain ⟨x1, g1, l1, x2, g2, l2⟩ := key_ops (B := B) h hw hhi h30 hd unHi (by omega) (by omega)
    have hk : keyAt block R.d q[unHi.toNat]! < 256 := (block.get! _).toBitVec.isLt
    have s1 := run_sub_key (block.get! (q[unHi.toNat]! + R.d)) med hm (mm M R.L q B)
    have c2 := eq_zero_int ((keyAt block R.d q[unHi.toNat]! : Int) - med) (by omega) (by omega)
    have c3 := slt_zero_int ((keyAt block R.d q[unHi.toNat]! : Int) - med) (by omega) (by omega)
    have a1 := fun q' => run_dec unHi (mm M R.L q' B) (by omega) (by omega)
    have p1 : ∀ M', (add false false (Bits.ofBitVec (BitVec.ofNat 32 q[unHi.toNat]!))
        (Bits.ofBitVec (BitVec.ofNat 32 R.d))).run M' = .ok (Bits.ofBitVec
          (BitVec.ofNat 32 q[unHi.toNat]! + BitVec.ofNat 32 R.d), M') :=
      fun _ => run_add (by simp) (by simp)
    rw [scanHi_eq, ite_neg (by omega)]
    by_cases hcm : keyAt block R.d q[unHi.toNat]! = med
    · -- `n == 0`: `mswap(ptr[unHi], ptr[gtHi]); gtHi--; unHi--; continue;`
      rw [ite_pos hcm]
      rw [decide_eq_true (by omega)] at c2
      obtain ⟨-, xb, -, -, gb, lb, st1, gb', st2⟩ := swap_ops (loSt := loSt) (B := B) h hw.size
        hhi h30 unHi gtHi (by omega) (by omega) (by omega) (by omega)
      have a2 := fun q' => run_dec gtHi (mm M R.L q' B) (by omega) (by omega)
      obtain ⟨k, r, hr, r1, r2, r3, r4, r5, r6, r7, hrun⟩ := ih (swap q unHi.toNat gtHi.toNat)
        (unHi - 1) (gtHi - 1) (by omega)
        (swap_win hw (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      refine ⟨k + 3, r, hr, r1, by omega, r3, by omega, r5, fun _ => ?_, by push_cast; omega,
        fun fuel => ?_⟩
      · by_cases h' : unLo ≤ unHi - 1
        · exact r6 h'
        · rw [hr, scanHi_eq, ite_pos (by omega)]; dsimp only; omega
      rw [← hrun fuel, show fuel + (k + 3) = fuel + k + 1 + 1 + 1 by omega]
      simp only [run_step_succ, lab118, step, bb118, bb121, bb132, run_bind, bits_simp,
        Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1, l1,
        p1, x2, g2, l2, s1, c2, xb, gb, lb, st1, gb', st2, a1, a2]
    · rw [ite_neg hcm]
      rw [decide_eq_false (by omega)] at c2
      by_cases hgt : keyAt block R.d q[unHi.toNat]! < med
      · -- `n < 0`: `break`
        rw [decide_eq_true (by omega)] at c3
        rw [ite_pos hgt]
        refine ⟨3, (q, unHi, gtHi), rfl, hw, le_refl _, h1, le_refl _, h0, fun h' => by
          dsimp only; omega, by dsimp only; omega, fun fuel => ?_⟩
        rw [show fuel + 3 = fuel + 1 + 1 + 1 by rfl]
        simp only [run_step_succ, lab118, lab150, step, bb118, bb121, bb145, run_bind,
          bits_simp, Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index,
          x1, g1, l1, p1, x2, g2, l2, s1, c2, c3]
      · -- `n > 0`: `unHi--`
        rw [decide_eq_false (by omega)] at c3
        rw [ite_neg hgt]
        obtain ⟨k, r, hr, r1, r2, r3, r4, r5, r6, r7, hrun⟩ := ih q
          (unHi - 1) gtHi (by omega) hw (by omega) (by omega) h2
        refine ⟨k + 4, r, hr, r1, by omega, r3, by omega, r5, fun _ => ?_, by push_cast; omega,
          fun fuel => ?_⟩
        · by_cases h' : unLo ≤ unHi - 1
          · exact r6 h'
          · rw [hr, scanHi_eq, ite_pos (by omega)]; dsimp only; omega
        rw [← hrun fuel, show fuel + (k + 4) = fuel + k + 1 + 1 + 1 + 1 by omega]
        simp only [run_step_succ, lab118, step, bb118, bb121, bb145, bb148, run_bind, bits_simp,
          Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, x1, g1,
          l1, p1, x2, g2, l2, s1, c2, c3, a1]

/-! ## The partition -/

/-- **The partition** (`blocksort.c:664-687`), from the head of the first scan to `bb166`: the
Oracle's loop. -/
theorem part_run (h : Base E M R.L p block quadrant R.n budget)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (hd : R.d ≤ 15) (med : Nat) (hm : med < 256) :
    ∀ (c : Nat) (q : Array Nat) (unLo ltLo unHi gtHi : Int), (unHi + 1 - unLo).toNat = c →
      InWin p R.n loSt hiSt q → (loSt : Int) ≤ ltLo → ltLo ≤ unLo → unLo ≤ hiSt + 1 →
      (loSt : Int) - 1 ≤ unHi → unHi ≤ gtHi → gtHi ≤ hiSt →
      ∃ k r, r = partFrom (keyAt block R.d) med (q, unLo, ltLo, unHi, gtHi) ∧ k ≤ 12 * c + 12 ∧
        ∀ fuel : Nat, (Step.run (step E) (fuel + k) (lab85 R med unLo ltLo unHi gtHi)).run
            (mm M R.L q B) =
          (Step.run (step E) fuel (lab166 R r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2)).run
            (mm M R.L r.1 B) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro q unLo ltLo unHi gtHi hc hw h1 h2 h3 h4 h5 h6
    obtain ⟨k1, r1, e1, w1, i1, i2, i3, i4, i5, i6, run1⟩ := scanLo_run (B := B) h hhi h30 hd med hm
      unHi gtHi (by omega) (by omega) _ q unLo ltLo rfl hw h1 h2 h3
    obtain ⟨k2, r2, e2, w2, j1, j2, j3, j4, j5, j6, run2⟩ := scanHi_run (B := B) h hhi h30 hd med hm
      r1.2.1 r1.2.2 (by omega) i4 _ r1.1 unHi gtHi rfl w1 h4 h5 h6
    have c1 := slt_int r2.2.1 r1.2.1 (by omega) (by omega) (by omega) (by omega)
    -- the scans together pass at most the places between `unLo` and `unHi`, once each
    have hsum : (r1.2.1 - unLo) + (unHi - r2.2.1) ≤ c := by
      by_cases a : unLo ≤ unHi
      · have := i5 a
        by_cases b : r1.2.1 ≤ unHi
        · have := j5 b; omega
        · have e : r2 = (r1.1, unHi, gtHi) := by rw [e2, scanHi_eq, ite_pos (by omega)]
          rw [e]; dsimp only; omega
      · have e : r1 = (q, unLo, ltLo) := by rw [e1, scanLo_eq, ite_pos (by omega)]
        have e' : r2 = (r1.1, unHi, gtHi) := by
          rw [e2, scanHi_eq, ite_pos (by rw [e]; dsimp only; omega)]
        rw [e', e]; dsimp only; omega
    rw [partFrom_eq]
    dsimp only
    rw [← e1, ← e2]
    by_cases hx : r1.2.1 > r2.2.1
    · rw [decide_eq_true (by omega)] at c1
      rw [ite_pos hx]
      refine ⟨1 + k2 + k1, _, rfl, by omega, fun fuel => ?_⟩
      rw [show fuel + (1 + k2 + k1) = fuel + 1 + k2 + k1 by omega, run1, run2]
      simp only [run_step_succ, lab150, lab166, step, bb150, run_bind, bits_simp,
        Bits.run_branch, c1, ↓reduceIte, run_pure]
    · rw [decide_eq_false (by omega)] at c1
      rw [ite_neg hx]
      obtain ⟨xa, xb, ga, la, gb, lb, st1, gb', st2⟩ := swap_ops (loSt := loSt) (B := B) h w2.size
        hhi h30 r1.2.1 r2.2.1 (by omega) (by omega) (by omega) (by omega)
      have a1 := fun q' => run_inc r1.2.1 (mm M R.L q' B) (by omega) (by omega)
      have a2 := fun q' => run_dec r2.2.1 (mm M R.L q' B) (by omega) (by omega)
      obtain ⟨k, r, hr, hk, hrun⟩ := ih (r2.2.1 - 1 + 1 - (r1.2.1 + 1)).toNat (by omega)
        (swap r2.1 r1.2.1.toNat r2.2.1.toNat) (r1.2.1 + 1) r1.2.2 (r2.2.1 - 1) r2.2.2 rfl
        (swap_win w2 (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      refine ⟨k + 3 + k2 + k1, r, hr, by omega, fun fuel => ?_⟩
      rw [show fuel + (k + 3 + k2 + k1) = fuel + k + 1 + 1 + 1 + k2 + k1 by omega, run1, run2,
        ← hrun fuel]
      simp only [run_step_succ, lab150, lab85, step, bb150, bb153, bb84, run_bind, bits_simp,
        Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, Bits.run_index, xa, xb, ga,
        la, gb, lb, st1, gb', st2, a1, a2]

/-! ## The block swaps -/

/-- **The first `mvswap`** (`blocksort.c:696`), from its `j`-th exchange on, to `bb204`. -/
theorem swap1_run (h : Base E M R.L p block quadrant R.n budget)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (unLo ltLo unHi gtHi a b : Int) :
    ∀ (c j : Nat) (q : Array Nat), InWin p R.n loSt hiSt q → (loSt : Int) ≤ a + j →
      a + j + c ≤ hiSt + 1 → (loSt : Int) ≤ b + j → b + j + c ≤ hiSt + 1 →
      ∀ fuel : Nat, (Step.run (step E) (fuel + (2 * c + 1))
          (lab188 R unLo ltLo unHi gtHi (a + j) (b + j) c)).run (mm M R.L q B) =
        (Step.run (step E) fuel (lab204 R unLo ltLo unHi gtHi)).run
          (mm M R.L (swapFrom a b c j q) B) := by
  intro c
  induction c with
  | zero =>
    intro j q hw h1 h2 h3 h4 fuel
    have c1 := zero_slt_int ((0 : Nat) : Int) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at c1
    simp only [run_step_succ, Nat.mul_zero, Nat.zero_add, lab188, lab204, step, bb188, run_bind,
      bits_simp, Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, swapFrom]
  | succ c ih =>
    intro j q hw h1 h2 h3 h4 fuel
    have c1 := zero_slt_int ((c + 1 : Nat) : Int) (by omega) (by omega)
    rw [decide_eq_true (by omega)] at c1
    obtain ⟨xa, xb, ga, la, gb, lb, st1, gb', st2⟩ := swap_ops (loSt := loSt) (B := B) h hw.size
      hhi h30 (a + j) (b + j) (by omega) (by omega) (by omega) (by omega)
    have a1 := fun q' => run_inc (a + j) (mm M R.L q' B) (by omega) (by omega)
    have a2 := fun q' => run_inc (b + j) (mm M R.L q' B) (by omega) (by omega)
    have a3 := fun q' => run_dec ((c + 1 : Nat) : Int) (mm M R.L q' B) (by omega) (by omega)
    have hrun := ih (j + 1) (swap q (a + j).toNat (b + j).toNat)
      (swap_win hw (by omega) (by omega) (by omega) (by omega)) (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) fuel
    rw [swapFrom, ← hrun, show fuel + (2 * (c + 1) + 1) = fuel + (2 * c + 1) + 1 + 1 by omega,
      show a + ((j + 1 : Nat) : Int) = a + j + 1 by push_cast; omega,
      show b + ((j + 1 : Nat) : Int) = b + j + 1 by push_cast; omega]
    simp only [run_step_succ (n := fuel + (2 * c + 1) + 1), run_step_succ (n := fuel + (2 * c + 1)),
      lab188, step, bb188, bb190, run_bind, bits_simp, Bits.run_branch, c1, ↓reduceIte, run_pure,
      Bits.run_index, xa, xb, ga, la, gb, lb, st1, gb', st2, a1, a2, a3]
    rw [show ((c + 1 : Nat) : Int) - 1 = c by push_cast; omega]

/-- **The second `mvswap`** (`blocksort.c:697`), from its `j`-th exchange on, to `bb232`. -/
theorem swap2_run (h : Base E M R.L p block quadrant R.n budget)
    (hhi : hiSt < p.size) (h30 : hiSt < 2 ^ 30) (unLo ltLo unHi gtHi a b : Int) :
    ∀ (c j : Nat) (q : Array Nat), InWin p R.n loSt hiSt q → (loSt : Int) ≤ a + j →
      a + j + c ≤ hiSt + 1 → (loSt : Int) ≤ b + j → b + j + c ≤ hiSt + 1 →
      ∀ fuel : Nat, (Step.run (step E) (fuel + (2 * c + 1))
          (lab216 R unLo ltLo unHi gtHi (a + j) (b + j) c)).run (mm M R.L q B) =
        (Step.run (step E) fuel (lab232 R unLo ltLo unHi gtHi)).run
          (mm M R.L (swapFrom a b c j q) B) := by
  intro c
  induction c with
  | zero =>
    intro j q hw h1 h2 h3 h4 fuel
    have c1 := zero_slt_int ((0 : Nat) : Int) (by omega) (by omega)
    rw [decide_eq_false (by omega)] at c1
    simp only [run_step_succ, Nat.mul_zero, Nat.zero_add, lab216, lab232, step, bb216, run_bind,
      bits_simp, Bits.run_branch, c1, Bool.false_eq_true, ↓reduceIte, run_pure, swapFrom]
  | succ c ih =>
    intro j q hw h1 h2 h3 h4 fuel
    have c1 := zero_slt_int ((c + 1 : Nat) : Int) (by omega) (by omega)
    rw [decide_eq_true (by omega)] at c1
    obtain ⟨xa, xb, ga, la, gb, lb, st1, gb', st2⟩ := swap_ops (loSt := loSt) (B := B) h hw.size
      hhi h30 (a + j) (b + j) (by omega) (by omega) (by omega) (by omega)
    have a1 := fun q' => run_inc (a + j) (mm M R.L q' B) (by omega) (by omega)
    have a2 := fun q' => run_inc (b + j) (mm M R.L q' B) (by omega) (by omega)
    have a3 := fun q' => run_dec ((c + 1 : Nat) : Int) (mm M R.L q' B) (by omega) (by omega)
    have hrun := ih (j + 1) (swap q (a + j).toNat (b + j).toNat)
      (swap_win hw (by omega) (by omega) (by omega) (by omega)) (by push_cast; omega)
      (by push_cast; omega) (by push_cast; omega) (by push_cast; omega) fuel
    rw [swapFrom, ← hrun, show fuel + (2 * (c + 1) + 1) = fuel + (2 * c + 1) + 1 + 1 by omega,
      show a + ((j + 1 : Nat) : Int) = a + j + 1 by push_cast; omega,
      show b + ((j + 1 : Nat) : Int) = b + j + 1 by push_cast; omega]
    simp only [run_step_succ (n := fuel + (2 * c + 1) + 1), run_step_succ (n := fuel + (2 * c + 1)),
      lab216, step, bb216, bb218, run_bind, bits_simp, Bits.run_branch, c1, ↓reduceIte, run_pure,
      Bits.run_index, xa, xb, ga, la, gb, lb, st1, gb', st2, a1, a2, a3]
    rw [show ((c + 1 : Nat) : Int) - 1 = c by push_cast; omega]

end

end Bzip2.Bridge.Fn.mainQSort3
