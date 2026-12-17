import BZ2_hbAssignCodes.RoundZero.Ops
import BZ2_hbAssignCodes.RoundZero.Folds
import BZ2_hbAssignCodes.RoundZero.OracleLoops

namespace Bzip2LeanMLIR.HbAssignCodes

open LeanMLIR

/-- `s` is `s0` except in the code block `cb`, which holds the codes `c` in its first `a` 32-bit
words and `C`'s bits from word `a` on. -/
structure Inv (s0 s : GlobalState) (cb : BlockId) (ncb : Nat) (C : BitVec (8 * ncb)) (a : Nat)
    (c : Array Nat) : Prop where
  alloc : s.alloc = s0.alloc
  other : ∀ id, id ≠ cb → s.mem.mem[id]? = s0.mem.mem[id]?
  code : ∃ B : BitVec (8 * ncb), s.mem.mem[cb]? = some (.live ⟨ncb, B⟩) ∧
    (∀ i < a, B.extractLsb' (32 * i) 32 = BitVec.ofNat 32 c[i]!) ∧
    (∀ k, 32 * a ≤ k → B.getLsbD k = C.getLsbD k)

theorem getElem!_set!_self (c : Array Nat) (j v : Nat) (hj : j < c.size) : (c.set! j v)[j]! = v := by
  simp [Array.set!, hj]

theorem getElem!_set!_ne (c : Array Nat) (i j v : Nat) (h : i ≠ j) : (c.set! j v)[i]! = c[i]! := by
  simp only [Array.set!, getElem!_def, Array.getElem?_setIfInBounds_ne h.symm]

theorem Inv.store {s0 s : GlobalState} {cb : BlockId} {ncb : Nat} {C : BitVec (8 * ncb)} {a : Nat}
    {c : Array Nat} (hI : Inv s0 s cb ncb C a c) (hac : a ≤ c.size) (ha : 4 * a ≤ ncb) (j v : Nat)
    (hj : j < a) (B : BitVec (8 * ncb)) (hB : s.mem.mem[cb]? = some (.live ⟨ncb, B⟩)) :
    Inv s0 { s with mem := { mem := (s.mem.mem.insert cb
        (.live ⟨ncb, storeBits B (32 * j) (BitVec.ofNat 32 v)⟩)) } } cb ncb C a (c.set! j v) := by
  obtain ⟨B', hB', hw, hh⟩ := hI.code
  rw [hB] at hB'
  cases hB'
  refine ⟨hI.alloc, fun id hid => ?_, ⟨storeBits B (32 * j) (BitVec.ofNat 32 v), by simp, fun i hi => ?_, fun k hk => ?_⟩⟩
  · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, hid.symm, if_false]
    exact hI.other id hid
  · by_cases hij : i = j
    · subst hij
      rw [extract_storeBits_same _ _ _ (by omega), getElem!_set!_self _ _ _ (by omega)]
    · rw [extract_storeBits_other _ _ _ _ (by omega), getElem!_set!_ne _ _ _ _ hij]
      exact hw i hi
  · rw [getLsbD_storeBits_of_ge _ _ _ _ (by omega)]
    exact hh k hk

theorem run_getOrUB_value {α : Type} (x : α) (s : GlobalState) :
    (PoisonOr.getOrUB (.value x) : EffectM α).run s = .value (x, s) := rfl

theorem zext_byte_eq (x n : Nat) (hx : x < 256) (hn : n < 2 ^ 31) :
    (BitVec.zeroExtend 32 (BitVec.ofNat 8 x) == BitVec.ofNat 32 n) = (x == n) := by
  by_cases e : x = n
  · subst e
    simp only [BEq.rfl, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  · have : BitVec.zeroExtend 32 (BitVec.ofNat 8 x) ≠ BitVec.ofNat 32 n := by
      intro h'; have := congrArg BitVec.toNat h'; simp at this; omega
    simp [this, e]

theorem add_one_nsw (v : Nat) (h : v + 1 < 2 ^ 31) :
    (do
      let x' ← (PoisonOr.value (BitVec.ofNat 32 v) : LLVM.IntW 32)
      if x'.saddOverflow (BitVec.ofInt 32 1) = true then PoisonOr.poison
      else PoisonOr.value (x' + BitVec.ofInt 32 1) : LLVM.IntW 32) =
      PoisonOr.value (BitVec.ofNat 32 (v + 1)) := by
  have h1 : BitVec.ofInt 32 1 = BitVec.ofNat 32 1 := by decide
  have hov : (BitVec.ofNat 32 v).saddOverflow (BitVec.ofNat 32 1) = false := by
    rw [BitVec.saddOverflow]
    have hv : (BitVec.ofNat 32 v).toInt = v := by
      rw [BitVec.toInt_eq_toNat_cond]; simp; rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
    have h1' : (BitVec.ofNat 32 1).toInt = 1 := by decide
    rw [hv, h1']; simp; omega
  simp only [PoisonOr.value_bind, h1, hov, Bool.false_eq_true, if_false]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- One iteration of the inner loop is one `assignStep` of the Oracle. -/
theorem innerS_run {s0 s : GlobalState} {cb lb : BlockId} {ncb nlb : Nat} {C : BitVec (8 * ncb)}
    {Lb : BitVec (8 * nlb)} {a : Nat} {c L : Array Nat}
    (hI : Inv s0 s cb ncb C a c) (hlb : s0.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩)) (hne : lb ≠ cb)
    (hL : ∀ i < a, Lb.extractLsb' (8 * i) 8 = BitVec.ofNat 8 L[i]!) (hL256 : ∀ i < a, L[i]! < 256)
    (hac : a ≤ c.size) (haL : a ≤ nlb) (hac4 : 4 * a ≤ ncb) (ha31 : a < 2 ^ 31)
    (j n v : Nat) (hj : j < a) (hn : n < 2 ^ 31) (hv : v + 1 < 2 ^ 31) :
    ∃ s', (innerS j (.value ⟨cb, 0⟩) (.value ⟨lb, 0⟩) (.value (BitVec.ofNat 32 n))
        (.value (BitVec.ofNat 32 v))).run s =
      .value (.value ⟨cb, 0⟩ ::ₕ .value ⟨lb, 0⟩ ::ₕ .value (BitVec.ofNat 32 n) ::ₕ
        .value (BitVec.ofNat 32 (assignStep L n (c, v) j).2) ::ₕ .nil, s') ∧
      Inv s0 s' cb ncb C a (assignStep L n (c, v) j).1 := by
  obtain ⟨B, hB, -, -⟩ := hI.code
  have hls : s.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩) := by rw [hI.other lb hne]; exact hlb
  unfold innerS
  simp only [EffectM.run_bind]
  rw [run_load_idx hls j (by omega) (by omega)]
  simp only [PoisonOr.value_bind, hL j hj, run_getOrUB_value, zext_byte_eq _ _ (hL256 j hj) hn]
  unfold assignStep
  by_cases hLj : L[j]! = n
  · have hb : (L[j]! == n) = true := by simp [hLj]
    rw [hb, if_pos (by decide), if_pos rfl]
    unfold thenS
    simp only [EffectM.run_bind]
    rw [run_store_idx hB j v (by omega) (by omega)]
    simp only [PoisonOr.value_bind, EffectM.run_pure, add_one_nsw v hv]
    exact ⟨_, rfl, hI.store hac hac4 j v hj B hB⟩
  · have hb : (L[j]! == n) = false := by simp [hLj]
    rw [hb, if_neg (by decide), if_neg (by simp)]
    simp only [EffectM.run_bind, EffectM.run_pure, PoisonOr.value_bind]
    exact ⟨_, rfl, hI⟩

theorem innerF_eq (i : Int) (code len : SLLVM.Ptr) (n v : LLVM.IntW 32) :
    innerF i (code ::ₕ len ::ₕ n ::ₕ v ::ₕ .nil) = innerS i code len n v :=
  innerBody_denote i code len n v

theorem assignStep_size (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).1.size = b.1.size := by
  unfold assignStep; split <;> simp

theorem assignStep_vec (L : Array Nat) (n : Nat) (b : Array Nat × Nat) (j : Nat) :
    (assignStep L n b j).2 ≤ b.2 + 1 := by
  unfold assignStep; split <;> simp

/-- The inner loop, `r` iterations from symbol `j`, is `innerFold`. -/
theorem inner_loop {s0 : GlobalState} {cb lb : BlockId} {ncb nlb : Nat} {C : BitVec (8 * ncb)}
    {Lb : BitVec (8 * nlb)} {a : Nat} {L : Array Nat}
    (hlb : s0.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩)) (hne : lb ≠ cb)
    (hL : ∀ i < a, Lb.extractLsb' (8 * i) 8 = BitVec.ofNat 8 L[i]!) (hL256 : ∀ i < a, L[i]! < 256)
    (haL : a ≤ nlb) (hac4 : 4 * a ≤ ncb) (ha31 : a < 2 ^ 31) (n : Nat) (hn : n < 2 ^ 31) :
    ∀ r j (c : Array Nat) (v : Nat) (s : GlobalState), Inv s0 s cb ncb C a c → j + r ≤ a →
      a ≤ c.size → v + r < 2 ^ 31 →
      ∃ s', (loopM innerF (j : Int) r (.value ⟨cb, 0⟩ ::ₕ .value ⟨lb, 0⟩ ::ₕ
          .value (BitVec.ofNat 32 n) ::ₕ .value (BitVec.ofNat 32 v) ::ₕ .nil)).run s =
        .value (.value ⟨cb, 0⟩ ::ₕ .value ⟨lb, 0⟩ ::ₕ .value (BitVec.ofNat 32 n) ::ₕ
          .value (BitVec.ofNat 32 (innerFold L n j r (c, v)).2) ::ₕ .nil, s') ∧
        Inv s0 s' cb ncb C a (innerFold L n j r (c, v)).1 := by
  intro r
  induction r with
  | zero =>
    intro j c v s hI _ _ _
    exact ⟨s, rfl, hI⟩
  | succ r ih =>
    intro j c v s hI hj hac hv
    rw [loopM_succ, EffectM.run_bind, innerF_eq]
    obtain ⟨s1, h1, hI1⟩ := innerS_run hI hlb hne hL hL256 hac haL hac4 ha31 j n v (by omega) hn
      (by omega)
    rw [h1, PoisonOr.value_bind]
    have hsz := assignStep_size L n (c, v) j
    have hv1 := assignStep_vec L n (c, v) j
    obtain ⟨s2, h2, hI2⟩ := ih (j + 1) (assignStep L n (c, v) j).1 (assignStep L n (c, v) j).2 s1
      hI1 (by omega) (by simp only at hsz; omega) (by simp only at hv1; omega)
    refine ⟨s2, ?_, ?_⟩
    · have hc : ((j : Int) + 1) = ((j + 1 : Nat) : Int) := by push_cast; rfl
      simp only [hc]
      rw [h2, innerFold_succ]
    · rw [innerFold_succ]; exact hI2

theorem shl_one (w : Nat) :
    (do
      let x' ← (PoisonOr.value (BitVec.ofNat 32 w) : LLVM.IntW 32)
      if BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32) then PoisonOr.poison
      else PoisonOr.value (x' <<< BitVec.ofInt 32 1) : LLVM.IntW 32) =
      PoisonOr.value (BitVec.ofNat 32 (w <<< 1)) := by
  have h1 : ¬ (BitVec.ofInt 32 1 ≥ ((32 : Nat) : BitVec 32)) := by decide
  simp only [PoisonOr.value_bind, h1, if_false]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem outerF_eq (i : Int) (code len : SLLVM.Ptr) (nIn : Nat) (v : LLVM.IntW 32) :
    outerF i (code ::ₕ len ::ₕ nIn ::ₕ v ::ₕ .nil) = outerS i code len nIn v :=
  outerBody_denote i code len nIn v

/-- The outer loop, `t` lengths from `n`, is `outerFold`. The bound on `vec` is PR #62's. -/
theorem outer_loop {s0 : GlobalState} {cb lb : BlockId} {ncb nlb : Nat} {C : BitVec (8 * ncb)}
    {Lb : BitVec (8 * nlb)} {a : Nat} {L : Array Nat}
    (hlb : s0.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩)) (hne : lb ≠ cb)
    (hL : ∀ i < a, Lb.extractLsb' (8 * i) 8 = BitVec.ofNat 8 L[i]!) (hL256 : ∀ i < a, L[i]! < 256)
    (haL : a ≤ nlb) (hac4 : 4 * a ≤ ncb) (ha : a ≤ 258) (mx : Nat) (hmx : mx ≤ 20) :
    ∀ t n (c : Array Nat) (v : Nat) (s : GlobalState), Inv s0 s cb ncb C a c → n + t = mx + 1 →
      a ≤ c.size → (v + 2 * a) * 2 ^ t ≤ a * 2 ^ 22 →
      ∃ s' r, (loopM outerF (n : Int) t (.value ⟨cb, 0⟩ ::ₕ .value ⟨lb, 0⟩ ::ₕ
          a ::ₕ .value (BitVec.ofNat 32 v) ::ₕ .nil)).run s = .value (r, s') ∧
        Inv s0 s' cb ncb C a (outerFold L a n t (c, v)).1 := by
  have h22 : a * 2 ^ 22 < 2 ^ 31 := by
    have : a * 2 ^ 22 ≤ 258 * 2 ^ 22 := Nat.mul_le_mul_right _ ha
    omega
  intro t
  induction t with
  | zero =>
    intro n c v s hI _ _ _
    exact ⟨s, _, rfl, hI⟩
  | succ t ih =>
    intro n c v s hI hn hac hb
    have hvb : v + 2 * a ≤ a * 2 ^ 22 :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hb
    rw [loopM_succ, EffectM.run_bind, outerF_eq]
    unfold outerS
    rw [EffectM.run_bind, ofInt_natCast32, show (0 : Int) = ((0 : Nat) : Int) from rfl]
    obtain ⟨s1, h1, hI1⟩ := inner_loop hlb hne hL hL256 haL hac4 (by omega) n (by omega) a 0 c v s
      hI (by omega) hac (by omega)
    rw [h1, PoisonOr.value_bind, EffectM.run_pure, PoisonOr.value_bind]
    simp only [HVector.getN, HVector.get, shl_one]
    have hv1 := innerFold_vec L n a 0 (c, v)
    have hs1 := innerFold_size L n a 0 (c, v)
    obtain ⟨s2, r2, h2, hI2⟩ := ih (n + 1) (innerFold L n 0 a (c, v)).1
      ((innerFold L n 0 a (c, v)).2 <<< 1) s1 hI1 (by omega) (by simp only at hs1; omega) (by
        rw [Nat.shiftLeft_eq, pow_one, pow_succ] at *
        simp only at hv1
        nlinarith [Nat.two_pow_pos t])
    refine ⟨s2, r2, ?_, ?_⟩
    · have hc : ((n : Int) + 1) = ((n + 1 : Nat) : Int) := by push_cast; rfl
      simp only [hc]
      exact h2
    · rw [outerFold_succ]; exact hI2

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega


/-- **`BZ2_hbAssignCodes`, as a Lean-MLIR program, computes the Oracle's loops.**

Run from a memory `s0` with `code` and `length` at the start of distinct blocks `cb` and `lb`,
`alphaSize ≤ 258` (at most the `length` block's bytes and a quarter of the `code` block's),
`minLen ≤ maxLen ≤ 20`, and the `length` bytes `L`, Lean-MLIR's semantics of the program has no
undefined behaviour (the run is not `poison`) and ends in a memory `s'` that differs from `s0`
only in block `cb`, whose first `alphaSize` words are the codes of the Oracle's loops
(`outerFold`, `assignCodes`'s loops) run from its starting words `c`, and whose other bits are
unchanged. The hypotheses are PR #62's `hbAssignCodes_refines`'s, in SLLVM's memory model. -/
theorem hbAssignCodes_refines {s0 : GlobalState} {cb lb : BlockId} {ncb nlb : Nat}
    {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)}
    (hc : s0.mem.mem[cb]? = some (.live ⟨ncb, C⟩)) (hl : s0.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩))
    (hne : lb ≠ cb) (L c : Array Nat) (a mn mx : Nat) (ha : a ≤ 258) (hmn : mn ≤ mx)
    (hmx : mx ≤ 20) (hL256 : ∀ i < a, L[i]! < 256)
    (hL : ∀ i < a, Lb.extractLsb' (8 * i) 8 = BitVec.ofNat 8 L[i]!) (haL : a ≤ nlb)
    (hac4 : 4 * a ≤ ncb) (hac : a ≤ c.size)
    (hC : ∀ i < a, C.extractLsb' (32 * i) 32 = BitVec.ofNat 32 c[i]!) :
    ∃ s', (hbAssignCodes.denote (Ctxt.Valuation.ofHVector
        ((PoisonOr.value ⟨cb, 0⟩ : SLLVM.Ptr) ::ₕ (PoisonOr.value ⟨lb, 0⟩ : SLLVM.Ptr) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 mn) : LLVM.IntW 32) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 mx) : LLVM.IntW 32) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32) ::ₕ .nil))).run s0 =
        .value (.nil, s') ∧
      s'.alloc = s0.alloc ∧ (∀ id, id ≠ cb → s'.mem.mem[id]? = s0.mem.mem[id]?) ∧
      ∃ B : BitVec (8 * ncb), s'.mem.mem[cb]? = some (.live ⟨ncb, B⟩) ∧
        (∀ i < a, B.extractLsb' (32 * i) 32 =
          BitVec.ofNat 32 (outerFold L a mn (mx + 1 - mn) (c, 0)).1[i]!) ∧
        (∀ k, 32 * a ≤ k → B.getLsbD k = C.getLsbD k) := by
  rw [hbAssignCodes_denote]
  unfold mainS
  simp only [EffectM.run_bind, run_getOrUB_value, PoisonOr.value_bind]
  -- Lean 4.36: with these three in the `simp only`, the kernel hits deep recursion checking the proof.
  rw [toInt_ofNat32 mn (by omega), toInt_ofNat32 mx (by omega), toInt_ofNat32 a (by omega)]
  have ht : ((mx : Int) + 1 - (mn : Int)).toNat = mx + 1 - mn := by omega
  have ha0 : ((a : Int) - 0).toNat = a := by omega
  have h0 : BitVec.ofInt 32 0 = BitVec.ofNat 32 0 := by simp
  rw [ht, ha0, h0]
  have hI0 : Inv s0 s0 cb ncb C a c := ⟨rfl, fun _ _ => rfl, ⟨C, hc, hC, fun _ _ => rfl⟩⟩
  obtain ⟨s', r, h, hI⟩ := outer_loop hl hne hL hL256 haL hac4 ha mx hmx (mx + 1 - mn) mn c 0 s0
    hI0 (by omega) hac (by
      have : 2 ^ (mx + 1 - mn) ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith)
  rw [h, PoisonOr.value_bind, EffectM.run_pure]
  obtain ⟨B, hB, hw, hh⟩ := hI.code
  exact ⟨s', rfl, hI.alloc, hI.other, B, hB, hw, hh⟩

/-- **The codes are the Oracle's `assignCodes`.** As `hbAssignCodes_refines`, when moreover every
one of the `alphaSize` lengths lies in `[minLen, maxLen]` (which `BZ2_hbMakeCodeLengths` and the
decoder's checks guarantee): word `i < alphaSize` of the code block is
`assignCodes (L.extract 0 a) mn mx` at `i`. -/
theorem hbAssignCodes_assignCodes {s0 : GlobalState} {cb lb : BlockId} {ncb nlb : Nat}
    {C : BitVec (8 * ncb)} {Lb : BitVec (8 * nlb)}
    (hc : s0.mem.mem[cb]? = some (.live ⟨ncb, C⟩)) (hl : s0.mem.mem[lb]? = some (.live ⟨nlb, Lb⟩))
    (hne : lb ≠ cb) (L c : Array Nat) (a mn mx : Nat) (ha : a ≤ 258) (hmn : mn ≤ mx)
    (hmx : mx ≤ 20) (hL256 : ∀ i < a, L[i]! < 256)
    (hL : ∀ i < a, Lb.extractLsb' (8 * i) 8 = BitVec.ofNat 8 L[i]!) (haL : a ≤ nlb)
    (hac4 : 4 * a ≤ ncb) (hac : a ≤ c.size) (haLs : a ≤ L.size)
    (hrange : ∀ i < a, mn ≤ L[i]! ∧ L[i]! ≤ mx)
    (hC : ∀ i < a, C.extractLsb' (32 * i) 32 = BitVec.ofNat 32 c[i]!) :
    ∃ s', (hbAssignCodes.denote (Ctxt.Valuation.ofHVector
        ((PoisonOr.value ⟨cb, 0⟩ : SLLVM.Ptr) ::ₕ (PoisonOr.value ⟨lb, 0⟩ : SLLVM.Ptr) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 mn) : LLVM.IntW 32) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 mx) : LLVM.IntW 32) ::ₕ
        (PoisonOr.value (BitVec.ofNat 32 a) : LLVM.IntW 32) ::ₕ .nil))).run s0 =
        .value (.nil, s') ∧
      s'.alloc = s0.alloc ∧ (∀ id, id ≠ cb → s'.mem.mem[id]? = s0.mem.mem[id]?) ∧
      ∃ B : BitVec (8 * ncb), s'.mem.mem[cb]? = some (.live ⟨ncb, B⟩) ∧
        (∀ i < a, B.extractLsb' (32 * i) 32 =
          BitVec.ofNat 32 (Bzip2.Oracle.Compress.Huffman.assignCodes (L.extract 0 a) mn mx)[i]!) ∧
        (∀ k, 32 * a ≤ k → B.getLsbD k = C.getLsbD k) := by
  obtain ⟨s', h, h1, h2, B, hB, hw, hh⟩ :=
    hbAssignCodes_refines hc hl hne L c a mn mx ha hmn hmx hL256 hL haL hac4 hac hC
  refine ⟨s', h, h1, h2, B, hB, fun i hi => ?_, hh⟩
  rw [hw i hi, outerFold_eq_assignCodes L c a mn mx hac haLs hrange i hi]

end Bzip2LeanMLIR.HbAssignCodes
