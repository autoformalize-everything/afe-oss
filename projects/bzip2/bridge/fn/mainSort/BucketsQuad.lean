import fn.mainSort.BucketsScan

/-!
# The main bucket loop: step 3, the marks and the quadrant values

From the assertion 1007 to the end of the trip (`blocksort.c:946-1005`). `mark_loop` marks the
small buckets `[c, ss]`, `shift_loop` finds `shifts`, `quad_loop` writes the quadrant values, also
in the 34 entries after the block, and `step3_run` is all of it: the function writes what the
Oracle's `Model.markSmall` and `Model.step3` write, skips the quadrant values on the trip 255, and
the assertion 1002 holds. The C writes the places of the bucket from the last to the first and the
Oracle from the first to the last: `quad_loop` says what each place holds at the end, which is
what `Quadrant.writeQuad_spec` says of the Oracle's loop.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort
open Bzip2.Proofs.Compress.MainSort.Basic
open Bzip2.Proofs.Compress.MainSort.Buckets
open Bzip2.Proofs.Compress.MainSort.Quadrant (Writes writeQuad writeQuad_spec step3_eq
  bucket_places)
open Bzip2.Proofs.Compress.MainSort.Sort (idx_lt)
open Bzip2.Proofs.Huffman.Loops (forIn_loop_rel)

/-! ## Shifts of `Int32`s -/

/-- `x >> s` for an `Int32` that is not negative. -/
theorem sshiftRight_ofNat (x s : Nat) (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).sshiftRight s = BitVec.ofNat 32 (x >>> s) := by
  have hm : (BitVec.ofNat 32 x).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.sshiftRight_eq_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  have : x >>> s ≤ x := Nat.shiftRight_le x s
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem run_ashrN (x s : Nat) (hx : x < 2 ^ 31) (hs : s < 32) (mm : Mem) :
    (ashr (Bits.ofBitVec (BitVec.ofNat 32 x)) (Bits.ofBitVec (BitVec.ofNat 32 s))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (x >>> s)), mm) := by
  have e : (BitVec.ofNat 32 s).toNat = s := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [run_ashr (by rw [e]; exact hs), e, sshiftRight_ofNat x s hx]

/-- The `UInt16` that `(UInt16)(j >> shifts)` is (`blocksort.c:998`). -/
theorem setWidth16 (x : Nat) : (BitVec.ofNat 32 x).setWidth 16 = BitVec.ofNat 16 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}
  {q p : Array Nat} {bd sd : Array Bool} {bu : Int}

/-! ## The marks (`blocksort.c:946`) -/

set_option maxRecDepth 4096 in
theorem mark_step (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    {sd : Array Bool} {X : Bytes} {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X)
    (hsd : sd.size = 65536) (i ns ss j : Nat) (hss : ss < 256) (hj : j < 256) :
    ∃ X', Holds O w A (none, q, p, bd, sd.set! (j * 256 + ss) true, bu) X' ∧
      Reach E (lab (Label.bb539 (BitVec.ofNat 32 j)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb539 (BitVec.ofNat 32 (j + 1))) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  have hk : j * 256 + ss < 65536 := idx_lt hj hss
  have hadd : ∀ mm : Mem, (add true false (Bits.ofBitVec (BitVec.ofNat 32 (j * 256)))
      (Bits.ofBitVec (BitVec.ofNat 32 ss))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (j * 256 + ss)), mm) :=
    run_addN (j * 256) ss (by omega) true
  generalize j * 256 + ss = k at *
  have hF := (hasMM h X dead).2.2.1
  have hs := H.sizeF
  refine ⟨_, H.setF hsd hk, Reach.head (l' := lab Label.bb541 m A w verb (BitVec.ofNat 32 i)
    (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns) (BitVec.ofNat 32 j)) (m2 := MM E m A X dead) ?_
    (Reach.one ?_)⟩
  · change (bb539 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb539, Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      sle_ofNat32 j 255 (by omega) (by omega), show decide (j ≤ 255) = true by simp; omega,
      run_bind, Bits.run_branch, ↓reduceIte, run_pure]
  · change (bb541 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb541, run_bind, run_shl (a := BitVec.ofNat 32 j) (b := (8 : BitVec 32)) (by decide),
      bucket_shift j, hadd, run_index_sext k (by omega), gep4 hF k (by omega),
      load4 hF (H.cellF (show k < 65537 by omega)) (by omega), Bits.or_ofBitVec,
      set_mark _ (count_lt_mark h hc (show k ≤ 65536 by omega)), store4 hF k _ (by omega),
      MM_F h, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
      run_addN j 1 (by omega), Bits.phi_ofBitVec, run_pure]

/-- The loop that marks the small buckets `[c, ss]` is the Oracle's `Model.markSmall`. -/
theorem mark_loop (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    {X : Bytes} {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X)
    (hsd : sd.size = 65536) (i ns ss : Nat) (hss : ss < 256) :
    ∃ X', Holds O w A (none, q, p, bd, Model.markSmall sd ss, bu) X' ∧
      Reach E (lab Label.bb538 m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb550 m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X' dead) := by
  obtain ⟨-, X', H', R⟩ := Bzip2.Proofs.Compress.Fallback.Arrays.forIn_range_inv
    (fun c (t : Array Bool) => (pure (ForInStep.yield (t.set! (c * 256 + ss) true)) :
      Id (ForInStep (Array Bool))))
    (fun c t => t.size = 65536 ∧ ∃ X', Holds O w A (none, q, p, bd, t, bu) X' ∧
      Reach E (lab Label.bb538 m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab (Label.bb539 (BitVec.ofNat 32 c)) m A w verb (BitVec.ofNat 32 i)
          (BitVec.ofNat 32 ss) (BitVec.ofNat 32 ns)) (MM E m A X' dead)) 256
    (fun c t hc' ⟨ht, X1, H1, R1⟩ => by
      obtain ⟨X2, H2, R2⟩ := mark_step h hc verb (dead := dead) H1 ht i ns ss c hss hc'
      exact ⟨_, rfl, by simp [ht], X2, H2, R1.trans R2⟩) sd
    ⟨hsd, X, H, Reach.one rfl⟩
  refine ⟨X', H', R.trans (Reach.one ?_)⟩
  change (bb539 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
  simp only [bb539, Bits.sle_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
    sle_ofNat32 256 255 (by omega) (by omega), show decide (256 ≤ 255) = false by decide,
    run_bind, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-! ## The shifts (`blocksort.c:992-994`) -/

theorem shiftRight_twenty {x s : Nat} (hx : x ≤ 900000) (hs : 20 ≤ s) : x >>> s = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (show x < 2 ^ 20 by omega)
    (Nat.pow_le_pow_right (by omega) hs))

/-- What `Model.shiftsOf` finds. -/
theorem shiftsOf_le {sz : Nat} (hsz : sz ≤ 900000) :
    sz >>> Model.shiftsOf sz ≤ 65534 ∧ Model.shiftsOf sz ≤ 20 := by
  refine forIn_loop_rel (fun s => s ≤ 20) (fun _ r => sz >>> r ≤ 65534 ∧ r ≤ 20)
    (fun s => 20 - s)
    (fun _ shifts =>
      if sz >>> shifts > 65534 then pure (ForInStep.yield (shifts + 1))
      else pure (ForInStep.done shifts))
    (fun s v hs hv => ?_) (fun s v hs hv => ?_) 0 (by omega)
  · by_cases hgt : sz >>> s > 65534
    · rw [ite_eq_left hgt] at hv
      exact absurd hv (by intro h; cases h)
    · rw [ite_eq_right hgt] at hv
      cases hv
      exact ⟨by omega, hs⟩
  · by_cases hgt : sz >>> s > 65534
    · rw [ite_eq_left hgt] at hv
      cases hv
      have : s ≠ 20 := by
        rintro rfl
        rw [shiftRight_twenty hsz le_rfl] at hgt
        omega
      exact ⟨by omega, by omega, fun r hr => hr⟩
    · rw [ite_eq_right hgt] at hv
      exact absurd hv (by intro h; cases h)

/-- The loop that finds `shifts` is the Oracle's `Model.shiftsOf`. -/
theorem shift_loop (verb : BitVec 32) (mm : Mem) (sz : Nat) (hsz : sz ≤ 900000)
    (x922 x15 st : Bits 32) :
    Reach E (lab (Label.bb567 (BitVec.ofNat 32 0)) m A w verb x922 x15 st (BitVec.ofNat 32 sz)) mm
      (lab Label.bb572 m A w verb x922 x15 st (BitVec.ofNat 32 sz)
        (BitVec.ofNat 32 (Model.shiftsOf sz))) mm := by
  have hle : ∀ s, sz >>> s ≤ sz := fun s => Nat.shiftRight_le sz s
  have hstep : ∀ s, s ≤ 20 → Reach E
      (lab (Label.bb567 (BitVec.ofNat 32 s)) m A w verb x922 x15 st (BitVec.ofNat 32 sz)) mm
      (if sz >>> s > 65534 then
        (lab (Label.bb567 (BitVec.ofNat 32 (s + 1))) m A w verb x922 x15 st (BitVec.ofNat 32 sz))
      else (lab Label.bb572 m A w verb x922 x15 st (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)))
      mm := by
    intro s hs
    have := hle s
    split_ifs with hgt
    · refine Reach.head (l' := lab Label.bb570 m A w verb x922 x15 st (BitVec.ofNat 32 sz)
        (BitVec.ofNat 32 s)) (m2 := mm) ?_ (Reach.one ?_)
      · change (bb567 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        simp only [bb567, run_bind, run_ashrN sz s (by omega) (by omega), Bits.slt_ofBitVec,
          show (65534 : BitVec 32) = BitVec.ofNat 32 65534 from rfl,
          slt_ofNat32 65534 (sz >>> s) (by omega) (by omega),
          show decide (65534 < sz >>> s) = true by simpa using hgt, Bits.run_branch, ↓reduceIte,
          run_pure]
      · change (bb570 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
        simp only [bb570, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
          run_addN s 1 (by omega), Bits.phi_ofBitVec, run_pure]
    · refine Reach.one ?_
      change (bb567 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      simp only [bb567, run_bind, run_ashrN sz s (by omega) (by omega), Bits.slt_ofBitVec,
        show (65534 : BitVec 32) = BitVec.ofNat 32 65534 from rfl,
        slt_ofNat32 65534 (sz >>> s) (by omega) (by omega),
        show decide (65534 < sz >>> s) = false by simpa using hgt, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure]
  have key := forIn_loop_rel (fun s => s ≤ 20)
    (fun s r =>
      Reach E (lab (Label.bb567 (BitVec.ofNat 32 s)) m A w verb x922 x15 st (BitVec.ofNat 32 sz))
        mm (lab Label.bb572 m A w verb x922 x15 st (BitVec.ofNat 32 sz) (BitVec.ofNat 32 r)) mm)
    (fun s => 20 - s)
    (fun _ shifts =>
      if sz >>> shifts > 65534 then pure (ForInStep.yield (shifts + 1))
      else pure (ForInStep.done shifts))
    (fun s v hs hv => by
      have R := hstep s hs
      by_cases hgt : sz >>> s > 65534
      · rw [ite_eq_left hgt] at hv
        exact absurd hv (by intro h; cases h)
      · rw [ite_eq_right hgt] at hv R
        cases hv
        exact R)
    (fun s v hs hv => by
      have R := hstep s hs
      by_cases hgt : sz >>> s > 65534
      · rw [ite_eq_left hgt] at hv R
        cases hv
        have : s ≠ 20 := by
          rintro rfl
          rw [shiftRight_twenty hsz le_rfl] at hgt
          omega
        exact ⟨by omega, by omega, fun r h3 => R.trans h3⟩
      · rw [ite_eq_right hgt] at hv
        exact absurd hv (by intro h; cases h))
    0 (by omega)
  exact key

/-! ## The quadrant values (`blocksort.c:996-1002`) -/

/-- One iteration of the quadrant loop. -/
theorem quad_iter (h : Hyps E m A O w wf) (verb : BitVec 32) (hp : p.size = w.size)
    {q : Array Nat} (hq : q.size = w.size + 34)
    {X : Bytes} {dead : Mem} (H : Holds O w A (none, q, p, bd, sd, bu) X)
    (x922 x15 : Bits 32) (st sz s j : Nat) (hs : s ≤ 20) (hj : st + j < w.size)
    (ha : p[st + j]! < w.size) :
    ∃ q' X', Holds O w A (none, q', p, bd, sd, bu) X' ∧ q'.size = w.size + 34 ∧
      (∀ y, q'[y]! = if Writes p st w.size j y then j >>> s else q[y]!) ∧
      Reach E (lab (Label.bb574 (BitVec.ofInt 32 (((j + 1 : Nat) : Int) - 1))) m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)) (MM E m A X dead)
        (lab (Label.bb574 (BitVec.ofInt 32 ((j : Int) - 1))) m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)) (MM E m A X' dead) := by
  have hn := h.n_le
  have hge := h.n_ge
  have hqs := h.quad_size
  have hqal := h.quad_align
  have ej : BitVec.ofInt 32 (((j + 1 : Nat) : Int) - 1) = BitVec.ofNat 32 j := by
    rw [show ((j + 1 : Nat) : Int) - 1 = (j : Int) by omega, BitVec.ofInt_natCast]
  rw [ej]
  obtain ⟨g1, l1⟩ := ptr_loads h hp (dead := dead) H hj
  have hK := (hasMM h X dead).2.1
  have hKs : X.K.size = O.block.bytes.size := H.block_outside.1
  obtain ⟨a, hae⟩ : ∃ a, p[st + j]! = a := ⟨_, rfl⟩
  rw [hae] at l1 ha
  have R0 : (step E (lab (Label.bb574 (BitVec.ofNat 32 j)) m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s))).run (MM E m A X dead) =
      .ok (.jump (lab Label.bb576 m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s) (BitVec.ofNat 32 j)),
        MM E m A X dead) := by
    change (bb574 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb574, Bits.sle_ofBitVec, show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
      sle_ofNat32 0 j (by omega) (by omega), show decide (0 ≤ j) = true by simp,
      run_bind, Bits.run_branch, ↓reduceIte, run_pure]
  have R9 : ∀ mm : Mem, (step E (lab Label.bb591 m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s) (BitVec.ofNat 32 j))).run
          mm =
      .ok (.jump (lab (Label.bb574 (BitVec.ofInt 32 ((j : Int) - 1))) m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)), mm) := by
    intro mm
    change (bb591 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb591, run_bind, run_decr j (by omega), Bits.phi_ofBitVec, run_pure]
  have H1 := H.setK h hq (k := a) (by omega) (j >>> s)
  have B : (step E (lab Label.bb576 m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s) (BitVec.ofNat 32 j))).run
          (MM E m A X dead) =
      .ok (.jump (if a < 34 then
          lab Label.bb586 m A w verb x922 x15 (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz)
            (BitVec.ofNat 32 s) (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) (BitVec.ofNat 16 (j >>> s))
          else lab Label.bb591 m A w verb x922 x15 (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz)
            (BitVec.ofNat 32 s) (BitVec.ofNat 32 j)),
        MM E m A { X with K := wr 16 X.K A.qo a (j >>> s) } dead) := by
    change (bb576 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb576, run_bind, run_addN st j (by omega), run_index_sext (st + j) (by omega), g1,
      l1, run_ashrN j s (by omega) (by omega), Bits.setWidth_ofBitVec, setWidth16,
      run_index_sext a (by omega), gep2 hK A.qo a (by omega),
      store2 hK A.qo a (j >>> s) hqal (by omega), MM_K h, Bits.slt_ofBitVec,
      show (34 : BitVec 32) = BitVec.ofNat 32 34 from rfl, slt_ofNat32 a 34 (by omega) (by omega),
      Bits.run_branch, decide_eq_true_eq]
    split_ifs <;> simp only [run_pure]
  by_cases ha34 : a < 34
  · rw [ite_eq_left ha34] at B
    have H2 := H1.setK h (by simpa using hq) (k := a + w.size) (by omega) (j >>> s)
    refine ⟨_, _, H2, by simp [hq], fun y => ?_, Reach.head R0 (Reach.head B
      (Reach.head (l' := lab Label.bb591 m A w verb x922 x15
          (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s) (BitVec.ofNat 32 j))
        (m2 := MM E m A { X with
          K := wr 16 (wr 16 X.K A.qo a (j >>> s)) A.qo (a + w.size) (j >>> s) } dead) ?_
        (Reach.one (R9 _))))⟩
    · unfold Writes
      rw [hae, Bzip2.Proofs.Huffman.Loops.getElem!_set!,
        Bzip2.Proofs.Huffman.Loops.getElem!_set!, Array.size_set!]
      split_ifs <;> first | rfl | (exfalso; omega)
    · have hK2 := (hasMM h { X with K := wr 16 X.K A.qo a (j >>> s) } dead).2.1
      change (bb586 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
      simp only [bb586, run_bind, run_addN a w.size (by omega),
        run_index_sext (a + w.size) (by omega),
        gep2 hK2 A.qo (a + w.size) (by simp only [wr_size]; omega),
        store2 hK2 A.qo (a + w.size) (j >>> s) hqal (by simp only [wr_size]; omega), MM_K h,
        run_pure]
  · rw [ite_eq_right ha34] at B
    refine ⟨_, _, H1, by simp [hq], fun y => ?_, Reach.head R0 (Reach.head B (Reach.one (R9 _)))⟩
    unfold Writes
    rw [hae, Bzip2.Proofs.Huffman.Loops.getElem!_set!]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The quadrant loop from the place `r - 1` down (`blocksort.c:996-1002`). -/
theorem quad_loop (h : Hyps E m A O w wf) (verb : BitVec 32) (hp : p.size = w.size)
    {dead : Mem} (x922 x15 : Bits 32) (st sz s : Nat) (hs : s ≤ 20) (hst : st + sz ≤ w.size)
    (hlt : ∀ j, j < sz → p[st + j]! < w.size)
    (hinj : ∀ j k, j < sz → k < sz → p[st + j]! = p[st + k]! → j = k) :
    ∀ (r : Nat) (q : Array Nat) (X : Bytes), r ≤ sz → q.size = w.size + 34 →
      Holds O w A (none, q, p, bd, sd, bu) X →
      ∃ q' X', Holds O w A (none, q', p, bd, sd, bu) X' ∧ q'.size = w.size + 34 ∧
        (∀ x, (∀ j, j < r → ¬ Writes p st w.size j x) → q'[x]! = q[x]!) ∧
        (∀ j x, j < r → Writes p st w.size j x → q'[x]! = j >>> s) ∧
        Reach E (lab (Label.bb574 (BitVec.ofInt 32 ((r : Int) - 1))) m A w verb x922 x15
            (BitVec.ofNat 32 st) (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)) (MM E m A X dead)
          (lab Label.bb593 m A w verb x922 x15
            (BitVec.ofNat 32 sz) (BitVec.ofNat 32 s)) (MM E m A X' dead) := by
  intro r
  induction r with
  | zero =>
    intro q X _ hq H
    refine ⟨q, X, H, hq, fun _ _ => rfl, fun j _ hj => absurd hj (Nat.not_lt_zero j),
      Reach.one ?_⟩
    change (bb574 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    have : BitVec.sle (0 : BitVec 32) (BitVec.ofInt 32 (((0 : Nat) : Int) - 1)) = false := by
      decide
    simp only [bb574, Bits.sle_ofBitVec, this, run_bind, Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  | succ r ih =>
    intro q X hr hq H
    obtain ⟨q1, X1, H1, hq1, hw1, R1⟩ := quad_iter h verb hp hq (dead := dead) H x922 x15 st sz s r
      hs (by omega) (hlt r (by omega))
    obtain ⟨q2, X2, H2, hq2, hun, hset, R2⟩ := ih q1 X1 (by omega) hq1 H1
    refine ⟨q2, X2, H2, hq2, fun x hx => ?_, fun j x hj hwx => ?_, R1.trans R2⟩
    · rw [hun x fun j hj => hx j (by omega), hw1 x, ite_eq_right (hx r (by omega))]
    · by_cases hjr : j = r
      · subst hjr
        rw [hun x fun k hk hwk => ?_, hw1 x, ite_eq_left hwx]
        have hne : p[st + k]! ≠ p[st + j]! := fun e =>
          absurd (hinj k j (by omega) (by omega) e) (by omega)
        have h1 := hlt k (by omega)
        have h2 := hlt j (by omega)
        unfold Writes at hwx hwk
        omega
      · exact hset j x (by omega) hwx

/-- The Oracle's step 3 keeps the values below `2 ^ 16`. -/
theorem quadLt_step3 (hc : Counts w (Model.counts w)) (hn : w.size ≤ 900000)
    (hp : KeySorted w p) {ss : Nat} (hss : ss < 256) (hq : q.size = w.size + 34)
    (hql : QuadLt w q) : QuadLt w (Model.step3 (Model.counts w) p q w.size ss) := by
  obtain ⟨b1, b2, b3, -⟩ := bucket_places hc hp hss rfl rfl
  rw [step3_eq]
  generalize (Model.counts w)[(ss + 1) * 256]! - (Model.counts w)[ss * 256]! = sz at *
  generalize (Model.counts w)[ss * 256]! = st at *
  obtain ⟨-, w2, w3⟩ := writeQuad_spec p st sz w.size (Model.shiftsOf sz) q hq
    (fun j hj => (b2 j hj).1) b3
  have hsh := (shiftsOf_le (sz := sz) (by omega)).1
  intro x hx
  by_cases hex : ∃ j, j < sz ∧ Writes p st w.size j x
  · obtain ⟨j, hj, hwx⟩ := hex
    rw [w3 j x hj hwx]
    have : j >>> Model.shiftsOf sz ≤ sz >>> Model.shiftsOf sz := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (by omega)
    omega
  · rw [w2 x fun j hj hwx => hex ⟨j, hj, hwx⟩]
    exact hql x hx

/-- The assertion 1002 (`blocksort.c:1003`): the largest value, for a bucket that may be empty. -/
theorem assert_1002_value {sz s : Nat} (hsz : sz ≤ 900000) (hs : s ≤ 20)
    (hsh : sz >>> s ≤ 65534) (mm : Mem) :
    ∃ v : BitVec 32, (ashr (Bits.ofBitVec (BitVec.ofInt 32 ((sz : Int) - 1)))
        (Bits.ofBitVec (BitVec.ofNat 32 s))).run mm = .ok (Bits.ofBitVec v, mm) ∧
      BitVec.sle v (65535 : BitVec 32) = true := by
  cases sz with
  | zero =>
    have e : (BitVec.ofNat 32 s).toNat = s := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, run_ashr (by rw [e]; omega), ?_⟩
    rw [e]
    clear hsz hsh e
    interval_cases s <;> decide
  | succ x =>
    have hle : x >>> s ≤ x := Nat.shiftRight_le x s
    have hmono : x >>> s ≤ (x + 1) >>> s := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (by omega)
    refine ⟨BitVec.ofNat 32 (x >>> s), ?_, ?_⟩
    · rw [show ((x + 1 : Nat) : Int) - 1 = (x : Int) by omega, BitVec.ofInt_natCast]
      exact run_ashrN x s (by omega) (by omega) mm
    · rw [show (65535 : BitVec 32) = BitVec.ofNat 32 65535 from rfl,
        sle_ofNat32 _ _ (by omega) (by omega)]
      simp only [decide_eq_true_eq]
      omega

/-- The end of a trip (`blocksort.c:868`, `i++`). -/
theorem trip_end (verb : BitVec 32) (i ns : Nat) (hi : i < 256) (mm : Mem) :
    Reach E (lab Label.bb600 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns)) mm
      (headLabel m A w verb (i + 1) ns) mm := by
  refine Reach.one ?_
  change (bb600 E _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
  simp only [bb600, run_bind, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
    run_addN i 1 (by omega), Bits.phi_ofBitVec, run_pure, headLabel]

set_option maxRecDepth 4096 in
/-- **The quadrant values of a trip** (`blocksort.c:987-1004`): the function writes the Oracle's
`Model.step3`, and the assertion 1002 holds. -/
theorem quad_run (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    (hp : KeySorted w p) (hq : q.size = w.size + 34) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (i ns ss : Nat) (hss : ss < 256) :
    ∃ X', Holds O w A (none, Model.step3 (Model.counts w) p q w.size ss, p, bd, sd, bu) X' ∧
      Reach E (lab Label.bb554 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (lab Label.bb600 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns))
        (MM E m A X' dead) := by
  have hn := h.n_le
  obtain ⟨x1, x2, v0, x3, x4⟩ := big_load (dead := dead) h hc H (c := ss) (by omega)
  obtain ⟨y1, y2, v1, y3, y4⟩ := big_load (dead := dead) h hc H (c := ss + 1) (by omega)
  obtain ⟨b1, b2, b3, -⟩ := bucket_places hc hp hss rfl rfl
  have hle := counts_mono hc (show ss * 256 ≤ (ss + 1) * 256 by omega)
    (show (ss + 1) * 256 ≤ 65536 by omega)
  have hle2 := counts_le hc (show (ss + 1) * 256 ≤ 65536 by omega)
  rw [step3_eq]
  have R1 : Reach E (lab Label.bb554 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X dead)
      (lab (Label.bb567 (BitVec.ofNat 32 0)) m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns)
        (BitVec.ofNat 32 (Model.counts w)[ss * 256]!)
        (BitVec.ofNat 32 ((Model.counts w)[(ss + 1) * 256]! - (Model.counts w)[ss * 256]!)))
      (MM E m A X dead) := by
    refine Reach.one ?_
    change (bb554 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb554, run_bind, run_shl (a := BitVec.ofNat 32 ss) (b := (8 : BitVec 32))
      (by decide), bucket_shift ss, x1, x2, x3, Bits.and_ofBitVec, x4,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, run_addN ss 1 (by omega),
      run_shl (a := BitVec.ofNat 32 (ss + 1)) (b := (8 : BitVec 32))
      (by decide), bucket_shift (ss + 1), y1, y2, y3, y4, run_subN _ _ hle (by omega), run_pure]
    rfl
  clear x1 x2 x3 x4 y1 y2 y3 y4
  generalize (Model.counts w)[(ss + 1) * 256]! - (Model.counts w)[ss * 256]! = sz at *
  generalize (Model.counts w)[ss * 256]! = st at *
  have hsz : sz ≤ 900000 := by omega
  obtain ⟨hsh, hs20⟩ := shiftsOf_le hsz
  have R2 := shift_loop (E := E) (m := m) (A := A) (w := w) verb (MM E m A X dead) sz hsz
    (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns) (BitVec.ofNat 32 st)
  obtain ⟨z1, z2, z3⟩ := writeQuad_spec p st sz w.size (Model.shiftsOf sz) q hq
    (fun j hj => (b2 j hj).1) b3
  generalize Model.shiftsOf sz = s at *
  have hpred : ∀ mm : Mem, (sub true false (Bits.ofBitVec (BitVec.ofNat 32 sz))
      (Bits.ofBitVec (1 : BitVec 32))).run mm =
      .ok (Bits.ofBitVec (BitVec.ofInt 32 ((sz : Int) - 1)), mm) := fun mm => by
    have := run_subI sz 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) true mm
    rwa [BitVec.ofInt_natCast] at this
  obtain ⟨q', X', H', hq', hun, hset, R4⟩ := quad_loop h verb hp.1 (dead := dead)
    (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns) st sz s hs20 b1 (fun j hj => (b2 j hj).1) b3 sz q X
    le_rfl hq H
  have e : q' = writeQuad p st sz w.size s q := by
    apply Array.ext (by rw [hq', z1])
    intro x h1 h2
    rw [← getElem!_pos q' x h1, ← getElem!_pos _ x h2]
    by_cases hex : ∃ j, j < sz ∧ Writes p st w.size j x
    · obtain ⟨j, hj, hwx⟩ := hex
      rw [hset j x hj hwx, z3 j x hj hwx]
    · have := fun j hj hwx => hex ⟨j, hj, hwx⟩
      rw [hun x this, z2 x this]
  subst e
  refine ⟨X', H', R1.trans (R2.trans (Reach.trans (Reach.one ?_) (R4.trans (Reach.one ?_))))⟩
  · change (bb572 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb572, run_bind, hpred, Bits.phi_ofBitVec, run_pure]
  · obtain ⟨v, hv1, hv2⟩ := assert_1002_value hsz hs20 hsh (MM E m A X' dead)
    change (bb593 E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb593, run_bind, hpred, hv1, Bits.sle_ofBitVec, hv2, Bits.run_branch, ↓reduceIte,
      run_pure]

/-- **Step 3 of a trip** (`blocksort.c:946-1005`): from past the assertion 1007 to the start of
the next trip. The small buckets `[c, ss]` and the big bucket `ss` are marked done, and the
quadrant values are the Oracle's, except on the trip 255, which leaves them. -/
theorem step3_run (h : Hyps E m A O w wf) (hc : Counts w (Model.counts w)) (verb : BitVec 32)
    (hp : KeySorted w p) (hq : q.size = w.size + 34) (hbd : bd.size = 256)
    (hsd : sd.size = 65536) {X : Bytes} {dead : Mem}
    (H : Holds O w A (none, q, p, bd, sd, bu) X) (i ns ss : Nat) (hi : i < 256)
    (hss : ss < 256) :
    ∃ X', Holds O w A (none, if i < 255 then Model.step3 (Model.counts w) p q w.size ss else q,
        p, bd.set! ss true, Model.markSmall sd ss, bu) X' ∧
      Reach E (lab Label.bb538 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X dead)
        (headLabel m A w verb (i + 1) ns) (MM E m A X' dead) := by
  obtain ⟨X1, H1, R1⟩ := mark_loop h hc verb (dead := dead) H hsd i ns ss hss
  have H2 := H1.setJ (k := ss) (by omega)
  have hJ := (hasMM h X1 dead).2.2.2.2.1
  have hJs := H1.bigDone_size
  have R2 : Reach E (lab Label.bb550 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)) (MM E m A X1 dead)
      (if i < 255 then lab Label.bb554 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ss)
          (BitVec.ofNat 32 ns)
        else lab Label.bb600 m A w verb (BitVec.ofNat 32 i) (BitVec.ofNat 32 ns))
      (MM E m A { X1 with J := wr 8 X1.J 0 ss 1 } dead) := by
    refine Reach.one ?_ (by split_ifs <;> rank_lt)
    change (bb550 E _ _ _ _ _ _ _ _ _ _ _ _ _ _).run _ = _
    simp only [bb550, run_bind, run_index_sext ss (by omega), gep1 hJ ss (by omega),
      show (1 : BitVec 8) = BitVec.ofNat 8 1 from rfl, store1 hJ ss 1 (by omega), MM_J h,
      Bits.slt_ofBitVec, show (255 : BitVec 32) = BitVec.ofNat 32 255 from rfl,
      slt_ofNat32 i 255 (by omega) (by omega), Bits.run_branch, decide_eq_true_eq]
    split_ifs <;> simp only [run_pure]
  by_cases h255 : i < 255
  · rw [ite_eq_left h255] at R2 ⊢
    obtain ⟨X3, H3, R3⟩ := quad_run h hc verb hp hq (dead := dead) H2 i ns ss hss
    exact ⟨X3, H3, R1.trans (R2.trans (R3.trans (trip_end verb i ns hi _)))⟩
  · rw [ite_eq_right h255] at R2 ⊢
    exact ⟨_, H2, R1.trans (R2.trans (trip_end verb i ns hi _))⟩

end

end Bzip2.Bridge.Fn.mainSort
