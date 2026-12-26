import Bzip2.Proofs.Stdio.Accept.Ends

/-!
# Stdio proofs: the parser accepts a block's selectors and coding tables

When the loops of `Header.parse` over the selectors and the code lengths succeed, the parser's
arms from `.selector3` go on to the first code length (`selectors_steps`;
`decompress.c:291-320`), and from there to the first symbol (`tables_steps`;
`decompress.c:323-379`). The checks on the way, a selector beyond the tables
(`decompress.c:297`) and a code length outside 1 to 20 (`decompress.c:327`), are those of the
loops of `Header.parse`.
-/

namespace Bzip2.Proofs.Stdio.Accept.Tables

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.Stdio.Accept.Bits Bzip2.Proofs.Stdio.Accept.Ends
  Bzip2.Proofs.StreamInvariance.Header.Step Bzip2.Proofs.StreamInvariance.Header.Block.Defs
  Bzip2.Proofs.StreamInvariance.Header.Block.Sel
  Bzip2.Proofs.StreamInvariance.Header.Block.Tab
open Bzip2.Proofs.StreamInvariance.Header.Arms (run_bind run_modify run_gets run_test run_pure)
open Bzip2.Proofs.Decompress.Read (forIn_loop)

/-! ### The arms -/

/-- The check of a code length passes on 1 to 20 (`decompress.c:327`). -/
theorem length_ok {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 20) :
    ¬ (c < 1 || c > Bzip2.Oracle.Decompress.Huffman.longestCode) = true := by
  have h20 : Bzip2.Oracle.Decompress.Huffman.longestCode = 20 := rfl
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not,
    h20]
  omega

/-- The arm of a bit of a selector's code goes on, unless it is a 1 that names a table too
many. -/
theorem selector3_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r')) (hg : b = true → m.j + 1 < m.nGroups) :
    ∃ pc' m', Arm .selector3 m pc' m' := by
  obtain ⟨bb, bl, p, hb, -⟩ := getBits_reads .selector3 (by omega) hR (readBits_of_readBit h)
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hb]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, run_bind, run_modify, run_test]
    by_cases hi : m.i + 1 < m.nSelectors
    · simp only [hi, decide_true, ↓reduceIte, run_pure]
      exact ⟨_, _, rfl⟩
    · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Parser.selectorsDone,
        run_bind, run_modify, run_pure]
      exact ⟨_, _, rfl⟩
  · have h1 : ((1 : UInt32) == 0) = false := rfl
    have hj : ¬ m.nGroups ≤ m.j + 1 := by have := hg rfl; omega
    simp only [↓reduceIte, h1, Bool.false_eq_true, run_bind, run_modify, run_test, ge_iff_le,
      hj, decide_false, run_pure]
    exact ⟨_, _, rfl⟩

/-- The arm of the first bit of a step of a code length goes on, unless it ends a length that
the check of the next refuses, or the last table of a block with no selector. -/
theorem coding2_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r'))
    (hc : b = false → (m.i + 1 < m.usedBytes.size + 2 → 1 ≤ m.curr ∧ m.curr ≤ 20) ∧
      (¬ m.i + 1 < m.usedBytes.size + 2 → ¬ m.t + 1 < m.nGroups → 0 < m.nSelectors)) :
    ∃ pc' m', Arm .coding2 m pc' m' := by
  obtain ⟨bb, bl, p, hb, -⟩ := getBits_reads .coding2 (by omega) hR (readBits_of_readBit h)
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hb]
  cases b
  swap
  · have h1 : ((1 : UInt32) == 0) = false := rfl
    simp only [↓reduceIte, h1, Bool.false_eq_true, run_pure]
    exact ⟨_, _, rfl⟩
  obtain ⟨hnext, hlast⟩ := hc rfl
  simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, run_bind, run_modify, run_test]
  by_cases hi : m.i + 1 < m.usedBytes.size + 2
  · obtain ⟨h1, h2⟩ := hnext hi
    simp only [hi, decide_true, ↓reduceIte, Parser.codingCheck, run_bind, run_gets]
    rw [ite_eq_right (length_ok h1 h2)]
    exact ⟨_, _, rfl⟩
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Parser.groupDone, run_bind,
      run_modify, run_test]
    by_cases ht : m.t + 1 < m.nGroups
    · simp only [ht, decide_true, ↓reduceIte, run_pure]
      exact ⟨_, _, rfl⟩
    · have hs := hlast hi ht
      simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, Parser.startSymbols,
        run_bind, run_modify]
      rw [Bzip2.Proofs.StreamInvariance.Symbols.Run.symHead_run, ite_eq_right]
      · exact ⟨_, _, rfl⟩
      · dsimp only
        omega

/-- The arm of the direction bit of a step goes on when the length it makes is 1 to 20. -/
theorem coding3_arm {m : State} {r r' : BitReader} {b : Bool} (hR : Reads m r)
    (h : r.readBit = .ok (b, r'))
    (h1 : 1 ≤ (if b = true then m.curr - 1 else m.curr + 1))
    (h2 : (if b = true then m.curr - 1 else m.curr + 1) ≤ 20) :
    ∃ pc' m', Arm .coding3 m pc' m' := by
  obtain ⟨bb, bl, p, hb, -⟩ := getBits_reads .coding3 (by omega) hR (readBits_of_readBit h)
  unfold Arm
  simp only [Parser.arm]
  rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hb]
  have hcur : (if ((if b then 1 else 0 : UInt32) == 0) = true then m.curr + 1 else m.curr - 1) =
      if b = true then m.curr - 1 else m.curr + 1 := by cases b <;> rfl
  simp only [run_bind, run_modify, Parser.codingCheck, run_gets, hcur]
  rw [ite_eq_right (length_ok h1 h2)]
  exact ⟨_, _, rfl⟩

/-! ### The selectors -/

/-- A selector's unary code: from the arm of the count `m.j`, the arms read the 1s as the loop of
`Header.parse` does, up to the arm of the 0 that ends it. -/
theorem unary_steps {g : Nat} :
    ∀ (fuel : Nat) (m : State) (r rz : BitReader) (v : Nat) (z : Bool),
      Reads m r → m.nGroups = g → m.j < g → g ≤ m.j + fuel →
      forIn Lean.Loop.mk (r, m.j, true) (unaryBody g) = .ok (rz, v, z) →
      ∃ m₀ r₀, Steps .selector3 m .selector3 m₀ ∧ Reads m₀ r₀ ∧ r₀.readBit = .ok (false, rz) ∧
        m₀.j = v ∧ v < g ∧ m₀.i = m.i ∧ m₀.nGroups = g ∧ m₀.nSelectors = m.nSelectors ∧
        m₀.selectorMtf = m.selectorMtf ∧ m₀.usedBytes = m.usedBytes := by
  intro fuel
  induction fuel with
  | zero => intro m r rz v z _ _ hj hf _; omega
  | succ fuel ih =>
    intro m r rz v z hR hg hj hf hloop
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [forIn_loop] at hloop
      simp only [unaryBody, hb, ↓reduceIte] at hloop
      cases hloop
    cases b
    · rw [unary_zero hb] at hloop
      cases hloop
      exact ⟨m, r, .refl _ _, hR, hb, rfl, hj, rfl, hg, rfl, rfl, rfl⟩
    by_cases hjn : m.j + 1 < g
    swap
    · have : m.j + 1 ≥ g := by omega
      rw [forIn_loop] at hloop
      simp only [unaryBody, hb, ↓reduceIte, this] at hloop
      cases hloop
    rw [unary_one hb hjn] at hloop
    obtain ⟨pc', m', ha⟩ := selector3_arm hR hb (fun _ => hg.symm ▸ hjn)
    obtain ⟨w, r'', bb, bl, p, hr, hR', hcase⟩ := arm_selector3 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases hcase with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, rfl, hm'⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    subst hm'
    obtain ⟨m₀, r₀, hs, hR₀, hz, hjv, hvg, hi, hgr, hns, hsm, hu⟩ :=
      ih _ r' rz v z hR' hg (show m.j + 1 < g from hjn) (show g ≤ m.j + 1 + fuel by omega) hloop
    exact ⟨m₀, r₀, .head ha hs, hR₀, hz, hjv, hvg, hi, hgr, hns, hsm, hu⟩

/-- The selectors: from the arm of the first bit of the selector `k`, the arms read them as the
loop of `Header.parse` does and go on at the first code length. -/
theorem selectors_steps {g cnt : Nat} (h2 : 2 ≤ g) :
    ∀ (n k : Nat), k + n + 1 = cnt → ∀ (m : State) (r rz : BitReader) (sel selz : Array Nat),
      Reads m r → m.i = k → m.j = 0 → m.nGroups = g → m.nSelectors = cnt → m.selectorMtf = sel →
      forIn (List.range' k (n + 1)) (r, sel) (selBody g) = .ok (rz, selz) →
      ∃ m₀, Steps .selector3 m .coding1 m₀ ∧ Reads m₀ rz ∧ m₀.nGroups = g ∧
        m₀.nSelectors = min cnt Bzip2.Oracle.Decompress.Header.maxSelectors ∧ m₀.t = 0 ∧
        m₀.tables = #[] ∧ m₀.usedBytes = m.usedBytes := by
  intro n
  induction n with
  | zero =>
    intro k hk m r rz sel selz hR hi hj hg hns hsm hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, hloop⟩ := ok_inv hloop
    unfold selBody at hbody
    obtain ⟨⟨r₁, v, z⟩, hun, hbody⟩ := ok_inv hbody
    obtain ⟨mj, rj, hs, hRj, hb, hjv, hvg, hij, hgj, hnj, hsmj, huj⟩ :=
      unary_steps g m r r₁ v z hR hg (by omega) (by omega) (hj ▸ hun)
    obtain ⟨pc', m', ha⟩ := selector3_arm hRj hb (fun h => by cases h)
    obtain ⟨hR', hcase⟩ := exit_arm hRj hb ha
    have hr₁ : s = ForInStep.yield (r₁, if k < Bzip2.Oracle.Decompress.Header.maxSelectors
        then sel.push v else sel) := by
      dsimp only at hbody
      split at hbody <;> rename_i hmx <;> cases hbody <;> simp only [hmx, ↓reduceIte]
    subst hr₁
    dsimp only at hloop
    rw [List.range'_zero, List.forIn_nil] at hloop
    cases hloop
    rcases hcase with ⟨h1, -⟩ | ⟨-, rfl, -, hmin, ht, htab, hgr, hfr⟩
    · rw [hij, hnj, hi, hns] at h1
      omega
    refine ⟨m', Steps.trans hs (.head ha (.refl _ _)), hR', hgr.trans hgj,
      by rw [hmin, hnj, hns]; rfl, ht, htab, ?_⟩
    exact hfr.used.trans huj
  | succ n ih =>
    intro k hk m r rz sel selz hR hi hj hg hns hsm hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, hloop⟩ := ok_inv hloop
    unfold selBody at hbody
    obtain ⟨⟨r₁, v, z⟩, hun, hbody⟩ := ok_inv hbody
    obtain ⟨mj, rj, hs, hRj, hb, hjv, hvg, hij, hgj, hnj, hsmj, huj⟩ :=
      unary_steps g m r r₁ v z hR hg (by omega) (by omega) (hj ▸ hun)
    obtain ⟨pc', m', ha⟩ := selector3_arm hRj hb (fun h => by cases h)
    obtain ⟨hR', hcase⟩ := exit_arm hRj hb ha
    have hr₁ : s = ForInStep.yield (r₁, if k < Bzip2.Oracle.Decompress.Header.maxSelectors
        then sel.push v else sel) := by
      dsimp only at hbody
      split at hbody <;> rename_i hmx <;> cases hbody <;> simp only [hmx, ↓reduceIte]
    subst hr₁
    dsimp only at hloop
    rcases hcase with ⟨-, rfl, hi', hj', hsm', hgr, hns', hfr⟩ | ⟨h1, -⟩
    swap
    · rw [hij, hnj, hi, hns] at h1
      omega
    obtain ⟨m₀, hs₀, hR₀, h₁, h₃, h₄, h₅, h₆⟩ :=
      ih (k + 1) (by omega) m' r₁ rz _ selz hR' (by rw [hi', hij, hi]) hj' (hgr.trans hgj)
        (by rw [hns', hnj, hns]) (by rw [hsm', hij, hsmj, hjv, hi, hsm]; rfl) hloop
    exact ⟨m₀, Steps.trans hs (.head ha hs₀), hR₀, h₁, h₃, h₄, h₅,
      h₆.trans (hfr.used.trans huj)⟩

/-! ### The code lengths -/

/-- The steps of a code length succeed only on a length in 1 to 20. -/
theorem delta_range {r rz : BitReader} {c v : Nat} {z : Bool}
    (h : forIn Lean.Loop.mk (r, c, true) deltaBody = .ok (rz, v, z)) : 1 ≤ c ∧ c ≤ 20 := by
  by_contra hc
  have hbad : (decide (c < 1) || decide (c > 20)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [forIn_loop] at h
  simp only [deltaBody, ↓reduceIte, hbad] at h
  cases h

/-- The steps of a code length: from the arm of the first bit of a step, the arms read them as the
loop of `Header.parse` does, up to the arm of the 0 that ends the length. -/
theorem delta_steps :
    ∀ (n : Nat) (m : State) (r rz : BitReader) (v : Nat) (z : Bool), r.remaining ≤ n →
      Reads m r → forIn Lean.Loop.mk (r, m.curr, true) deltaBody = .ok (rz, v, z) →
      ∃ m₀ r₀, Steps .coding2 m .coding2 m₀ ∧ Reads m₀ r₀ ∧ r₀.readBit = .ok (false, rz) ∧
        m₀.curr = v ∧ 1 ≤ v ∧ v ≤ 20 ∧ m₀.i = m.i ∧ m₀.row = m.row ∧ m₀.t = m.t ∧
        m₀.tables = m.tables ∧ Fr4 m m₀ := by
  intro n
  induction n with
  | zero =>
    intro m r rz v z hn hR hloop
    obtain ⟨h1, h2⟩ := delta_range hloop
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · have hc : (decide (m.curr < 1) || decide (m.curr > 20)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [forIn_loop] at hloop
      simp only [deltaBody, ↓reduceIte, hc, Bool.false_eq_true, hb] at hloop
      cases hloop
    have := remaining_lt (readBits_of_readBit hb)
    omega
  | succ n ih =>
    intro m r rz v z hn hR hloop
    obtain ⟨h1, h2⟩ := delta_range hloop
    have hc : (decide (m.curr < 1) || decide (m.curr > 20)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    rcases hb : r.readBit with e | ⟨b, r'⟩
    · rw [forIn_loop] at hloop
      simp only [deltaBody, ↓reduceIte, hc, Bool.false_eq_true, hb] at hloop
      cases hloop
    cases b
    · rw [delta_zero hb h1 h2] at hloop
      cases hloop
      exact ⟨m, r, .refl _ _, hR, hb, rfl, h1, h2, rfl, rfl, rfl, rfl, Fr4.refl m⟩
    rcases hd : r'.readBit with e | ⟨d, r''⟩
    · rw [forIn_loop] at hloop
      simp only [deltaBody, ↓reduceIte, hc, Bool.false_eq_true, hb, bind, Except.bind, hd] at hloop
      cases hloop
    rw [delta_step hb hd h1 h2] at hloop
    obtain ⟨hc1, hc2⟩ := delta_range hloop
    obtain ⟨pc₁, m', ha⟩ := coding2_arm hR hb (fun h => by cases h)
    obtain ⟨w, s', bb, bl, p, hr, hR', hcase⟩ := arm_coding2 hR ha
    rw [readBits_of_readBit hb, Except.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rcases hcase with ⟨-, rfl, hm'⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
    swap
    · exact absurd h0 (by decide)
    swap
    · exact absurd h0 (by decide)
    swap
    · exact absurd h0 (by decide)
    have hcur : m'.curr = m.curr := by rw [hm']
    obtain ⟨pc₂, m'', ha₂⟩ := coding3_arm hR' hd (hcur.symm ▸ hc1) (hcur.symm ▸ hc2)
    obtain ⟨w₂, s'', bb₂, bl₂, p₂, hr₂, -, -, rfl, hm'', hR''⟩ := arm_coding3 hR' ha₂
    rw [readBits_of_readBit hd, Except.ok.injEq, Prod.mk.injEq] at hr₂
    obtain ⟨rfl, rfl⟩ := hr₂
    have hcur'' : m''.curr = if d = true then m.curr - 1 else m.curr + 1 := by
      rw [hm'', ← hcur]
      cases d <;> rfl
    have hfr : Fr4 m m'' ∧ m''.i = m.i ∧ m''.row = m.row ∧ m''.t = m.t ∧
        m''.tables = m.tables := by
      rw [hm'', hm']
      exact ⟨⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    rw [← hcur''] at hloop
    have := remaining_lt (readBits_of_readBit hb)
    have := remaining_lt (readBits_of_readBit hd)
    obtain ⟨m₀, r₀, hs, hR₀, hz, hcv, hv1, hv2, hi, hrow, ht, htab, hfr'⟩ :=
      ih m'' r'' rz v z (by omega) hR'' hloop
    obtain ⟨hf, hfi, hfrow, hft, hftab⟩ := hfr
    exact ⟨m₀, r₀, .head ha (.head ha₂ hs), hR₀, hz, hcv, hv1, hv2, hi.trans hfi,
      hrow.trans hfrow, ht.trans hft, htab.trans hftab, Fr4.trans hf hfr'⟩

/-- The code lengths of a table: from the arm of the first bit of the length `k`, the arms read
them as the loop of `Header.parse` does, up to the arm of the 0 that ends the last. -/
theorem lengths_steps (size : Nat) :
    ∀ (n k : Nat), k + n + 1 = size → ∀ (m : State) (r rz : BitReader) (c : Nat)
      (row rowz : Array UInt8), Reads m r → m.i = k → m.usedBytes.size + 2 = size → m.row = row →
      forIn (List.range' k (n + 1)) (r, m.curr, row) lenBody = .ok (rz, c, rowz) →
      ∃ m₀ r₀, Steps .coding2 m .coding2 m₀ ∧ Reads m₀ r₀ ∧ r₀.readBit = .ok (false, rz) ∧
        ¬ m₀.i + 1 < size ∧ m₀.t = m.t ∧ m₀.tables = m.tables ∧ Fr4 m m₀ := by
  intro n
  induction n with
  | zero =>
    intro k hk m r rz c row rowz hR hi hu hrow hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, hloop⟩ := ok_inv hloop
    unfold lenBody at hbody
    obtain ⟨⟨r₁, v, z⟩, hd, hbody⟩ := ok_inv hbody
    cases hbody
    dsimp only at hloop
    rw [List.range'_zero, List.forIn_nil] at hloop
    cases hloop
    obtain ⟨m₀, r₀, hs, hR₀, hz, -, -, -, hi₀, -, ht, htab, hfr⟩ :=
      delta_steps r.remaining m r rz _ z (le_refl _) hR hd
    exact ⟨m₀, r₀, hs, hR₀, hz, by omega, ht, htab, hfr⟩
  | succ n ih =>
    intro k hk m r rz c row rowz hR hi hu hrow hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, hloop⟩ := ok_inv hloop
    unfold lenBody at hbody
    obtain ⟨⟨r₁, v, z⟩, hd, hbody⟩ := ok_inv hbody
    cases hbody
    dsimp only at hloop
    obtain ⟨m₀, r₀, hs, hR₀, hz, hcv, hv1, hv2, hi₀, hrow₀, ht, htab, hfr⟩ :=
      delta_steps r.remaining m r r₁ v z (le_refl _) hR hd
    have hmore : m₀.i + 1 < m₀.usedBytes.size + 2 := by rw [hfr.used]; omega
    obtain ⟨pc', m', ha⟩ := coding2_arm hR₀ hz (fun _ =>
      ⟨fun _ => hcv.symm ▸ ⟨hv1, hv2⟩, fun h => absurd hmore h⟩)
    obtain ⟨hR', hcase⟩ := exit2_arm hR₀ hz ha
    rcases hcase with ⟨-, -, -, rfl, hrow', hi', hc', ht', htab', hfr'⟩ | ⟨h, -⟩ | ⟨h, -⟩
    swap
    · exact absurd hmore h
    swap
    · exact absurd hmore h
    rw [show v = m'.curr by rw [hc', hcv], show row.push m'.curr.toUInt8 = m'.row by
      rw [hrow', hrow₀, hrow, hc']] at hloop
    obtain ⟨m₁, r₁', hs₁, hR₁, hz₁, hlast, ht₁, htab₁, hfr₁⟩ :=
      ih (k + 1) (by omega) m' r₁ rz c m'.row rowz hR' (by rw [hi', hi₀, hi])
        (by rw [hfr'.used, hfr.used]; exact hu) rfl hloop
    exact ⟨m₁, r₁', Steps.trans hs (.head ha hs₁), hR₁, hz₁, hlast, ht₁.trans (ht'.trans ht),
      htab₁.trans (htab'.trans htab), Fr4.trans hfr (Fr4.trans hfr' hfr₁)⟩

/-- One coding table: from the arm of its first length, the arms read its lengths as a pass of
the loop of `Header.parse` does, up to the arm of the 0 that ends the last. -/
theorem table_steps {size k : Nat} (hsize : 2 ≤ size) {m : State} {r : BitReader}
    {tbls : Array Bzip2.Oracle.Decompress.Huffman.Tables}
    {st : ForInStep (BitReader × Array Bzip2.Oracle.Decompress.Huffman.Tables)}
    (hR : Reads m r) (hu : m.usedBytes.size + 2 = size)
    (hbody : tableBody size k (r, tbls) = .ok st) :
    ∃ rz tblsz m₀ r₀, st = .yield (rz, tblsz) ∧ Steps .coding1 m .coding2 m₀ ∧ Reads m₀ r₀ ∧
      r₀.readBit = .ok (false, rz) ∧ ¬ m₀.i + 1 < size ∧ m₀.t = m.t ∧ Fr4 m m₀ := by
  unfold tableBody at hbody
  obtain ⟨⟨x, r₁⟩, h5, hbody⟩ := ok_inv hbody
  obtain ⟨⟨r₂, c, row⟩, hlen, hbody⟩ := ok_inv hbody
  cases hbody
  dsimp only at h5 hlen
  obtain ⟨s', rfl⟩ : ∃ s', size = s' + 1 := ⟨size - 1, by omega⟩
  rw [forIn_range] at hlen
  have hx : 1 ≤ x.toNat ∧ x.toNat ≤ 20 := by
    have h := hlen
    rw [List.range'_succ, List.forIn_cons] at h
    obtain ⟨_, hb, -⟩ := ok_inv h
    unfold lenBody at hb
    obtain ⟨⟨_, _, _⟩, hd, -⟩ := ok_inv hb
    exact delta_range hd
  obtain ⟨bb, bl, p, hgb, hR₁⟩ := getBits_reads .coding1 (by omega) hR h5
  have ha : Arm .coding1 m .coding2 { m with
      pc := .coding1, bsBuff := bb, bsLive := bl, pos := p, curr := x.toNat, i := 0,
      row := #[] } := by
    unfold Arm
    simp only [Parser.arm]
    rw [Bzip2.Proofs.StreamInvariance.Machine.Fill.run_bind, hgb]
    simp only [run_bind, run_modify, Parser.codingCheck, run_gets]
    rw [ite_eq_right (length_ok hx.1 hx.2)]
    rfl
  obtain ⟨m₀, r₀, hs, hR₀, hz, hlast, ht₀, -, hfr⟩ :=
    lengths_steps (s' + 1) s' 0 (by omega) _ r₁ r₂ c #[] row
      (hR₁.congr (m' := { m with
        pc := .coding1, bsBuff := bb, bsLive := bl, pos := p, curr := x.toNat, i := 0,
        row := #[] }) rfl rfl rfl rfl rfl) rfl hu rfl hlen
  exact ⟨r₂, _, m₀, r₀, rfl, .head ha hs, hR₀, hz, hlast, ht₀,
    Fr4.trans (by exact ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl, rfl⟩) hfr⟩

/-- The coding tables: from the arm of the first length of the table `k`, the arms read them as
the loop of `Header.parse` does and go on at the first symbol. -/
theorem tables_steps (g size : Nat) (hsize : 2 ≤ size) :
    ∀ (n k : Nat), k + n + 1 = g → ∀ (m : State) (r rz : BitReader)
      (tbls tblsz : Array Bzip2.Oracle.Decompress.Huffman.Tables),
      Reads m r → m.t = k → m.nGroups = g → m.usedBytes.size + 2 = size → 0 < m.nSelectors →
      forIn (List.range' k (n + 1)) (r, tbls) (tableBody size) = .ok (rz, tblsz) →
      ∃ m₀, Steps .coding1 m .mtf1 m₀ := by
  intro n
  induction n with
  | zero =>
    intro k hk m r rz tbls tblsz hR ht hg hu hns hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, -⟩ := ok_inv hloop
    obtain ⟨r₁, tbls₁, m₀, r₀, -, hs, hR₀, hz, hlast, ht₀, hfr⟩ :=
      table_steps hsize hR hu hbody
    have hlast' : ¬ m₀.i + 1 < m₀.usedBytes.size + 2 := by rw [hfr.used, hu]; exact hlast
    have hsel : 0 < m₀.nSelectors := by rw [hfr.nSel]; exact hns
    obtain ⟨pc', m', ha⟩ := coding2_arm hR₀ hz (fun _ =>
      ⟨fun h => absurd h hlast', fun _ _ => hsel⟩)
    obtain ⟨-, hcase⟩ := exit2_arm hR₀ hz ha
    rcases hcase with ⟨h, -⟩ | ⟨-, hmore, -⟩ | ⟨-, -, -, rfl, -⟩
    · exact absurd h hlast'
    · rw [ht₀, hfr.groups] at hmore
      omega
    · exact ⟨m', Steps.trans hs (.head ha (.refl _ _))⟩
  | succ n ih =>
    intro k hk m r rz tbls tblsz hR ht hg hu hns hloop
    rw [List.range'_succ, List.forIn_cons] at hloop
    obtain ⟨s, hbody, hloop⟩ := ok_inv hloop
    obtain ⟨r₁, tbls₁, m₀, r₀, rfl, hs, hR₀, hz, hlast, ht₀, hfr⟩ :=
      table_steps hsize hR hu hbody
    dsimp only at hloop
    have hlast' : ¬ m₀.i + 1 < m₀.usedBytes.size + 2 := by rw [hfr.used, hu]; exact hlast
    have hsel : 0 < m₀.nSelectors := by rw [hfr.nSel]; exact hns
    have hmore : m₀.t + 1 < m₀.nGroups := by rw [ht₀, hfr.groups]; omega
    obtain ⟨pc', m', ha⟩ := coding2_arm hR₀ hz (fun _ =>
      ⟨fun h => absurd h hlast', fun _ h => absurd hmore h⟩)
    obtain ⟨hR', hcase⟩ := exit2_arm hR₀ hz ha
    rcases hcase with ⟨h, -⟩ | ⟨-, -, rfl, -, ht', hfr'⟩ | ⟨-, h, -⟩
    · exact absurd h hlast'
    swap
    · exact absurd hmore h
    have hF : Fr4 m m' := Fr4.trans hfr hfr'
    obtain ⟨m₁, hs₁⟩ := ih (k + 1) (by omega) m' r₁ rz tbls₁ tblsz hR'
      (by rw [ht', ht₀, ht]) (by rw [hF.groups]; exact hg) (by rw [hF.used]; exact hu)
      (by rw [hF.nSel]; exact hns) hloop
    exact ⟨m₁, Steps.trans hs (.head ha hs₁)⟩

end Bzip2.Proofs.Stdio.Accept.Tables
