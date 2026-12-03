import Bzip2.Proofs.StreamInvariance.Header.Block.Defs
import Bzip2.Proofs.StreamInvariance.Header.Step
import Bzip2.Proofs.StreamInvariance.Header.Bits

/-!
# Stream invariance, block header: the selectors

The arms `selector1`, `selector2` and `selector3` (`decompress.c:286-320`) read the number of
tables, the number of selectors, and each selector in unary, as `Header.parse` does
(`unary_loop`, `sel_loop`, `sel_stage`); and the arm of the last selector undoes their
move-to-front code, as `Header.parse` does after its loop (`undoMtf_eq`).
-/

namespace Bzip2.Proofs.StreamInvariance.Header.Block.Sel

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.StreamInvariance.Machine
  Bzip2.Proofs.StreamInvariance.Header.Arms Bzip2.Proofs.StreamInvariance.Header.Step
  Bzip2.Proofs.StreamInvariance.Header.Bits Bzip2.Proofs.StreamInvariance.Header.Block.Defs

/-! ### One selector in unary -/

/-- A 0 ends a selector in unary, at the count `j`. -/
theorem unary_zero {g j : Nat} {r r' : BitReader} (h : r.readBit = .ok (false, r')) :
    forIn Lean.Loop.mk (r, j, true) (unaryBody g) = .ok (r', j, false) := by
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  simp only [unaryBody, h, bind, Except.bind, pure, Except.pure, Bool.false_eq_true,
    ↓reduceIte]
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  simp only [unaryBody, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]

/-- A 1 counts up in the unary code of a selector, below the number of tables. -/
theorem unary_one {g j : Nat} {r r' : BitReader} (h : r.readBit = .ok (true, r'))
    (hj : j + 1 < g) :
    forIn Lean.Loop.mk (r, j, true) (unaryBody g) =
      forIn Lean.Loop.mk (r', j + 1, true) (unaryBody g) := by
  rw [Bzip2.Proofs.Decompress.Read.forIn_loop]
  have : ¬ j + 1 ≥ g := by omega
  simp only [unaryBody, h, bind, Except.bind, pure, Except.pure, ↓reduceIte, this]

/-- The `while` loop that reads a selector in unary (`decompress.c:293-298`): from the arm of the
count `m.j`, the arms read the 1s as the loop of `Header.parse` does, and the state returned is
the one of the arm of the 0 that ends the selector (the caller runs that arm: `rx` is the reader
it reads, `rx'` the one after). -/
theorem unary_loop {m₁ : State} :
    ∀ (fuel : Nat) (m : State) (r : BitReader),
      Reads m r → m.j < m.nGroups → m.nGroups ≤ m.j + fuel → HS .selector3 m .mtf1 m₁ →
      ∃ (mx : State) (rx rx' : BitReader) (v : Nat),
        forIn Lean.Loop.mk (r, m.j, true) (unaryBody m.nGroups) = .ok (rx', v, false) ∧
        rx.readBit = .ok (false, rx') ∧ Reads mx rx ∧ HS .selector3 mx .mtf1 m₁ ∧
        mx.j = v ∧ v < m.nGroups ∧ mx.i = m.i ∧ mx.nGroups = m.nGroups ∧
        mx.nSelectors = m.nSelectors ∧ mx.selectorMtf = m.selectorMtf ∧ Fr3 m mx := by
  intro fuel
  induction fuel with
  | zero => intro m r hR hj hf hs; omega
  | succ fuel ih =>
    intro m r hR hj hf hs
    obtain ⟨pc₁, m', ha, hs'⟩ := hs_step hs (by intro h; cases h)
    obtain ⟨v, r', bb, bl, p, hr, hR', hcase⟩ := arm_selector3 hR ha
    obtain ⟨hrb, hv01⟩ := readBit_of_readBits hr
    rcases hcase with ⟨hv0, -, -, -⟩ | ⟨hv0, -, -, -⟩ | ⟨hvne, hjn, hpc, hm'⟩
    · have hb : (v == 1) = false := by simp [hv0]
      rw [hb] at hrb
      exact ⟨m, r, r', m.j, unary_zero hrb, hrb, hR, hs, rfl, hj, rfl, rfl, rfl, rfl, Fr3.refl m⟩
    · have hb : (v == 1) = false := by simp [hv0]
      rw [hb] at hrb
      exact ⟨m, r, r', m.j, unary_zero hrb, hrb, hR, hs, rfl, hj, rfl, rfl, rfl, rfl, Fr3.refl m⟩
    · have hv1 : v = 1 := by
        rcases hv01 with h | h
        · exact absurd h hvne
        · exact h
      have hb : (v == 1) = true := by simp [hv1]
      rw [hb] at hrb
      subst hpc
      subst hm'
      obtain ⟨mx, rx, rx', w, hloop, hrb', hRx, hsx, hjw, hwg, hi, hgr, hns, hsm, hfr⟩ :=
        ih _ r' hR' (by show m.j + 1 < m.nGroups; exact hjn)
          (by show m.nGroups ≤ m.j + 1 + fuel; omega) hs'
      refine ⟨mx, rx, rx', w, ?_, hrb', hRx, hsx, hjw, hwg, hi, hgr, hns, hsm,
        Fr3.trans (by exact ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩) hfr⟩
      rw [unary_one hrb hjn]
      exact hloop

/-- The arm of the 0 that ends a selector's unary code (`decompress.c:299-320`): the selector is
kept if fewer than `BZ_MAX_SELECTORS` are; after the last one the tables are next, with the
selectors' move-to-front code undone. -/
theorem exit_arm {m : State} {r r' : BitReader} (hR : Reads m r)
    (hb : r.readBit = .ok (false, r')) {pc' : Pc} {m' : State} (h : Arm .selector3 m pc' m') :
    Reads m' r' ∧
      ((m.i + 1 < m.nSelectors ∧ pc' = .selector3 ∧ m'.i = m.i + 1 ∧ m'.j = 0 ∧
        m'.selectorMtf =
          (if m.i < Parser.maxSelectors then m.selectorMtf.push m.j else m.selectorMtf) ∧
        m'.nGroups = m.nGroups ∧ m'.nSelectors = m.nSelectors ∧ Fr3 m m') ∨
       (¬ m.i + 1 < m.nSelectors ∧ pc' = .coding1 ∧
        m'.selector = Parser.undoMtf m.nGroups
          (if m.i < Parser.maxSelectors then m.selectorMtf.push m.j else m.selectorMtf) ∧
        m'.nSelectors = min m.nSelectors Parser.maxSelectors ∧ m'.t = 0 ∧ m'.tables = #[] ∧
        m'.nGroups = m.nGroups ∧ Fr3 m m')) := by
  obtain ⟨v, r₂, bb, bl, p, hr, hR', hcase⟩ := arm_selector3 hR h
  obtain ⟨hrb, hv01⟩ := readBit_of_readBits hr
  have hbr := hb.symm.trans hrb
  have hbr' : false = (v == 1) ∧ r' = r₂ := by simpa using hbr
  obtain ⟨hv, rfl⟩ := hbr'
  rcases hcase with ⟨hv0, hi, hpc, hm'⟩ | ⟨hv0, hi, hpc, hm'⟩ | ⟨hvne, -, -, -⟩
  · subst hm'
    exact ⟨hR', Or.inl ⟨hi, hpc, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩
  · subst hm'
    exact ⟨hR', Or.inr ⟨hi, hpc, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩⟩⟩
  · exfalso
    rcases hv01 with h | h
    · exact hvne h
    · simp [h] at hv

/-! ### The loop over the selectors -/

/-- The two limits on the selectors are the same. -/
theorem maxSelectors_eq : Parser.maxSelectors = Decompress.Header.maxSelectors := rfl

/-- One selector (`decompress.c:291-320`): from the arm of its first bit, the arms read it as the
body of the loop of `Header.parse` does, and go on at the next selector's arm or, after the last,
at the tables, with the selectors' code undone. -/
theorem sel_iter {m m₁ : State} {r : BitReader} {g k : Nat} {sel : Array Nat}
    (hR : Reads m r) (hi : m.i = k) (hj : m.j = 0) (hg : m.nGroups = g) (h2 : 2 ≤ g)
    (hsm : m.selectorMtf = sel) (hs : HS .selector3 m .mtf1 m₁) :
    ∃ (mx : State) (rx : BitReader) (pcx : Pc) (v : Nat),
      v < g ∧
      selBody g k (r, sel) = .ok (ForInStep.yield (rx,
        if k < Decompress.Header.maxSelectors then sel.push v else sel)) ∧
      Reads mx rx ∧ HS pcx mx .mtf1 m₁ ∧ mx.nGroups = g ∧ Fr3 m mx ∧
      ((k + 1 < m.nSelectors ∧ pcx = .selector3 ∧ mx.i = k + 1 ∧ mx.j = 0 ∧
        mx.selectorMtf = (if k < Decompress.Header.maxSelectors then sel.push v else sel) ∧
        mx.nSelectors = m.nSelectors) ∨
       (¬ k + 1 < m.nSelectors ∧ pcx = .coding1 ∧
        mx.selector = Parser.undoMtf g
          (if k < Decompress.Header.maxSelectors then sel.push v else sel) ∧
        mx.nSelectors = min m.nSelectors Decompress.Header.maxSelectors ∧ mx.t = 0 ∧
        mx.tables = #[])) := by
  obtain ⟨mj, rj, rj', v, hloop, hrb, hRj, hsj, hjv, hvg, hij, hgj, hnj, hsmj, hfrj⟩ :=
    unary_loop m.nGroups m r hR (by omega) (by omega) hs
  rw [hj, hg] at hloop
  obtain ⟨pc₂, m₂, ha₂, hs₂⟩ := hs_step hsj (by intro h; cases h)
  obtain ⟨hR₂, hcase⟩ := exit_arm hRj hrb ha₂
  simp only [hij, hgj, hnj, hjv, hsmj, hi, hsm, hg, maxSelectors_eq] at hcase
  refine ⟨m₂, rj', pc₂, v, by omega, ?_, hR₂, hs₂, ?_, ?_, ?_⟩
  · unfold selBody
    refine ok_bind (a := (rj', v, false)) hloop ?_
    by_cases hk : k < Decompress.Header.maxSelectors
    · simp only [hk, ↓reduceIte]
      rfl
    · simp only [hk, ↓reduceIte]
      rfl
  · rcases hcase with ⟨-, -, -, -, -, h, -⟩ | ⟨-, -, -, -, -, -, h, -⟩ <;> rw [h]
  · rcases hcase with ⟨-, -, -, -, -, -, -, h⟩ | ⟨-, -, -, -, -, -, -, h⟩ <;>
      exact Fr3.trans hfrj h
  · rcases hcase with ⟨h1, h2, h3, h4, h5, -, h7, -⟩ | ⟨h1, h2, h3, h4, h5, h6, -, -⟩
    · exact Or.inl ⟨h1, h2, h3, h4, h5, h7⟩
    · exact Or.inr ⟨h1, h2, h3, h4, h5, h6⟩

/-- The selectors kept are the first `BZ_MAX_SELECTORS` of them. -/
theorem size_sel {sel : Array Nat} {v k M : Nat} (h : sel.size = min k M) :
    (if k < M then sel.push v else sel).size = min (k + 1) M := by
  split
  · simp only [Array.size_push]
    omega
  · omega

/-- The selectors kept are below the number of tables, if the new one is. -/
theorem lt_push {sel : Array Nat} {g v k M : Nat} (hv : v < g) (h : ∀ c ∈ sel.toList, c < g) :
    ∀ c ∈ (if k < M then sel.push v else sel).toList, c < g := by
  split
  · intro c hc
    rw [Array.toList_push, List.mem_append] at hc
    rcases hc with hc | hc
    · exact h c hc
    · rw [List.mem_singleton] at hc
      omega
  · exact h

/-- The loop over the selectors (`decompress.c:291-320`): from the arm of the first bit of the
selector `k`, with the `sel` kept so far (`min k BZ_MAX_SELECTORS` of them, all below the number
of tables `g`), the arms read the selectors as the loop of `Header.parse` over `range' k (n + 1)`
does, and go on at the tables, with the selectors' code undone. -/
theorem sel_loop {m₁ : State} (g cnt : Nat) (h2 : 2 ≤ g) :
    ∀ (n k : Nat), k + n + 1 = cnt → ∀ (m : State) (r : BitReader) (sel : Array Nat),
      Reads m r → m.i = k → m.j = 0 → m.nGroups = g → m.nSelectors = cnt →
      m.selectorMtf = sel → sel.size = min k Decompress.Header.maxSelectors →
      (∀ c ∈ sel.toList, c < g) → HS .selector3 m .mtf1 m₁ →
      ∃ (mx : State) (rx : BitReader) (selx : Array Nat),
        forIn (List.range' k (n + 1)) (r, sel) (selBody g) = .ok (rx, selx) ∧ Reads mx rx ∧
        HS .coding1 mx .mtf1 m₁ ∧ mx.selector = Parser.undoMtf g selx ∧
        mx.nSelectors = min cnt Decompress.Header.maxSelectors ∧ mx.nGroups = g ∧ mx.t = 0 ∧
        mx.tables = #[] ∧ selx.size = min cnt Decompress.Header.maxSelectors ∧
        (∀ c ∈ selx.toList, c < g) ∧ Fr3 m mx := by
  intro n
  induction n with
  | zero =>
    intro k hk m r sel hR hi hj hg hn hsm hsz hlt hs
    obtain ⟨mx, rx, pcx, v, hv, hbody, hRx, hsx, hgx, hfr, hcase⟩ :=
      sel_iter hR hi hj hg h2 hsm hs
    rcases hcase with ⟨hmore, -⟩ | ⟨hlast, hpc, hsel, hns, ht, htab⟩
    · omega
    · subst hpc
      refine ⟨mx, rx, _, ?_, hRx, hsx, hsel, ?_, hgx, ht, htab, ?_, lt_push hv hlt, hfr⟩
      · rw [List.range'_succ, List.forIn_cons, hbody]
        simp only [List.range'_zero, List.forIn_nil, bind, Except.bind, pure, Except.pure]
      · rw [hns, hn]
      · rw [size_sel hsz, show cnt = k + 1 by omega]
  | succ n ih =>
    intro k hk m r sel hR hi hj hg hn hsm hsz hlt hs
    obtain ⟨mx, rx, pcx, v, hv, hbody, hRx, hsx, hgx, hfr, hcase⟩ :=
      sel_iter hR hi hj hg h2 hsm hs
    rcases hcase with ⟨hmore, hpc, hmi, hmj, hmsm, hmns⟩ | ⟨hlast, -⟩
    swap
    · omega
    subst hpc
    obtain ⟨my, ry, sely, hloop, hRy, hsy, hselr, hnsy, hgy, hty, htaby, hszy, hlty, hfry⟩ :=
      ih (k + 1) (by omega) mx rx _ hRx hmi hmj hgx (hmns.trans hn) hmsm (size_sel hsz)
        (lt_push hv hlt) hsx
    refine ⟨my, ry, sely, ?_, hRy, hsy, hselr, hnsy, hgy, hty, htaby, hszy, hlty,
      Fr3.trans hfr hfry⟩
    rw [List.range'_succ, List.forIn_cons, hbody]
    exact hloop

/-! ### The selectors' move-to-front code -/

/-- The parser undoes the selectors' move-to-front code as the specification does, when every
code is below the number of tables. -/
theorem undoMtf_eq (g : Nat) (sel : Array Nat) (hsel : ∀ c ∈ sel.toList, c < g) :
    Parser.undoMtf g sel = (Spec.Format.undoSelectors g sel.toList).toArray := by
  have hid : ∀ {α : Type} (a : α), (pure a : Id α) = a := fun _ => rfl
  simp only [Parser.undoMtf, Id.run, Array.emptyWithCapacity_eq, forIn_range,
    List.forIn_pure_yield_eq_foldl, pure_bind, Array.forIn_pure_yield_eq_foldl]
  simp only [hid]
  apply Array.ext'
  rw [← Array.foldl_toList]
  rw [Bzip2.Proofs.Decompress.Header.mtf_fold g sel.toList hsel (Array.range g) #[]
    (List.range g) [] (by simp) List.nodup_range (by simp) (by simp)]
  rfl

/-- The specification's `undoSelectors` gives as many selectors as it is given codes. -/
theorem undoSelectors_length (g : Nat) (codes : List Nat) :
    (Spec.Format.undoSelectors g codes).length = codes.length := by
  have key : ∀ (codes : List Nat) (st : List Nat × List Nat),
      (codes.foldl (fun (s : List Nat × List Nat) i =>
        (s.1.getD i 0 :: s.1.erase (s.1.getD i 0), s.1.getD i 0 :: s.2)) st).2.length =
        st.2.length + codes.length := by
    intro codes
    induction codes with
    | nil => intro st; simp
    | cons c codes ih =>
      intro st
      simp only [List.foldl_cons, ih, List.length_cons]
      omega
  unfold Spec.Format.undoSelectors
  rw [List.length_reverse]
  simpa using key codes (List.range g, [])

/-! ### The number of tables and the selectors -/

/-- From the arm of the number of tables (`decompress.c:286-320`) to the arm of the first code
length, the arms read the number of tables (two to six), the number of selectors (at least one),
and the selectors as `Header.parse` does, and undo the selectors' code. -/
theorem sel_stage {m m₁ : State} {r : BitReader} (hR : Reads m r)
    (hs : HS .selector1 m .mtf1 m₁) :
    ∃ (mx : State) (r₁ r₂ r₃ : BitReader) (g cnt : UInt32) (sel : Array Nat),
      r.readBits 3 = .ok (g, r₁) ∧ 2 ≤ g.toNat ∧ g.toNat ≤ 6 ∧
      r₁.readBits 15 = .ok (cnt, r₂) ∧ 1 ≤ cnt.toNat ∧
      forIn [:cnt.toNat] (r₂, (#[] : Array Nat)) (selBody g.toNat) = .ok (r₃, sel) ∧
      Reads mx r₃ ∧ HS .coding1 mx .mtf1 m₁ ∧ mx.selector = Parser.undoMtf g.toNat sel ∧
      mx.nSelectors = sel.size ∧ 0 < sel.size ∧ (∀ c ∈ sel.toList, c < g.toNat) ∧
      mx.nGroups = g.toNat ∧ mx.t = 0 ∧ mx.tables = #[] ∧ Fr2 m mx := by
  obtain ⟨pc₁, m₁', ha₁, hs₁⟩ := hs_step hs (by intro h; cases h)
  obtain ⟨v₁, r₁, bb₁, bl₁, p₁, hr₁, hg2, hg6, hpc₁, hm₁', hR₁⟩ := arm_selector1 hR ha₁
  subst hpc₁
  subst hm₁'
  obtain ⟨pc₂, m₂, ha₂, hs₂⟩ := hs_step hs₁ (by intro h; cases h)
  obtain ⟨v₂, r₂, bb₂, bl₂, p₂, hr₂, hc1, hpc₂, hm₂, hR₂⟩ := arm_selector2 hR₁ ha₂
  subst hpc₂
  subst hm₂
  obtain ⟨n, hn⟩ : ∃ n, v₂.toNat = n + 1 := ⟨v₂.toNat - 1, by omega⟩
  obtain ⟨mx, rx, selx, hloop, hRx, hsx, hsel, hns, hgx, htx, htabx, hszx, hltx, hfr⟩ :=
    sel_loop v₁.toNat v₂.toNat (by omega) n 0 (by omega) _ r₂ #[] hR₂ rfl rfl rfl rfl rfl
      (by simp) (fun c hc => by simp at hc) hs₂
  refine ⟨mx, r₁, r₂, rx, v₁, v₂, selx, hr₁, hg2, hg6, hr₂, hc1, ?_, hRx, hsx, hsel,
    hns.trans hszx.symm, ?_, hltx, hgx, htx, htabx,
    Fr2.trans (by exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩) hfr.toFr2⟩
  · rw [forIn_range, hn]
    exact hloop
  · have hM : 0 < Decompress.Header.maxSelectors := by decide
    rw [hszx]
    omega

end Bzip2.Proofs.StreamInvariance.Header.Block.Sel
