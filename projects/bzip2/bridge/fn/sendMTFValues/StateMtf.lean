import fn.sendMTFValues.StateFrame

/-!
# `sendMTFValues`: one trip of the `selectorMtf` loop (`compress.c:465-477`)

`mtf_trip`: with the move-to-front list `order` of the tables in `pos`, one trip for selector `i`
finds `order.idxOf selector[i]`, stores it in `selectorMtf[i]`, moves the selector to the front of
`pos`, and is back at the loop's test with `i + 1`. `positions` (the Oracle's proofs, which
`Coded` uses) is the same step, repeated.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- The index of the first `a` in `l` is at most that of any `a`. -/
private theorem idxOf_le_of_getElem {l : List Nat} {a j : Nat} (hj : j < l.length)
    (h : l[j]! = a) : l.idxOf a ≤ j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x l ih =>
    rw [List.idxOf_cons]
    by_cases hx : x = a
    · simp [hx]
    · rcases j with - | j
      · exact absurd h hx
      · have := ih (j := j) (by simpa using hj) h
        simp [hx]
        omega

/-- Moving `a` to the front, element by element. -/
private theorem moveToFront_getElem (l : List Nat) (a k : Nat) (ha : a ∈ l) (hk : k < l.length) :
    (a :: l.erase a)[k]! =
      if k = 0 then a else if k ≤ l.idxOf a then l[k - 1]! else l[k]! := by
  induction l generalizing k with
  | nil => simp at ha
  | cons x l ih =>
    rcases k with - | k
    · simp
    · have hk' : k < l.length := by simpa using hk
      by_cases hx : x = a
      · subst hx
        simp
      · have ha' : a ∈ l := by simpa [Ne.symm hx] using ha
        have e : (x :: l).erase a = x :: l.erase a := by
          rw [List.erase_cons_tail (by simpa using hx)]
        have i : (x :: l).idxOf a = l.idxOf a + 1 := by
          rw [List.idxOf_cons]; simp [hx]
        rw [e, i]
        rcases k with - | k
        · simp
        · have := ih (k + 1) ha' hk'
          simp only [List.getElem!_cons_succ, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_one_sub_one, Nat.add_le_add_iff_right] at this ⊢
          exact this

/-- Table numbers are bytes: two that fit are equal when their bytes are. -/
private theorem byte_ne (a b : Nat) (ha : a < 256) (hb : b < 256) :
    ((BitVec.ofNat 8 a).setWidth 32 != (BitVec.ofNat 8 b).setWidth 32) = decide (a ≠ b) := by
  by_cases h : a = b
  · simp [h]
  · have : (BitVec.ofNat 8 a).setWidth 32 ≠ (BitVec.ofNat 8 b).setWidth 32 := by
      intro e
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_setWidth] at this
      omega
    rw [decide_eq_true h]
    exact bne_iff_ne.mpr this

section
variable (E : Env) (c : Call) (st : Nat)

/-- The test of the loop over the selectors (`compress.c:465`), at selector `i`. -/
def mtfHead (i : Nat) : Label :=
  .bb2128 (BitVec.ofNat 32 i) (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
    (BitVec.ofNat 32 c.nSelectors)

/-- The test of the search (`compress.c:469`), holding `tmp` and `j`. -/
private def mtfSearch (i j : Nat) (tmp sel : BitVec 8) : Label :=
  .bb2138 tmp (BitVec.ofNat 32 j) (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
    (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i) sel

private def mtfFound (i j : Nat) (tmp : BitVec 8) : Label :=
  .bb2149 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
    (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
    (BitVec.ofNat 32 i) tmp (BitVec.ofNat 32 j)

/-- The search (`compress.c:469-475`): at step `j` the entries `1 .. j` of `pos` hold the ones
before them in `order`, `tmp` holds `order[j]`, and `sel` is not among the first `j`. -/
private theorem search (i : Nat) (order : List Nat) (sel : Nat) (hg : order.length = c.nGroups)
    (hb : ∀ k < c.nGroups, order[k]! < 256) (hsel : sel ∈ order) (hsel' : sel < 256) :
    ∀ n j, j + n = order.idxOf sel → ∀ m : Mem, Obj8 m (st + 2) 6 →
      (∀ k < c.nGroups, (bytesOf m (st + 2))[k]! =
        .val (BitVec.ofNat 8 (if 1 ≤ k ∧ k ≤ j then order[k - 1]! else order[k]!))) →
      ∃ m', Reach E (2 * n + 1)
          (mtfSearch c st i j (BitVec.ofNat 8 order[j]!) (BitVec.ofNat 8 sel)) m
          (mtfFound c st i (order.idxOf sel) (BitVec.ofNat 8 sel)) m' ∧
        Unchanged (fun b k => b = st + 2 ∧ k < c.nGroups) m m' ∧
        ∀ k < c.nGroups, (bytesOf m' (st + 2))[k]! =
          .val (BitVec.ofNat 8
            (if 1 ≤ k ∧ k ≤ order.idxOf sel then order[k - 1]! else order[k]!)) := by
  have hg6 := (nGroups_bounds c).2
  have hidx : order.idxOf sel < c.nGroups := hg ▸ List.idxOf_lt_length_of_mem hsel
  have hat : order[order.idxOf sel]! = sel := by
    rw [getElem!_pos order _ (by omega)]
    exact List.getElem_idxOf _
  intro n
  induction n with
  | zero =>
    intro j hj m _ hpos
    have e : j = order.idxOf sel := by omega
    refine ⟨m, Reach.block ?_, Unchanged.refl _ _, fun k hk => e ▸ hpos k hk⟩
    simp only [step, mtfSearch, mtfFound, bb2138, run_bind, run_pure, bits_simp, Bits.run_branch,
      e, hat, byte_ne sel sel hsel' hsel', ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
    intro j hj m hm hpos
    have hjlt : j < order.idxOf sel := by omega
    have hjg : j + 1 < c.nGroups := by omega
    have hne : order[j]! ≠ sel := by
      intro e
      have := idxOf_le_of_getElem (by omega : j < order.length) e
      omega
    have hnext : (bytesOf m (st + 2))[j + 1]! = .val (BitVec.ofNat 8 order[j + 1]!) := by
      rw [hpos (j + 1) hjg, if_neg (by omega)]
    obtain ⟨m1, s1, u1, r1⟩ := store_8 hm (j + 1) (BitVec.ofNat 8 order[j]!) (by omega)
    have pos1 : ∀ k < c.nGroups, (bytesOf m1 (st + 2))[k]! =
        .val (BitVec.ofNat 8
          (if 1 ≤ k ∧ k ≤ j + 1 then order[k - 1]! else order[k]!)) := by
      intro k hk
      by_cases e : k = j + 1
      · subst e
        rw [r1, if_pos (by omega), Nat.add_sub_cancel]
      · rw [u1.byte hm.lt (by omega), hpos k hk]
        have : (1 ≤ k ∧ k ≤ j) ↔ (1 ≤ k ∧ k ≤ j + 1) := by omega
        simp only [this]
    obtain ⟨m', r, u, f⟩ := ih (j + 1) (by omega) m1 (u1.obj8 hm) pos1
    have h1 : Reach E 1 (mtfSearch c st i j (BitVec.ofNat 8 order[j]!) (BitVec.ofNat 8 sel)) m
        (.bb2142 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i) (BitVec.ofNat 8 sel)
          (BitVec.ofNat 8 order[j]!) (BitVec.ofNat 32 j)) m := by
      refine Reach.block ?_
      simp only [step, mtfSearch, bb2138, run_bind, run_pure, bits_simp, Bits.run_branch,
        byte_ne sel order[j]! hsel' (hb j (by omega)), ne_eq, Ne.symm hne, not_false_eq_true,
        decide_true, ↓reduceIte]
    have h2 : Reach E 1 (.bb2142 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i) (BitVec.ofNat 8 sel)
          (BitVec.ofNat 8 order[j]!) (BitVec.ofNat 32 j)) m
        (mtfSearch c st i (j + 1) (BitVec.ofNat 8 order[j + 1]!) (BitVec.ofNat 8 sel)) m1 := by
      refine Reach.block ?_
      have g1 : (gep (.mem (st + 2 : Nat) 0) [((j + 1 : Nat) : Int)]).run m =
          .ok (.mem (st + 2) (j + 1 : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; omega
      have l1 : (load 8 (.mem (st + 2) (j + 1 : Nat)) 1).run m =
          .ok (Bits.ofBitVec (BitVec.ofNat 8 order[j + 1]!), m) :=
        load_8 hm _ _ (by omega) hnext
      simp only [step, bb2142, mtfSearch, run_bind, run_pure, bits_simp, inc32 j (by omega),
        idx32 (j + 1) (by omega), g1, l1, s1]
    refine ⟨m', ?_, (u1.mono ?_).trans u, f⟩
    · rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
      exact (h1.trans h2).trans r
    · rintro b k ⟨e1, e2⟩; exact ⟨e1, by omega⟩

end

/-- **One trip of the `selectorMtf` loop** (`compress.c:465-477`): at a cut's facts, with the
move-to-front list `order` (the `nGroups` table numbers, in `pos`) and `selector[i] = sel`, the
run from the loop's test at `i < nSelectors` comes back to it at `i + 1` after
`2 * order.idxOf sel + 4` blocks, with `sel` moved to the front of `pos` and
`selectorMtf[i] = order.idxOf sel`, and nothing but these changed. -/
theorem mtf_trip (E : Env) (c : Call) (st : Nat) (m : Mem) (h : AtCut E c st m) (i : Nat)
    (hi : i < c.nSelectors) (order : List Nat) (sel : Nat) (hg : order.length = c.nGroups)
    (hb : ∀ k < c.nGroups, order[k]! < 256) (hsel : sel ∈ order)
    (hsel' : (bytesOf m c.sb)[c.so + 1704 + i]! = .val (BitVec.ofNat 8 sel))
    (hpos : ∀ k < c.nGroups, (bytesOf m (st + 2))[k]! = .val (BitVec.ofNat 8 order[k]!)) :
    ∃ m', Reach E (2 * order.idxOf sel + 4) (mtfHead c st i) m (mtfHead c st (i + 1)) m' ∧
      Unchanged (fun b k => (b = st + 2 ∧ k < c.nGroups) ∨
        (b = c.sb ∧ k = c.so + 19706 + i)) m m' ∧ AtCut E c st m' ∧
      (∀ k < c.nGroups,
        (bytesOf m' (st + 2))[k]! = .val (BitVec.ofNat 8 (sel :: order.erase sel)[k]!)) ∧
      (bytesOf m' c.sb)[c.so + 19706 + i]! = .val (BitVec.ofNat 8 (order.idxOf sel)) := by
  have H := h.hyps
  have hg6 := nGroups_bounds c
  have hn := H.nMTF_le
  have hns : c.nSelectors ≤ 18002 := by unfold Call.nSelectors; omega
  have hsb := h.locals.s_lt
  have hvb := h.locals.v_lt
  have hzb := h.locals.z_lt
  have hidx : order.idxOf sel < c.nGroups := hg ▸ List.idxOf_lt_length_of_mem hsel
  have hsel256 : sel < 256 := by
    have := hb _ hidx
    rwa [getElem!_pos order _ (by omega), List.getElem_idxOf] at this
  have hposobj : Obj8 m (st + 2) 6 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.pos
    exact ⟨o, ho, hl, hw, by omega⟩
  obtain ⟨m1, r, u, f⟩ := search E c st i order sel hg hb hsel hsel256 (order.idxOf sel) 0
    (by omega) m hposobj (fun k hk => by rw [hpos k hk, if_neg (by omega)])
  have h1 : Reach E 1 (mtfHead c st i) m
      (.bb2130 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors)
        (BitVec.ofNat 32 i)) m := by
    refine Reach.block ?_
    simp only [step, mtfHead, bb2128, run_bind, br_slt i c.nSelectors (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure]
  have h2 : Reach E 1 (.bb2130 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i)) m
      (mtfSearch c st i 0 (BitVec.ofNat 8 order[0]!) (BitVec.ofNat 8 sel)) m := by
    refine Reach.block ?_
    have g1 : (gep (.mem c.sb c.so) [1704]).run m = .ok (.mem c.sb (c.so + 1704 : Nat), m) := by
      exact_mod_cast gep1 H.s_obj c.so 1704 (by omega) (by omega) (by omega) (by omega)
    have g2 : (gep (.mem c.sb (c.so + 1704 : Nat)) [(i : Int)]).run m =
        .ok (.mem c.sb (c.so + 1704 + i : Nat), m) := by
      rw [gep1 H.s_obj _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3
    have l1 : (load 8 (.mem c.sb (c.so + 1704 + i : Nat)) 1).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 sel), m) :=
      load_8 H.s_obj _ _ (by omega) hsel'
    have z : (Bits.index (Bits.ofBitVec (BitVec.signExtend 64 (0 : BitVec 32)))).run m =
        .ok (0, m) := idx32 0 (by omega) m
    have g3 : (gep (.mem (st + 2 : Nat) 0) [(0 : Int)]).run m =
        .ok (.mem (st + 2) (0 : Nat), m) := by
      rw [gep1 hposobj _ _ (by omega) (by omega) (by omega) (by omega)]
      rfl
    have l2 : (load 8 (.mem (st + 2) (0 : Nat)) 1).run m =
        .ok (Bits.ofBitVec (BitVec.ofNat 8 order[0]!), m) :=
      load_8 hposobj _ _ (by omega) (hpos 0 (by omega))
    simp only [step, bb2130, mtfSearch, run_bind, run_pure, bits_simp, g1, g2, l1, z, g3, l2,
      idx32 i (by omega)]
    rfl
  obtain ⟨m2, s2, u2, r2⟩ := store_8 (u.obj8 hposobj) 0 (BitVec.ofNat 8 sel) (by omega)
  have s_obj1 := u.obj8 H.s_obj
  obtain ⟨m3, s3, u3, r3⟩ := store_8 (u2.obj8 s_obj1) (c.so + 19706 + i)
    (BitVec.ofNat 8 (order.idxOf sel)) (by omega)
  have h3 : Reach E 1 (mtfFound c st i (order.idxOf sel) (BitVec.ofNat 8 sel)) m1
      (mtfHead c st (i + 1)) m3 := by
    refine Reach.block ?_
    have g1 : (gep (.mem (st + 2 : Nat) 0) []).run m1 = .ok (.mem (st + 2 : Nat) (0 : Nat), m1) :=
      gep0 (u.obj8 hposobj) 0 (by omega) (by omega)
    have g2 : (gep (.mem c.sb c.so) [19706]).run m2 =
        .ok (.mem c.sb (c.so + 19706 : Nat), m2) := by
      exact_mod_cast gep1 (u2.obj8 s_obj1) c.so 19706 (by omega) (by omega) (by omega) (by omega)
    have g3 : (gep (.mem c.sb (c.so + 19706 : Nat)) [(i : Int)]).run m2 =
        .ok (.mem c.sb (c.so + 19706 + i : Nat), m2) := by
      rw [gep1 (u2.obj8 s_obj1) _ _ (by omega) (by omega) (by omega) (by omega)]
      congr 3
    have e8 : (BitVec.ofNat 32 (order.idxOf sel)).setWidth 8 =
        BitVec.ofNat 8 (order.idxOf sel) := by
      apply BitVec.eq_of_toNat_eq
      simp
    have s2' : (store (Bits.ofBitVec (BitVec.ofNat 8 sel))
        (.mem (st + 2 : Nat) (0 : Nat)) 1).run m1 = .ok ((), m2) := s2
    simp only [step, mtfFound, mtfHead, bb2149, run_bind, run_pure, bits_simp, g1, s2', g2, g3, e8,
      s3, idx32 i (by omega), inc32 i (by omega)]
  have u' : Unchanged (fun b k => (b = st + 2 ∧ k < c.nGroups) ∨
      (b = c.sb ∧ k = c.so + 19706 + i)) m m3 :=
    ((u.mono fun _ _ e => Or.inl e).trans
      (u2.mono fun _ _ e => Or.inl ⟨e.1, by omega⟩)).trans (u3.mono fun _ _ e => Or.inr e)
  refine ⟨m3, ?_, u', ?_, ?_, r3⟩
  · rw [show 2 * order.idxOf sel + 4 = 1 + 1 + (2 * order.idxOf sel + 1) + 1 by omega]
    exact ((h1.trans h2).trans r).trans h3
  · refine h.unchanged u' (fun k hk e => ?_) (fun k e => ?_) (fun k _ _ e => ?_)
    · have := H.v_ne
      unfold ReadByte at hk
      omega
    · have := H.v_ne
      omega
    · have := H.z_ne
      omega
  · intro k hk
    rw [moveToFront_getElem order sel k hsel (by omega)]
    have hpos2 : (st + 2) < m2.size := (u2.obj8 (u.obj8 hposobj)).lt
    rw [u3.byte hpos2 (by omega)]
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl]
      exact r2
    · rw [u2.byte (u.obj8 hposobj).lt (by omega), f k hk, if_neg hk0]
      by_cases h1 : k ≤ order.idxOf sel
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

end Bzip2.Bridge.Fn.sendMTFValues
