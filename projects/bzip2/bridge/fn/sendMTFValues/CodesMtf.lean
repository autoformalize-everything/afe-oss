import fn.sendMTFValues.StateMtf

/-!
# `sendMTFValues`: the selectors' move-to-front (`compress.c:461-478`)

`codes_mtf`: from `bb2118`, the block after assertion 3003, the fill of `pos`
(`compress.c:464`) and the loop over the selectors (`compress.c:465-477`, one `mtf_trip` each)
reach the loop over the tables (`compress.c:481`), with `selectorMtf` holding
`selectorPositions`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Selectors (positions)

section
variable (E : Env) (c : Call) (st : Nat)

/-- The test of the fill of `pos` (`compress.c:464`), at `i`. -/
private def posHead (i : Nat) : Label :=
  .bb2119 (BitVec.ofNat 32 i) (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
    (BitVec.ofNat 32 c.nSelectors)

/-- The fill of `pos` (`compress.c:464`): from `i`, with `pos[k] = k` below `i`, the loop leaves
`pos[k] = k` for every table and goes to the loop over the selectors. -/
private theorem pos_loop : ∀ n i, i + n = c.nGroups → ∀ m : Mem, Obj8 m (st + 2) 6 →
    (∀ k < i, (bytesOf m (st + 2))[k]! = .val (BitVec.ofNat 8 k)) →
    ∃ m', Reach E (2 * n + 1) (posHead c st i) m (mtfHead c st 0) m' ∧
      Unchanged (fun b _ => b = st + 2) m m' ∧
      ∀ k < c.nGroups, (bytesOf m' (st + 2))[k]! = .val (BitVec.ofNat 8 k) := by
  have hg6 := (nGroups_bounds c).2
  intro n
  induction n with
  | zero =>
    intro i hi m _ hpos
    refine ⟨m, Reach.block ?_, Unchanged.refl _ _, fun k hk => hpos k (by omega)⟩
    have z : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl
    simp only [step, posHead, mtfHead, bb2119, run_bind,
      br_slt i c.nGroups (by omega) (by omega), show ¬ i < c.nGroups by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure, z]
  | succ n ih =>
    intro i hi m hm hpos
    obtain ⟨m1, s1, u1, r1⟩ := store_8 hm i (BitVec.ofNat 8 i) (by omega)
    obtain ⟨m', r, u, f⟩ := ih (i + 1) (by omega) m1 (u1.obj8 hm) (by
      intro k hk
      by_cases e : k = i
      · subst e; exact r1
      · rw [u1.byte hm.lt (by omega)]
        exact hpos k (by omega))
    have h1 : Reach E 1 (posHead c st i) m
        (.bb2121 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i)) m := by
      refine Reach.block ?_
      simp only [step, posHead, bb2119, run_bind, br_slt i c.nGroups (by omega) (by omega),
        show i < c.nGroups by omega, decide_true, ↓reduceIte, run_pure]
    have h2 : Reach E 1 (.bb2121 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
          (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors) (BitVec.ofNat 32 i)) m
        (posHead c st (i + 1)) m1 := by
      refine Reach.block ?_
      have g1 : (gep (.mem (st + 2 : Nat) 0) [(i : Int)]).run m =
          .ok (.mem (st + 2) (i : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; omega
      have e8 : (BitVec.ofNat 32 i).setWidth 8 = BitVec.ofNat 8 i := by
        apply BitVec.eq_of_toNat_eq
        simp
      simp only [step, bb2121, posHead, run_bind, run_pure, bits_simp, idx32 i (by omega), g1,
        e8, s1, inc32 i (by omega)]
    refine ⟨m', ?_, (u1.mono fun _ _ e => e.1).trans u, f⟩
    rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
    exact (h1.trans h2).trans r

/-- The loop over the selectors (`compress.c:465-477`) from selector `i`, with the move-to-front
list `order` in `pos` and `suf` the selectors still to come: it writes `positions order suf` to
`selectorMtf` from `i` on. -/
private theorem sel_loop : ∀ (suf : List Nat) (i : Nat), i + suf.length = c.nSelectors →
    ∀ (order : List Nat) (m : Mem), AtCut E c st m → order.length = c.nGroups →
    (∀ x ∈ order, x < c.nGroups) → (∀ x < c.nGroups, x ∈ order) → (∀ x ∈ suf, x < c.nGroups) →
    (∀ j < suf.length,
      (bytesOf m c.sb)[c.so + 1704 + i + j]! = .val (BitVec.ofNat 8 suf[j]!)) →
    (∀ k < c.nGroups, (bytesOf m (st + 2))[k]! = .val (BitVec.ofNat 8 order[k]!)) →
    ∃ k ≤ 14 * suf.length, ∃ m',
      Reach E k (mtfHead c st i) m (mtfHead c st c.nSelectors) m' ∧
      Unchanged (fun b k => b = st + 2 ∨
        (b = c.sb ∧ c.so + 19706 + i ≤ k ∧ k < c.so + 19706 + c.nSelectors)) m m' ∧
      ∀ j < suf.length, (bytesOf m' c.sb)[c.so + 19706 + i + j]! =
        .val (BitVec.ofNat 8 (positions order suf)[j]!) := by
  intro suf
  induction suf with
  | nil =>
    intro i hi order m _ _ _ _ _ _ _
    have e : i = c.nSelectors := by simpa using hi
    subst e
    exact ⟨0, by simp, m, Reach.refl _ _ _, Unchanged.refl _ _, fun j hj => by simp at hj⟩
  | cons sel suf ih =>
    intro i hi order m h hlen hlt hall hsuf hsels hpos
    have hg6 := (nGroups_bounds c).2
    have H := h.hyps
    have hn : c.nSelectors ≤ 18002 := by
      have := H.nMTF_le
      unfold Call.nSelectors
      omega
    have hsb := h.locals.s_lt
    rw [List.length_cons] at hi
    have hselg : sel < c.nGroups := hsuf sel (List.mem_cons_self ..)
    have hmem : sel ∈ order := hall sel hselg
    have hidx : order.idxOf sel < c.nGroups := hlen ▸ List.idxOf_lt_length_of_mem hmem
    have hsel0 : (bytesOf m c.sb)[c.so + 1704 + i]! = .val (BitVec.ofNat 8 sel) := by
      simpa using hsels 0 (by simp)
    have hb : ∀ k < c.nGroups, order[k]! < 256 := by
      intro k hk
      have hk' : k < order.length := by omega
      rw [getElem!_pos order k hk']
      have := hlt _ (List.getElem_mem hk')
      omega
    obtain ⟨m1, r1, u1, h1, p1, w1⟩ :=
      mtf_trip E c st m h i (by omega) order sel hlen hb hmem hsel0 hpos
    have hlen' : (sel :: order.erase sel).length = c.nGroups := by
      rw [List.length_cons, List.length_erase_of_mem hmem]
      omega
    obtain ⟨k2, hk2, m2, r2, u2, w2⟩ := ih (i + 1) (by omega) (sel :: order.erase sel) m1 h1
      hlen'
      (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hselg
        · exact hlt x (List.mem_of_mem_erase hx))
      (by
        intro x hx
        by_cases e : x = sel
        · simp [e]
        · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne e).2 (hall x hx)))
      (fun x hx => hsuf x (List.mem_cons_of_mem _ hx))
      (by
        intro j hj
        rw [u1.byte H.s_obj.lt (by omega),
          show c.so + 1704 + (i + 1) + j = c.so + 1704 + i + (j + 1) by omega,
          hsels (j + 1) (by simpa using hj), List.getElem!_cons_succ])
      p1
    refine ⟨2 * order.idxOf sel + 4 + k2, by simp only [List.length_cons]; omega, m2,
      r1.trans r2, ?_, ?_⟩
    · refine (u1.mono ?_).trans (u2.mono ?_)
      · rintro b k (⟨e, -⟩ | ⟨e1, e2⟩)
        · exact Or.inl e
        · exact Or.inr ⟨e1, by omega, by omega⟩
      · rintro b k (e | ⟨e1, e2, e3⟩)
        · exact Or.inl e
        · exact Or.inr ⟨e1, by omega, e3⟩
    · intro j hj
      rw [positions.eq_2]
      rcases j with - | j
      · rw [Nat.add_zero, u2.byte h1.hyps.s_obj.lt (by omega), w1, List.getElem!_cons_zero]
      · rw [show c.so + 19706 + i + (j + 1) = c.so + 19706 + (i + 1) + j by omega,
          w2 j (by simpa using hj), List.getElem!_cons_succ]

/-- **The selectors' move-to-front** (`compress.c:461-478`): from the block after assertion 3003
the run reaches the test of the loop over the tables at `t = 0`, having written only `pos` and
`selectorMtf`, which holds the position of each selector in the move-to-front list. -/
theorem codes_mtf (m : Mem) (h : AtCut E c st m) (hc : Chosen m c) :
    ∃ k ≤ 253000, ∃ m',
      Reach E k
        (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
          (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors)) m
        (.bb2158 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
          (BitVec.ofNat 32 c.nSelectors)) m' ∧
      Unchanged (codeWrites c st) m m' ∧
      ∀ i < c.nSelectors, (bytesOf m' c.sb)[c.so + 19706 + i]! =
        .val (BitVec.ofNat 8 ((selectorPositions c)[i]!)) := by
  have hg6 := (nGroups_bounds c).2
  have H := h.hyps
  have hn : c.nSelectors ≤ 18002 := by
    have := H.nMTF_le
    unfold Call.nSelectors
    omega
  have hsb := h.locals.s_lt
  have hposobj : Obj8 m (st + 2) 6 := by
    obtain ⟨o, ho, hl, hw, -, hs⟩ := h.locals.pos
    exact ⟨o, ho, hl, hw, by omega⟩
  obtain ⟨m1, r1, u1, p1⟩ := pos_loop E c st c.nGroups 0 (by omega) m hposobj
    (fun k hk => absurd hk (by omega))
  have h1 : AtCut E c st m1 := h.of_codeWrites (u1.mono fun _ _ e => Or.inr (Or.inr e))
  have hsize : c.tables.selector.size = c.nSelectors := hc.nSelectors_eq
  have htlen : c.tables.selector.toList.length = c.nSelectors := by simpa using hsize
  have h3006 := (assert_bounds H.toInputs).2.2.2.2.1
  have hsuf : ∀ x ∈ c.tables.selector.toList, x < c.nGroups := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h3006 j (by omega)
    rw [getElem!_pos c.tables.selector j (by omega)] at this
    simpa using this
  obtain ⟨k2, hk2, m2, r2, u2, w2⟩ := sel_loop E c st c.tables.selector.toList 0 (by omega)
    (List.range c.nGroups) m1 h1 (by simp) (by simp) (by simp) hsuf
    (by
      intro j hj
      have hj' : j < c.tables.selector.size := by simpa using hj
      rw [u1.byte H.s_obj.lt (by omega), Nat.add_zero, hc.selector_bytes j (by omega),
        getElem!_pos c.tables.selector j hj', getElem!_pos c.tables.selector.toList j hj]
      simp)
    (by
      intro k hk
      rw [p1 k hk, getElem!_pos (List.range c.nGroups) k (by simpa using hk),
        List.getElem_range])
  have h0 : Reach E 1
      (.bb2118 (.mem c.sb c.so) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
        (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups)
        (BitVec.ofNat 32 c.nSelectors)) m (posHead c st 0) m := by
    refine Reach.block ?_
    rfl
  have h9 : Reach E 1 (mtfHead c st c.nSelectors) m2
      (.bb2158 (BitVec.ofNat 32 0) (.mem c.sb c.so) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
        (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 c.nSelectors))
      m2 := by
    refine Reach.block ?_
    have z : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl
    simp only [step, mtfHead, bb2128, run_bind,
      br_slt c.nSelectors c.nSelectors (by omega) (by omega), Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure, z]
  refine ⟨1 + (2 * c.nGroups + 1) + k2 + 1, by omega, m2, ((h0.trans r1).trans r2).trans h9,
    ?_, ?_⟩
  · refine (u1.mono fun _ _ e => Or.inr (Or.inr e)).trans (u2.mono ?_)
    rintro b k (e | ⟨e1, e2, e3⟩)
    · exact Or.inr (Or.inr e)
    · exact Or.inl ⟨e1, by omega, by omega⟩
  · intro i hi
    have := w2 i (by omega)
    rwa [Nat.add_zero] at this

end

end Bzip2.Bridge.Fn.sendMTFValues
