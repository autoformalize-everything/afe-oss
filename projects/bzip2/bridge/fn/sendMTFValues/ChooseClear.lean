import fn.sendMTFValues.ChooseInit

/-!
# `sendMTFValues`: what each iteration starts with (`compress.c:324-340`)

`clear_run`: from the test of the four iterations (`bb200`, `iter < 4`) the run clears `fave` and
`rfreq` and, with six tables, fills `len_pack`, reaching the loop over the groups (`bb291`) with
`nSelectors = totc = gs = 0`.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops

/-- The head of the loop over the groups of 50 (`compress.c:342`): `k` is `nSelectors`. -/
def groupHead (c : Call) (st : Nat) (iter k totc gs : Nat) : Label :=
  .bb291 (BitVec.ofNat 32 k) (BitVec.ofNat 32 totc) (BitVec.ofNat 32 gs) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

section
variable (E : Env) (c : Call) (st : Nat) (iter : Nat)

private def faveHead (t : Nat) : Label :=
  .bb203 (BitVec.ofNat 32 t) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

private def rowHead (t : Nat) : Label :=
  .bb211 (BitVec.ofNat 32 t) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

private def cellHead (t v : Nat) : Label :=
  .bb214 (BitVec.ofNat 32 v) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)
    (BitVec.ofNat 32 t)

private def packHead (v : Nat) : Label :=
  .bb230 (BitVec.ofNat 32 v) (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

private def lbl227 : Label :=
  .bb227 (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

private def lbl290 : Label :=
  .bb290 (.mem c.sb c.so)
    (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0)
    (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha) (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter)

/-- `compress.c:324`: `fave[t] = 0`. -/
private theorem fave_run :
    ∀ n t, t + n = 6 → ∀ m, AtCut E c st m →
      ∃ m', Run E (2 * n + 1) (faveHead c st iter t) m (rowHead c st iter 0) m' ∧
        Unchanged (fun b i => b = st + 1 ∧ 4 * t ≤ i) m m' ∧
        ∀ j, t ≤ j → j < 6 →
          readBytes (bytesOf m' (st + 1)) (4 * j) 4 = encode 32 (BitVec.ofNat 32 0) := by
  intro n
  induction n with
  | zero =>
    intro t ht m h
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, fun j h1 h2 => by omega⟩
    simp only [step, faveHead, rowHead, bb203, run_bind,
      show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega),
      show ¬ t < 6 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    rfl
  | succ n ih =>
    intro t ht m h
    have hlt : t < 6 := by omega
    have hf := h.fave_obj
    obtain ⟨m1, s1, u1, r1⟩ := store32 hf (4 * t) 4 0 (by omega) (by omega)
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun _ _ ⟨e, _⟩ =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
    have b1 : Run E 1 (faveHead c st iter t) m (.bb205 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 t)) m := by
      refine Run.one ?_
      simp only [step, faveHead, bb203, run_bind,
        show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega),
        hlt, decide_true, ↓reduceIte, run_pure]
    have b2 : Run E 1 (.bb205 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 t)) m
        (faveHead c st iter (t + 1)) m1 := by
      refine Run.one ?_
      have g : (gep (.mem (st + 1 : Nat) 0) [(t : Int) * 4]).run m =
          .ok (.mem (st + 1 : Nat) (4 * t : Nat), m) := by
        rw [gep1 hf _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; push_cast; ring
      simp only [step, faveHead, bb205, run_bind, run_pure, bits_simp,
        idx32 t (by omega), g, s1, inc32 t (by omega)]
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 h1
    refine ⟨m', ((b1.trans b2).trans r).mono (by omega),
      (u1.mono fun _ _ ⟨e, x, _⟩ => ⟨e, x⟩).trans (u.mono fun _ _ ⟨e, x⟩ => ⟨e, by omega⟩),
      fun j h2 h3 => ?_⟩
    rcases Nat.eq_or_lt_of_le h2 with e | hj
    · subst e
      rw [u.read (u1.obj8 hf).lt fun i h4 h5 x => by omega]
      exact r1
    · exact f j hj h3

/-- `compress.c:327-328`, one row: `rfreq[t][v] = 0` for `v < alphaSize`. -/
private theorem cell_run (t : Nat) (ht : t < c.nGroups) :
    ∀ n v, v + n = c.alpha → ∀ m, AtCut E c st m →
      ∃ m', Run E (2 * n + 2) (cellHead c st iter t v) m (rowHead c st iter (t + 1)) m' ∧
        Unchanged (InField c (45448 + 1032 * t + 4 * v) (4 * n)) m m' ∧
        ∀ w, v ≤ w → w < c.alpha →
          readBytes (bytesOf m' c.sb) (c.so + 45448 + 1032 * t + 4 * w) 4 =
            encode 32 (BitVec.ofNat 32 0) := by
  have hg := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro v hv m h
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    refine ⟨m, ?_, Unchanged.refl _ _, fun w h1 h2 => by omega⟩
    have b1 : Run E 1 (cellHead c st iter t v) m (.bb225 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 t)) m := by
      refine Run.one ?_
      simp only [step, cellHead, bb214, run_bind, br_slt v c.alpha (by omega) (by omega),
        show ¬ v < c.alpha by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
    refine b1.trans (Run.one ?_)
    simp only [step, rowHead, bb225, run_bind, run_pure, bits_simp, inc32 t (by omega)]
  | succ n ih =>
    intro v hv m h
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    have so8 := H.s_align
    have vlt : v < c.alpha := by omega
    obtain ⟨m1, s1, u1, r1⟩ := store32 H.s_obj (c.so + 45448 + 1032 * t + 4 * v) 4 0
      (by omega) (by omega)
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun _ _ ⟨e, x, y⟩ =>
      Or.inr (Or.inr (Or.inl ⟨e, by omega, by omega⟩)))
    have b1 : Run E 1 (cellHead c st iter t v) m (.bb216 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 t)
        (BitVec.ofNat 32 v)) m := by
      refine Run.one ?_
      simp only [step, cellHead, bb214, run_bind, br_slt v c.alpha (by omega) (by omega),
        vlt, decide_true, ↓reduceIte, run_pure]
    have b2 : Run E 1 (.bb216 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 t)
        (BitVec.ofNat 32 v)) m (cellHead c st iter t (v + 1)) m1 := by
      refine Run.one ?_
      have g1 : (gep (.mem c.sb c.so) [45448]).run m =
          .ok (.mem c.sb (c.so + 45448 : Nat), m) :=
        gepN H.s_obj _ 45448 _ rfl (by omega)
      have g2 : (gep (.mem c.sb (c.so + 45448 : Nat)) [(t : Int) * 1032]).run m =
          .ok (.mem c.sb (c.so + 45448 + 1032 * t : Nat), m) :=
        gepN H.s_obj _ (1032 * t) _ (by omega) (by omega)
      have g3 : (gep (.mem c.sb (c.so + 45448 + 1032 * t : Nat)) [(v : Int) * 4]).run m =
          .ok (.mem c.sb (c.so + 45448 + 1032 * t + 4 * v : Nat), m) :=
        gepN H.s_obj _ (4 * v) _ (by omega) (by omega)
      simp only [step, cellHead, bb216, run_bind, run_pure, bits_simp, g1,
        idx32 t (by omega), g2, idx32 v (by omega), g3, s1, inc32 v (by omega)]
    obtain ⟨m', r, u, f⟩ := ih (v + 1) (by omega) m1 h1
    refine ⟨m', ((b1.trans b2).trans r).mono (by omega), (u1.mono ?_).trans (u.mono ?_),
      fun w h2 h3 => ?_⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rcases Nat.eq_or_lt_of_le h2 with e | hw
      · subst e
        rw [u.read (u1.obj8 H.s_obj).lt fun i h4 h5 x => by unfold InField at x; omega]
        exact r1
      · exact f w hw h3

/-- `compress.c:326-328`: `rfreq[t][v] = 0` for the `nGroups` tables. -/
private theorem rows_run :
    ∀ n t, t + n = c.nGroups → ∀ m, AtCut E c st m →
      ∃ m', Run E (n * 600 + 1) (rowHead c st iter t) m (lbl227 c st iter) m' ∧
        Unchanged (InField c (45448 + 1032 * t) (1032 * n)) m m' ∧
        ∀ j, t ≤ j → j < c.nGroups → ∀ w < c.alpha,
          readBytes (bytesOf m' c.sb) (c.so + 45448 + 1032 * j + 4 * w) 4 =
            encode 32 (BitVec.ofNat 32 0) := by
  have hg := nGroups_bounds c
  intro n
  induction n with
  | zero =>
    intro t ht m h
    refine ⟨m, (Run.one ?_).mono (by omega), Unchanged.refl _ _, fun j h1 h2 => by omega⟩
    simp only [step, rowHead, lbl227, bb211, run_bind,
      br_slt t c.nGroups (by omega) (by omega), show ¬ t < c.nGroups by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro t ht m h
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    have hlt : t < c.nGroups := by omega
    have b1 : Run E 1 (rowHead c st iter t) m (cellHead c st iter t 0) m := by
      refine Run.one ?_
      simp only [step, rowHead, cellHead, bb211, run_bind,
        br_slt t c.nGroups (by omega) (by omega), hlt, decide_true, ↓reduceIte, run_pure]
      rfl
    obtain ⟨m1, r1, u1, f1⟩ := cell_run E c st iter t hlt c.alpha 0 (by omega) m h
    have h1 : AtCut E c st m1 := h.of_chooseWrites (u1.mono fun _ _ ⟨e, x, y⟩ =>
      Or.inr (Or.inr (Or.inl ⟨e, by omega, by omega⟩)))
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 h1
    refine ⟨m', ((b1.trans r1).trans r).mono (by omega), (u1.mono ?_).trans (u.mono ?_),
      fun j h2 h3 w hw => ?_⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rcases Nat.eq_or_lt_of_le h2 with e | hj
      · subst e
        rw [u.read (u1.obj8 H.s_obj).lt fun i h4 h5 x => by unfold InField at x; omega]
        exact f1 w (by omega) hw
      · exact f j hj h3 w hw

/-- `(b << 16) | a` of two lengths (`compress.c:336-338`). -/
private theorem pack_word (a b : Nat) (ha : a < 256) (hb : b < 256) :
    (BitVec.ofNat 8 b).setWidth 32 <<< 16 ||| (BitVec.ofNat 8 a).setWidth 32 =
      BitVec.ofNat 32 (a + 65536 * b) := by
  apply BitVec.eq_of_toNat_eq
  have e : b <<< 16 ||| a = a + 65536 * b := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega : a < 2 ^ 16), Nat.shiftLeft_eq]
    omega
  have s : b <<< 16 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 8 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 8 by omega),
    Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt s, e, Nat.mod_eq_of_lt (by omega)]

/-- **`compress.c:334-340`**: `len_pack[v]` for `v < alphaSize`. -/
private theorem pack_run (h6 : c.nGroups = 6) (len : Array (Array Nat))
    (hok : LenOK len c.nGroups c.alpha) :
    ∀ n v, v + n = c.alpha → ∀ m, AtCut E c st m → LenAt m c len c.nGroups →
      ∃ m', Run E (2 * n + 1) (packHead c st iter v) m (lbl290 c st iter) m' ∧
        Unchanged (InField c (51640 + 16 * v) (16 * n)) m m' ∧
        ∀ w, v ≤ w → w < c.alpha → ∀ j < 3,
          readBytes (bytesOf m' c.sb) (c.so + 51640 + 16 * w + 4 * j) 4 =
            encode 32 (BitVec.ofNat 32 ((len[2 * j]!)[w]! + 65536 * (len[2 * j + 1]!)[w]!)) := by
  intro n
  induction n with
  | zero =>
    intro v hv m h _
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    refine ⟨m, Run.one ?_, Unchanged.refl _ _, fun w h1 h2 => by omega⟩
    simp only [step, packHead, lbl290, bb230, run_bind,
      br_slt v c.alpha (by omega) (by omega), show ¬ v < c.alpha by omega, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro v hv m h hl
    have H := h.hyps
    have ha := (alpha_bounds H.toInputs).2
    have so8 := H.s_align
    have vlt : v < c.alpha := by omega
    have lb : ∀ t < 6, (len[t]!)[v]! < 256 := fun t ht => by
      have := hok.le t (by omega) v vlt
      omega
    have b1 : Run E 1 (packHead c st iter v) m (.bb232 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 v)) m := by
      refine Run.one ?_
      simp only [step, packHead, bb230, run_bind, br_slt v c.alpha (by omega) (by omega),
        vlt, decide_true, ↓reduceIte, run_pure]
    -- the three stores
    obtain ⟨m1, s1, u1, r1⟩ := store32 H.s_obj (c.so + 51640 + 16 * v) 8
      (BitVec.ofNat 32 ((len[0]!)[v]! + 65536 * (len[1]!)[v]!)) (by omega) (by omega)
    have o1 := u1.obj8 H.s_obj
    obtain ⟨m2, s2, u2, r2⟩ := store32 o1 (c.so + 51640 + 16 * v + 4) 4
      (BitVec.ofNat 32 ((len[2]!)[v]! + 65536 * (len[3]!)[v]!)) (by omega) (by omega)
    have o2 := u2.obj8 o1
    obtain ⟨m3, s3, u3, r3⟩ := store32 o2 (c.so + 51640 + 16 * v + 8) 8
      (BitVec.ofNat 32 ((len[4]!)[v]! + 65536 * (len[5]!)[v]!)) (by omega) (by omega)
    have o3 := u3.obj8 o2
    have u13 : Unchanged (InField c (51640 + 16 * v) 16) m m3 := by
      refine ((u1.mono ?_).trans (u2.mono ?_)).trans (u3.mono ?_) <;>
        · rintro b i ⟨e, x, y⟩
          exact ⟨e, by omega, by omega⟩
    have len_at : ∀ m0 : Mem, Unchanged (InField c (51640 + 16 * v) 16) m m0 → ∀ t < 6,
        (bytesOf m0 c.sb)[c.so + 37708 + 258 * t + v]! =
          .val (BitVec.ofNat 8 ((len[t]!)[v]!)) := by
      intro m0 u0 t ht
      rw [u0.byte H.s_obj.lt (by unfold InField; omega)]
      exact hl t (by omega) v vlt
    have g0 : ∀ (m0 : Mem), Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb c.so) [37708]).run m0 = .ok (.mem c.sb (c.so + 37708 : Nat), m0) :=
      fun m0 o => gepN o _ 37708 _ rfl (by omega)
    have gp : ∀ (m0 : Mem), Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb c.so) [51640]).run m0 = .ok (.mem c.sb (c.so + 51640 : Nat), m0) :=
      fun m0 o => gepN o _ 51640 _ rfl (by omega)
    have gt : ∀ (t : Nat) (d : Int), d = (258 * t : Nat) → t < 6 → ∀ (m0 : Mem),
        Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb (c.so + 37708 : Nat)) [d]).run m0 =
          .ok (.mem c.sb (c.so + 37708 + 258 * t : Nat), m0) :=
      fun t d hd ht m0 o => gepN o _ (258 * t) _ hd (by omega)
    have gv : ∀ (t : Nat), t < 6 → ∀ (m0 : Mem), Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb (c.so + 37708 + 258 * t : Nat)) [(v : Int)]).run m0 =
          .ok (.mem c.sb (c.so + 37708 + 258 * t + v : Nat), m0) :=
      fun t ht m0 o => gepN o _ v _ rfl (by omega)
    have gz : (gep (.mem c.sb (c.so + 37708 : Nat)) []).run m =
        .ok (.mem c.sb (c.so + 37708 : Nat), m) :=
      gep0 H.s_obj _ (by omega) (by omega)
    have ld : ∀ (t : Nat), t < 6 → ∀ (m0 : Mem), Obj8 m0 c.sb (c.so + 55768) →
        Unchanged (InField c (51640 + 16 * v) 16) m m0 →
        (load 8 (.mem c.sb (c.so + 37708 + 258 * t + v : Nat)) 1).run m0 =
          .ok (Bits.ofBitVec (BitVec.ofNat 8 ((len[t]!)[v]!)), m0) :=
      fun t ht m0 o u0 => load_8 o _ _ (by omega) (len_at m0 u0 t ht)
    have gr : ∀ (m0 : Mem), Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb (c.so + 51640 : Nat)) [(v : Int) * 16]).run m0 =
          .ok (.mem c.sb (c.so + 51640 + 16 * v : Nat), m0) :=
      fun m0 o => gepN o _ (16 * v) _ (by omega) (by omega)
    have gw : ∀ (k : Nat) (d : Int), d = (k : Nat) → k ≤ 12 → ∀ (m0 : Mem),
        Obj8 m0 c.sb (c.so + 55768) →
        (gep (.mem c.sb (c.so + 51640 + 16 * v : Nat)) [d]).run m0 =
          .ok (.mem c.sb (c.so + 51640 + 16 * v + k : Nat), m0) :=
      fun k d hd hk m0 o => gepN o _ k _ hd (by omega)
    have gw0 : (gep (.mem c.sb (c.so + 51640 + 16 * v : Nat)) []).run m =
        .ok (.mem c.sb (c.so + 51640 + 16 * v : Nat), m) :=
      gep0 H.s_obj _ (by omega) (by omega)
    have sh : ∀ (x : BitVec 32) (m0 : Mem),
        (shl false false (Bits.ofBitVec x) (Bits.ofBitVec (16 : BitVec 32))).run m0 =
          .ok (Bits.ofBitVec (x <<< 16), m0) := fun x m0 => by
      rw [run_shl (by decide)]
      rfl
    have u11 : Unchanged (InField c (51640 + 16 * v) 16) m m1 := u1.mono fun _ _ ⟨e, x, y⟩ =>
      ⟨e, by omega, by omega⟩
    have u12 : Unchanged (InField c (51640 + 16 * v) 16) m m2 := u11.trans
      (u2.mono fun _ _ ⟨e, x, y⟩ => ⟨e, by omega, by omega⟩)
    have b2 : Run E 1 (.bb232 (.mem c.sb c.so)
        (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
        (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo) (BitVec.ofNat 32 c.alpha)
        (BitVec.ofNat 32 c.nGroups) (BitVec.ofNat 32 iter) (BitVec.ofNat 32 v)) m
        (packHead c st iter (v + 1)) m3 := by
      refine Run.one ?_
      have i := idx32 v (by omega)
      have s1' : (store (Bits.ofBitVec (BitVec.ofNat 32 ((len[0]!)[v]! + 65536 * (len[1]!)[v]!)))
          (.mem c.sb (c.so + 51640 + 16 * v : Nat)) 8).run m = .ok ((), m1) := s1
      simp only [step, packHead, bb232, run_bind, run_pure, bits_simp, i,
        g0 m H.s_obj, gz, gt 1 258 rfl (by omega) m H.s_obj, gv 1 (by omega) m H.s_obj,
        ld 1 (by omega) m H.s_obj (Unchanged.refl _ _), sh,
        show c.so + 37708 + 258 * 0 = c.so + 37708 from rfl]
      have z0 := gv 0 (by omega) m H.s_obj
      have l0 := ld 0 (by omega) m H.s_obj (Unchanged.refl _ _)
      simp only [Nat.mul_zero, Nat.add_zero] at z0 l0
      simp only [z0, l0, run_bind, run_pure, bits_simp, gp m H.s_obj, i, gr m H.s_obj, gw0,
        pack_word _ _ (lb 0 (by omega)) (lb 1 (by omega)), s1',
        g0 m1 o1, gt 3 774 rfl (by omega) m1 o1, gv 3 (by omega) m1 o1,
        ld 3 (by omega) m1 o1 u11, sh, gt 2 516 rfl (by omega) m1 o1, gv 2 (by omega) m1 o1,
        ld 2 (by omega) m1 o1 u11, pack_word _ _ (lb 2 (by omega)) (lb 3 (by omega)),
        gp m1 o1, gr m1 o1, gw 4 4 rfl (by omega) m1 o1, s2,
        g0 m2 o2, gt 5 1290 rfl (by omega) m2 o2, gv 5 (by omega) m2 o2,
        ld 5 (by omega) m2 o2 u12, gt 4 1032 rfl (by omega) m2 o2, gv 4 (by omega) m2 o2,
        ld 4 (by omega) m2 o2 u12, pack_word _ _ (lb 4 (by omega)) (lb 5 (by omega)),
        gp m2 o2, gr m2 o2, gw 8 8 rfl (by omega) m2 o2, s3, inc32 v (by omega)]
    have h3 : AtCut E c st m3 := h.of_chooseWrites (u13.mono fun _ _ ⟨e, x, y⟩ =>
      Or.inr (Or.inr (Or.inr (Or.inl ⟨e, by omega, by omega⟩))))
    have hl3 : LenAt m3 c len c.nGroups :=
      hl.frame u13 H.s_obj.lt ha (by omega) fun i x y z => by unfold InField at z; omega
    obtain ⟨m', r, u, f⟩ := ih (v + 1) (by omega) m3 h3 hl3
    refine ⟨m', ((b1.trans b2).trans r).mono (by omega), (u13.mono ?_).trans (u.mono ?_),
      fun w h2 hw j hj => ?_⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rintro b i ⟨e, x, y⟩
      exact ⟨e, by omega, by omega⟩
    · rcases Nat.eq_or_lt_of_le h2 with e | hw'
      · subst e
        rw [u.read o3.lt fun i h4 h5 x => by unfold InField at x; omega]
        have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · rw [u3.read o2.lt fun i h4 h5 x => by omega, u2.read o1.lt fun i h4 h5 x => by omega]
          exact r1
        · rw [u3.read o2.lt fun i h4 h5 x => by omega]
          exact r2
        · exact r3
      · exact f w hw' hw j hj

/-- **The start of an iteration** (`compress.c:322-345`): `fave` and `rfreq` cleared, `len_pack`
filled when there are six tables, and the loop over the groups entered. -/
theorem clear_run (nsel : Bits 32) (hi : iter < 4) (len : Array (Array Nat))
    (hok : LenOK len c.nGroups c.alpha) (m : Mem) (h : AtCut E c st m)
    (hl : LenAt m c len c.nGroups) :
    ∃ m', Run E 5000 (iterHead c st nsel iter) m (groupHead c st iter 0 0 0) m' ∧
      Unchanged (chooseWrites c st) m m' ∧ AtCut E c st m' ∧ LenAt m' c len c.nGroups ∧
      RfAt m' c (Array.replicate c.nGroups (Array.replicate c.alpha 0)) ∧
      FaveAt m' st (fun _ => 0) ∧ (c.nGroups = 6 → PackAt m' c len) := by
  have H := h.hyps
  have ha := (alpha_bounds H.toInputs).2
  have hg := nGroups_bounds c
  have hsb := h.locals.s_lt
  have b0 : Run E 1 (iterHead c st nsel iter) m (faveHead c st iter 0) m := by
    refine Run.one ?_
    simp only [step, iterHead, faveHead, bb200, run_bind,
      show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, br_slt iter 4 (by omega) (by omega), hi,
      decide_true, ↓reduceIte, run_pure]
    rfl
  obtain ⟨m1, r1, u1, f1⟩ := fave_run E c st iter 6 0 rfl m h
  have w1 : Unchanged (chooseWrites c st) m m1 := u1.mono fun _ _ x =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr x.1))))
  have h1 := h.of_chooseWrites w1
  have l1 : LenAt m1 c len c.nGroups :=
    hl.frame u1 H.s_obj.lt ha (by omega) fun i _ _ x => by omega
  obtain ⟨m2, r2, u2, f2⟩ := rows_run E c st iter c.nGroups 0 (by omega) m1 h1
  have w2 : Unchanged (chooseWrites c st) m1 m2 := u2.mono fun _ _ ⟨e, x, y⟩ =>
    Or.inr (Or.inr (Or.inl ⟨e, by omega, by omega⟩))
  have h2 := h1.of_chooseWrites w2
  have l2 : LenAt m2 c len c.nGroups :=
    l1.frame u2 h1.hyps.s_obj.lt ha (by omega) fun i _ _ x => by unfold InField at x; omega
  have fv2 : FaveAt m2 st (fun _ => 0) := by
    have : FaveAt m1 st (fun _ => 0) := fun t ht => f1 t (Nat.zero_le _) ht
    exact this.frame u2 h1.fave_obj.lt fun i _ x => by unfold InField at x; omega
  have rf2 : RfAt m2 c (Array.replicate c.nGroups (Array.replicate c.alpha 0)) := by
    intro t ht v hv
    rw [getElem!_replicate, if_pos ht, getElem!_replicate, if_pos hv]
    exact f2 t (Nat.zero_le _) ht v hv
  have b290 : ∀ m0 : Mem, Run E 1 (lbl290 c st iter) m0 (groupHead c st iter 0 0 0) m0 := by
    intro m0
    refine Run.one ?_
    simp only [step, lbl290, groupHead, bb290, run_pure]
    rfl
  have six : (BitVec.ofNat 32 c.nGroups == (6 : BitVec 32)) = decide (c.nGroups = 6) := by
    have : ∀ k < 7, (BitVec.ofNat 32 k == (6 : BitVec 32)) = decide (k = 6) := by decide
    exact this _ (by omega)
  have r12 := (b0.trans r1).trans r2
  by_cases h6 : c.nGroups = 6
  · have b227 : Run E 1 (lbl227 c st iter) m2 (packHead c st iter 0) m2 := by
      refine Run.one ?_
      simp only [step, lbl227, packHead, bb227, run_bind, run_pure, bits_simp, six,
        decide_eq_true h6, Bits.run_branch, ↓reduceIte]
      rfl
    obtain ⟨m3, r3, u3, f3⟩ := pack_run E c st iter h6 len hok c.alpha 0 (by omega) m2 h2 l2
    have w3 : Unchanged (chooseWrites c st) m2 m3 := u3.mono fun _ _ ⟨e, x, y⟩ =>
      Or.inr (Or.inr (Or.inr (Or.inl ⟨e, by omega, by omega⟩)))
    refine ⟨m3, (((r12.trans b227).trans r3).trans (b290 m3)).mono (by omega),
      (w1.trans w2).trans w3, h2.of_chooseWrites w3, ?_, ?_, ?_, ?_⟩
    · exact l2.frame u3 h2.hyps.s_obj.lt ha (by omega) fun i _ _ x => by
        unfold InField at x; omega
    · exact rf2.frame u3 h2.hyps.s_obj.lt ha fun i _ _ x => by unfold InField at x; omega
    · exact fv2.frame u3 h2.fave_obj.lt fun i _ x => by unfold InField at x; omega
    · exact fun _ v hv j hj => f3 v (Nat.zero_le _) hv j hj
  · have b227 : Run E 1 (lbl227 c st iter) m2 (lbl290 c st iter) m2 := by
      refine Run.one ?_
      simp only [step, lbl227, lbl290, bb227, run_bind, run_pure, bits_simp, six,
        decide_eq_false h6, Bool.false_eq_true, Bits.run_branch, ↓reduceIte]
    exact ⟨m2, ((r12.trans b227).trans (b290 m2)).mono (by omega), w1.trans w2, h2, l2, rf2, fv2,
      fun x => absurd x h6⟩

end

end Bzip2.Bridge.Fn.sendMTFValues
