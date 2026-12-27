import fn.bzopen_or_bzdopen.Parse

/-!
# C strings in memory, and the loop over the mode string (`bzlib.c:1405-1419`)

* `cstr_step`: a string of the caller's survives a call of the C library.
* `Goes`: a run from one label to another, as in `fn/BZ2_bzReadOpen/Blocks.lean`.
* `goes_loop`: the loop, for a string of any length. The registers hold the Oracle's `Mode`, and
  `scan` is what the loop calls.
-/

namespace Bzip2.Bridge.Fn.bzopen_or_bzdopen

open Bzip2.Bridge
open Bzip2.Bridge.Stdio (Lib Region Shape BytesAt)
open Bzip2.Oracle.Stdio (Mode)

/-! ## Strings -/

theorem cstr_step {L : Lib} {W : Region} {m m' : Mem} {b o : Nat} {x : Obj}
    {s : List (BitVec 8)} (h : L.CStr m b o x s) (st : L.Step W m m')
    (hw : ∀ i, o ≤ i → i < o + (s.length + 1) → ¬ W b i) :
    ∃ x', L.CStr m' b o x' s ∧ Shape x x' := by
  have ap := h.buf.apart
  obtain ⟨x', hx', sh, -⟩ := st.keeps b o x h.buf.object_at (ap o (Nat.le_refl _) (by omega))
  refine ⟨x', ⟨⟨hx', sh.live.trans h.buf.live, by rw [sh.size]; exact h.buf.fits,
    fun i h1 h2 => st.apart (Stdio.lt_size h.buf.object_at) (ap i h1 h2)⟩, fun i hi => ?_,
    h.nonzero⟩, sh⟩
  have hi' : i < s.length + 1 := by simpa using hi
  obtain ⟨y, hy, -, e⟩ := st.keeps b (o + i) x h.buf.object_at (ap _ (by omega) (by omega))
  rw [hx', Option.some.injEq] at hy
  subst hy
  exact (e (hw _ (by omega) (by omega))).trans (h.bytes i hi)

theorem cstr_tail {L : Lib} {m : Mem} {b o : Nat} {x : Obj} {c : BitVec 8} {s : List (BitVec 8)}
    (h : L.CStr m b o x (c :: s)) : L.CStr m b (o + 1) x s where
  buf := ⟨h.buf.object_at, h.buf.live,
    by have := h.buf.fits; simp only [List.length_cons] at this; omega,
    fun i h1 h2 => h.buf.apart i (by omega) (by simp only [List.length_cons]; omega)⟩
  bytes i hi := by
    have := h.bytes (i + 1) (by simpa using hi)
    rw [show o + 1 + i = o + (i + 1) by omega]
    simpa using this
  nonzero d hd := h.nonzero d (List.mem_cons_of_mem _ hd)

/-- The byte at the front of a string, as `load` gets it. -/
theorem load_byte {m : Mem} {b o : Nat} {x : Obj} {c : BitVec 8} (hx : m[b]? = some x)
    (hl : x.live = true) (hc : x.bytes[o]? = some (.val c)) :
    (load 8 (.mem b (o : Int)) 1).run m = .ok (Bits.ofBitVec c, m) := by
  have lt : o < x.bytes.size := (Array.getElem?_eq_some_iff.mp hc).1
  refine run_load hx hl (by omega) (by omega) (by omega) ?_
  rw [Int.toNat_natCast, show 8 / 8 = 1 from rfl, readBytes_one _ _ lt, getElem!_pos x.bytes o lt,
    (Array.getElem?_eq_some_iff.mp hc).2]
  simp [decode, decodeNat]

theorem gep_next {m : Mem} {b o : Nat} {x : Obj} (hx : m[b]? = some x) (hl : x.live = true)
    (hs : o + 1 ≤ x.bytes.size) :
    (gep (.mem b (o : Int)) [1]).run m = .ok (.mem b ((o + 1 : Nat) : Int), m) := by
  rw [run_gep hx hl (by simp [inbounds]; omega)]
  simp

/-! ## Runs -/

/-- From label `l` in the memory `m` the function comes to `l'` in `m'` within `n` blocks. -/
def Goes (E : Env) (n : Nat) (l : Label) (m : Mem) (l' : Label) (m' : Mem) : Prop :=
  ∃ k ≤ n, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = (Step.run (step E) fuel l').run m'

namespace Goes

variable {E : Env} {n n' : Nat} {l l' l'' : Label} {m m' m'' : Mem}

theorem refl : Goes E 0 l m l m := ⟨0, Nat.le_refl _, fun _ => rfl⟩

theorem trans (h : Goes E n l m l' m') (h' : Goes E n' l' m' l'' m'') :
    Goes E (n + n') l m l'' m'' := by
  obtain ⟨k, hk, e⟩ := h
  obtain ⟨k', hk', e'⟩ := h'
  refine ⟨k' + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, e']

theorem mono (h : Goes E n l m l' m') (hn : n ≤ n') : Goes E n' l m l' m' :=
  let ⟨k, hk, e⟩ := h
  ⟨k, by omega, e⟩

/-- One block that jumps. -/
theorem one (h : (step E l).run m = .ok (.jump l', m')) : Goes E 1 l m l' m' :=
  ⟨1, Nat.le_refl _, fun fuel => by rw [run_step_succ, h]⟩

/-- One block that returns ends the run. -/
theorem ret {p : Ptr} (h : Goes E n l m (.bb103 p) m') :
    ∃ k ≤ n + 1, ∀ fuel, (Step.run (step E) (fuel + k) l).run m = .ok (p, m') := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨1 + k, by omega, fun fuel => ?_⟩
  rw [← Nat.add_assoc, e, run_step_succ]
  simp only [step, bb103, run_pure]

end Goes

/-! ## The loop -/

/-- A flag of the C function: an `int` that is 0 or 1. -/
def flag (b : Bool) : BitVec 32 := if b then 1 else 0

/-- The head of the loop with the registers of `M`, at the pointer `p`. `n` is the number of the
first of the function's three stack objects. -/
def head (a : Args) (n : Nat) (M : Mode) (p : Ptr) : Label :=
  .bb19 (Bits.ofBitVec (flag M.writing)) (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) p
    (Bits.ofBitVec (flag M.small)) a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode)
    (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)

/-- The label after the loop. -/
def scanned (a : Args) (n : Nat) (M : Mode) : Label :=
  .bb46 a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0)
    (.mem (n + 2) 0) (Bits.ofBitVec (flag M.writing))
    (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) (Bits.ofBitVec (flag M.small))

/-- The foot of the loop. -/
def foot (a : Args) (n : Nat) (M : Mode) (p : Ptr) : Label :=
  .bb44 (Bits.ofBitVec (flag M.writing)) (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k))
    (Bits.ofBitVec (flag M.small)) a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode)
    (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0) p

/-- The arithmetic on one character. -/
theorem byte_tests : ∀ k < 256, let c := BitVec.ofNat 8 k
    (c.signExtend 32 == (114 : BitVec 32)) = decide (c = 114) ∧
      (c.signExtend 32 == (119 : BitVec 32)) = decide (c = 119) ∧
      (c.signExtend 32 == (115 : BitVec 32)) = decide (c = 115) ∧
      ((c.setWidth 32).signExtend 64).toInt = (k : Int) ∧
      (48 ≤ k ∧ k ≤ 57 → BitVec.ssubOverflow (c.signExtend 32) (48 : BitVec 32) = false ∧
        c.signExtend 32 - (48 : BitVec 32) = BitVec.ofNat 32 (k - 48)) := by
  decide +kernel

theorem byte_test (c : BitVec 8) :
    (c.signExtend 32 == (114 : BitVec 32)) = decide (c = 114) ∧
      (c.signExtend 32 == (119 : BitVec 32)) = decide (c = 119) ∧
      (c.signExtend 32 == (115 : BitVec 32)) = decide (c = 115) ∧
      ((c.setWidth 32).signExtend 64).toInt = (c.toNat : Int) ∧
      (48 ≤ c.toNat ∧ c.toNat ≤ 57 →
        BitVec.ssubOverflow (c.signExtend 32) (48 : BitVec 32) = false ∧
        c.signExtend 32 - (48 : BitVec 32) = BitVec.ofNat 32 (c.toNat - 48)) := by
  have h := byte_tests c.toNat c.isLt
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem digit_bit (v : BitVec 16) :
    ((v.setWidth 32 &&& (2048 : BitVec 32)) != 0) = decide (v &&& 2048 ≠ 0) := by
  have e : v.setWidth 32 &&& (2048 : BitVec 32) = (v &&& 2048).setWidth 32 := by
    rw [BitVec.setWidth_and]
    rfl
  rw [e, bne, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, not_iff_not]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (v &&& 2048).isLt; omega)] at this
    exact BitVec.eq_of_toNat_eq this
  · intro h
    rw [h]
    rfl

variable {E : Env} {L : Lib}

/-- One pass of the loop. -/
theorem goes_pass (hc : L.CtypeB fun args => callExt E "__ctype_b_loc" args) (a : Args) (n : Nat)
    (M : Mode) {m : Mem} {b o : Nat} {x : Obj} {c : BitVec 8} {s : List (BitVec 8)}
    (ready : L.Ready m) (h : L.CStr m b o x (c :: s)) :
    ∃ m' x', Goes E 5 (head a n M (.mem b (o : Int))) m
        (head a n (modeStep M c) (.mem b ((o + 1 : Nat) : Int))) m' ∧
      (scan E (c :: s)).run m = (scan E s).run m' ∧ L.CStr m' b (o + 1) x' s ∧
      L.Quiet m m' ∧ L.Step .none m m' := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := byte_test c
  have hx := h.buf.object_at
  have hl := h.buf.live
  have fits := h.buf.fits
  simp only [List.length_cons] at fits
  have hb : x.bytes[o]? = some (.val c) := by
    have := h.bytes 0 (by simp)
    simpa using this
  have c0 : c ≠ 0 := h.nonzero c (List.mem_cons_self ..)
  have ld := load_byte hx hl hb
  have g1 : Goes E 1 (head a n M (.mem b (o : Int))) m
      (.bb22 a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0)
        (.mem (n + 2) 0) (Bits.ofBitVec (flag M.writing))
        (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) (.mem b (o : Int))
        (Bits.ofBitVec (flag M.small))) m := by
    refine Goes.one ?_
    simp only [head, step, bb19, run_bind, ld, bits_simp, bne_iff_ne.mpr c0, Bits.run_branch,
      ↓reduceIte, run_pure]
  have last : ∀ (M' : Mode) {m' : Mem} {x' : Obj}, L.CStr m' b o x' (c :: s) →
      Goes E 1 (foot a n M' (.mem b (o : Int))) m' (head a n M' (.mem b ((o + 1 : Nat) : Int)))
        m' := by
    intro M' m' x' h'
    refine Goes.one ?_
    have f := h'.buf.fits
    simp only [List.length_cons] at f
    have g := gep_next (o := o) h'.buf.object_at h'.buf.live (by omega)
    simp only [foot, step, bb44, run_bind, g, run_pure, bits_simp, head]
  have quiet : L.Quiet m m := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
  have still : L.Step .none m m :=
    ⟨ready, Nat.le_refl _, fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h,
      .refl m, fun _ _ h => h⟩
  by_cases h1 : c = 114
  · refine ⟨m, x, ((g1.trans (n' := 1) (Goes.one (l' := foot a n (modeStep M c) (.mem b (o : Int)))
      ?_)).trans (last _ h)).mono (by omega), ?_, cstr_tail h, quiet, still⟩
    · have ms : modeStep M c = { M with writing := false } := by rw [modeStep, ite_eq_left h1]
      rw [decide_eq_true h1] at t1
      simp only [step, bb22, run_bind, ld, bits_simp, Bits.run_switch, t1, ↓reduceIte, run_pure,
        foot, ms, flag, Bool.false_eq_true]
    · rw [scan, ite_eq_left (.inl h1)]
  by_cases h2 : c = 119
  · refine ⟨m, x, (((g1.trans (n' := 1) (Goes.one (m' := m) (l' := .bb26 a.pathPtr
      (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)
      (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) (.mem b (o : Int))
      (Bits.ofBitVec (flag M.small))) ?_)).trans (n' := 1) (Goes.one
      (l' := foot a n (modeStep M c) (.mem b (o : Int))) ?_)).trans (last _ h)).mono (by omega),
      ?_, cstr_tail h, quiet, still⟩
    · rw [decide_eq_false h1] at t1
      rw [decide_eq_true h2] at t2
      simp only [step, bb22, run_bind, ld, bits_simp, Bits.run_switch, t1, t2, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · have ms : modeStep M c = { M with writing := true } := by
        rw [modeStep, ite_eq_right h1, ite_eq_left h2]
      simp only [step, bb26, bits_simp, run_pure, foot, ms, flag, ↓reduceIte]
    · rw [scan, ite_eq_left (.inr (.inl h2))]
  by_cases h3 : c = 115
  · refine ⟨m, x, (((g1.trans (n' := 1) (Goes.one (m' := m) (l' := .bb27 a.pathPtr
      (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)
      (Bits.ofBitVec (flag M.writing)) (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k))
      (.mem b (o : Int))) ?_)).trans (n' := 1) (Goes.one
      (l' := foot a n (modeStep M c) (.mem b (o : Int))) ?_)).trans (last _ h)).mono (by omega),
      ?_, cstr_tail h, quiet, still⟩
    · rw [decide_eq_false h1] at t1
      rw [decide_eq_false h2] at t2
      rw [decide_eq_true h3] at t3
      simp only [step, bb22, run_bind, ld, bits_simp, Bits.run_switch, t1, t2, t3,
        Bool.false_eq_true, ↓reduceIte, run_pure]
    · have ms : modeStep M c = { M with small := true } := by
        rw [modeStep, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      simp only [step, bb27, bits_simp, run_pure, foot, ms, flag, ↓reduceIte]
    · rw [scan, ite_eq_left (.inr (.inr h3))]
  -- `isdigit`
  obtain ⟨q, t, m', run, lq, tab, qu, st⟩ := hc m ready
  obtain ⟨x', h', -⟩ := cstr_step h st fun _ _ _ => id
  have hb' : x'.bytes[o]? = some (.val c) := by
    have := h'.bytes 0 (by simp)
    simpa using this
  have ld' := load_byte h'.buf.object_at h'.buf.live hb'
  obtain ⟨e, v, ge, le, dig⟩ := tab c.toNat c.isLt
  have g2 : Goes E 1 (.bb22 a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0)
        (.mem (n + 1) 0) (.mem (n + 2) 0) (Bits.ofBitVec (flag M.writing))
        (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) (.mem b (o : Int))
        (Bits.ofBitVec (flag M.small))) m
      (.bb28 a.pathPtr (Bits.ofBitVec a.fd) (Bits.ofBitVec a.openMode) (.mem n 0)
        (.mem (n + 1) 0) (.mem (n + 2) 0) (Bits.ofBitVec (flag M.writing))
        (Bits.ofBitVec (BitVec.ofNat 32 M.blockSize100k)) (.mem b (o : Int))
        (Bits.ofBitVec (flag M.small))) m := by
    refine Goes.one ?_
    rw [decide_eq_false h1] at t1
    rw [decide_eq_false h2] at t2
    rw [decide_eq_false h3] at t3
    simp only [step, bb22, run_bind, ld, bits_simp, Bits.run_switch, t1, t2, t3,
      Bool.false_eq_true, ↓reduceIte, run_pure]
  dsimp only at run
  have sc : (scan E (c :: s)).run m = (scan E s).run m' := by
    rw [scan, ite_eq_right (by tauto), run_bind, run]
  by_cases d : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · have ms : modeStep M c = { M with blockSize100k := c.toNat - 48 } := by
      rw [modeStep, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left d]
    have bit := digit_bit v
    rw [decide_eq_true (dig.mpr d)] at bit
    obtain ⟨no, sub_⟩ := t5 d
    refine ⟨m', x', (((g1.trans g2).trans (n' := 1) (Goes.one (m' := m')
      (l' := .bb39 a.pathPtr (Bits.ofBitVec a.fd)
      (Bits.ofBitVec a.openMode) (.mem n 0) (.mem (n + 1) 0) (.mem (n + 2) 0)
      (Bits.ofBitVec (flag M.writing)) (.mem b (o : Int)) (Bits.ofBitVec (flag M.small)))
      ?_)).trans (n' := 1) (Goes.one
      (l' := foot a n (modeStep M c) (.mem b (o : Int))) ?_)).trans (last _ h'), sc,
      cstr_tail h', qu, st⟩
    · simp only [step, bb28, run_bind, run, Val.run_asPtr, lq, ld', bits_simp, Bits.run_index, t4,
        ge, le, bit, Bits.run_branch, ↓reduceIte, run_pure]
    · have sb := run_sub_nsw (a := c.signExtend 32) (b := (48 : BitVec 32)) (m := m')
        (by rw [no]; exact Bool.false_ne_true)
      rw [sub_] at sb
      simp only [step, bb39, run_bind, ld', bits_simp, sb, run_pure, foot, ms]
  · refine ⟨m', x', (((g1.trans g2).trans (n' := 1) (Goes.one (m' := m')
      (l' := foot a n (modeStep M c) (.mem b (o : Int))) ?_)).trans (last _ h')).mono (by omega),
      sc, cstr_tail h', qu, st⟩
    have ms : modeStep M c = M := by
      rw [modeStep, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right d]
    have bit := digit_bit v
    rw [decide_eq_false fun k => d (dig.mp k)] at bit
    simp only [step, bb28, run_bind, run, Val.run_asPtr, lq, ld', bits_simp, Bits.run_index, t4,
      ge, le, bit, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure, foot, ms]

/-- **The loop** (`bzlib.c:1405-1419`), for a mode string of any length: the registers become what
the Oracle's `parseMode` gives. -/
theorem goes_loop (hc : L.CtypeB fun args => callExt E "__ctype_b_loc" args) (a : Args) (n : Nat)
    (s : List (BitVec 8)) : ∀ (M : Mode) {m : Mem} {b o : Nat} {x : Obj}, L.Ready m →
    L.CStr m b o x s →
    ∃ m', Goes E (5 * s.length + 1) (head a n M (.mem b (o : Int))) m
        (scanned a n (s.foldl modeStep M)) m' ∧
      (scan E s).run m = .ok ((), m') ∧ L.Quiet m m' ∧ L.Step .none m m' := by
  induction s with
  | nil =>
    intro M m b o x ready h
    refine ⟨m, Goes.one ?_, rfl, ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩, ready, Nat.le_refl _,
      fun _ _ o ho _ => ⟨o, ho, .refl o, fun _ => rfl⟩, fun _ _ h => .inl h, .refl m,
      fun _ _ h => h⟩
    have hb : x.bytes[o]? = some (.val 0) := by
      have := h.bytes 0 (by simp)
      simpa using this
    have ld := load_byte h.buf.object_at h.buf.live hb
    have z : ((0 : BitVec 8) != 0) = false := rfl
    simp only [head, step, bb19, run_bind, ld, bits_simp, z, Bits.run_branch, Bool.false_eq_true,
      ↓reduceIte, run_pure, scanned, List.foldl_nil]
  | cons c s ih =>
    intro M m b o x ready h
    obtain ⟨m1, x1, g1, s1, h1, q1, st1⟩ := goes_pass hc a n M ready h
    obtain ⟨m2, g2, s2, q2, st2⟩ := ih (modeStep M c) st1.ready h1
    exact ⟨m2, (g1.trans g2).mono (by simp only [List.length_cons]; omega), s1.trans s2,
      ⟨fun d f F hh => q2.holds d f F (q1.holds d f F hh),
        fun src d r hh => q2.opens src d r (q1.opens src d r hh)⟩, st1.trans_none st2⟩

end Bzip2.Bridge.Fn.bzopen_or_bzdopen
