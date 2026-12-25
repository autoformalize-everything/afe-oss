import Bzip2.Oracle.Stream.Decompress.Output

/-!
# `Output.run` on two tables that walk alike

`Sim tt tt' φ I`: from every walk `w` in the set `I`, a step on `tt'` from `φ w` yields the byte
that a step on `tt` from `w` yields, and lands at `φ` of where that step lands, which is in `I`
again. Then every loop of `Bzip2.Oracle.Stream.Decompress.Output` does on `tt'`, from `φ w`, what
it does on `tt` from `w` (`sim_smallLoop`, `sim_fastLoop`), and so does `run` (`sim_run`): the
same bytes, room and verdict, and a state that again differs only by `tt` and `φ`.

Nothing here is particular to small mode. `SmallWalk.lean` gives the instance.
-/

namespace Bzip2.Bridge.Fn.BZ2_decompress

open Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-- A step on `tt'` from `φ w` follows a step on `tt` from `w`, for the walks `w` in `I`. -/
structure Sim (tt tt' : Array UInt32) (φ : Walk → Walk) (I : Walk → Prop) : Prop where
  /-- `φ` keeps `nblock_used`. -/
  used : ∀ w, (φ w).used = w.used
  /-- The same byte, and `φ` of the walk after the step. -/
  next : ∀ w rnd, I w → (φ w).next tt' rnd = ((w.next tt rnd).1, φ (w.next tt rnd).2)
  /-- The step stays in `I`. -/
  keep : ∀ w rnd, I w → I (w.next tt rnd).2

/-- The registers with the walk moved by `φ`. -/
def mapRegs (φ : Walk → Walk) (r : Regs) : Regs := { r with walk := φ r.walk }

/-- The state with the table `tt'` and the walk moved by `φ`. -/
def mapState (tt' : Array UInt32) (φ : Walk → Walk) (o : State) : State :=
  { o with tt := tt', walk := φ o.walk }

theorem write_mapRegs (φ : Walk → Walk) (r : Regs) (n : Nat) :
    (mapRegs φ r).write n = mapRegs φ (r.write n) := by
  rcases h : emit r.out r.crc r.ch n with ⟨out, crc⟩
  simp [Regs.write, mapRegs, h]

theorem write_walk (r : Regs) (n : Nat) : (r.write n).walk = r.walk := by
  rcases h : emit r.out r.crc r.ch n with ⟨out, crc⟩
  simp [Regs.write, h]

variable {tt tt' : Array UInt32} {φ : Walk → Walk} {I : Walk → Prop}

theorem sim_smallLoop (h : Sim tt tt' φ I) (rnd : Bool) (nb : Nat) (fuel : Nat) :
    ∀ r : Regs, I r.walk →
      smallLoop tt' rnd nb fuel (mapRegs φ r) =
          (mapRegs φ (smallLoop tt rnd nb fuel r).1, (smallLoop tt rnd nb fuel r).2) ∧
        I (smallLoop tt rnd nb fuel r).1.walk := by
  induction fuel with
  | zero => intro r hr; exact ⟨by trivial, hr⟩
  | succ fuel ih =>
    intro r hr
    have e : (mapRegs φ r).write (min (mapRegs φ r).len (mapRegs φ r).avail) =
        mapRegs φ (r.write (min r.len r.avail)) := write_mapRegs φ r _
    have hw : I (r.write (min r.len r.avail)).walk := by rwa [write_walk]
    simp only [smallLoop, e]
    generalize r.write (min r.len r.avail) = r1 at hw ⊢
    have hav : (mapRegs φ r1).avail = r1.avail := rfl
    have hwk : (mapRegs φ r1).walk = φ r1.walk := rfl
    have hk0 : (mapRegs φ r1).k0 = r1.k0 := rfl
    simp only [hav, hwk, hk0, h.used]
    by_cases c0 : (r1.avail == 0) = true
    · simp only [c0, ↓reduceIte]
      exact ⟨by trivial, hw⟩
    simp only [c0, Bool.false_eq_true, ↓reduceIte]
    by_cases c1 : (r1.walk.used == nb + 1) = true
    · simp only [c1, ↓reduceIte]
      exact ⟨by trivial, hw⟩
    simp only [c1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : r1.walk.used > nb + 1
    · simp only [c2, ↓reduceIte]
      exact ⟨by trivial, hw⟩
    simp only [c2, ↓reduceIte]
    -- the first byte after `k0`
    rw [h.next _ rnd hw]
    have hw1 := h.keep _ rnd hw
    generalize r1.walk.next tt rnd = p at hw1 ⊢
    obtain ⟨k1, w1⟩ := p
    simp only [h.used] at hw1 ⊢
    by_cases d1 : (w1.used == nb + 1) = true
    · simp only [d1, ↓reduceIte]
      exact ih { r1 with len := 1, ch := r1.k0, walk := w1 } hw1
    simp only [d1, Bool.false_eq_true, ↓reduceIte]
    by_cases f1 : (k1 != r1.k0) = true
    · simp only [f1, ↓reduceIte]
      exact ih { r1 with len := 1, ch := r1.k0, walk := w1, k0 := k1 } hw1
    simp only [f1, Bool.false_eq_true, ↓reduceIte]
    -- the second
    rw [h.next _ rnd hw1]
    have hw2 := h.keep _ rnd hw1
    generalize w1.next tt rnd = p at hw2 ⊢
    obtain ⟨k2, w2⟩ := p
    simp only [h.used] at hw2 ⊢
    by_cases d2 : (w2.used == nb + 1) = true
    · simp only [d2, ↓reduceIte]
      exact ih { r1 with len := 2, ch := r1.k0, walk := w2 } hw2
    simp only [d2, Bool.false_eq_true, ↓reduceIte]
    by_cases f2 : (k2 != r1.k0) = true
    · simp only [f2, ↓reduceIte]
      exact ih { r1 with len := 2, ch := r1.k0, walk := w2, k0 := k2 } hw2
    simp only [f2, Bool.false_eq_true, ↓reduceIte]
    -- the third
    rw [h.next _ rnd hw2]
    have hw3 := h.keep _ rnd hw2
    generalize w2.next tt rnd = p at hw3 ⊢
    obtain ⟨k3, w3⟩ := p
    simp only [h.used] at hw3 ⊢
    by_cases d3 : (w3.used == nb + 1) = true
    · simp only [d3, ↓reduceIte]
      exact ih { r1 with len := 3, ch := r1.k0, walk := w3 } hw3
    simp only [d3, Bool.false_eq_true, ↓reduceIte]
    by_cases f3 : (k3 != r1.k0) = true
    · simp only [f3, ↓reduceIte]
      exact ih { r1 with len := 3, ch := r1.k0, walk := w3, k0 := k3 } hw3
    simp only [f3, Bool.false_eq_true, ↓reduceIte]
    -- the count and the next `k0`
    rw [h.next _ rnd hw3]
    have hw4 := h.keep _ rnd hw3
    generalize w3.next tt rnd = p at hw4 ⊢
    obtain ⟨k4, w4⟩ := p
    simp only at hw4 ⊢
    rw [h.next _ rnd hw4]
    have hw5 := h.keep _ rnd hw4
    generalize w4.next tt rnd = p at hw5 ⊢
    obtain ⟨k5, w5⟩ := p
    simp only at hw5 ⊢
    exact ih { r1 with len := k4.toNat + 4, ch := r1.k0, walk := w5, k0 := k5 } hw5

theorem sim_fastLoop (h : Sim tt tt' φ I) (nb : Nat) (fuel : Nat) :
    ∀ (e : Entry) (r : Regs), I r.walk →
      fastLoop tt' nb fuel e (mapRegs φ r) =
          (mapRegs φ (fastLoop tt nb fuel e r).1, (fastLoop tt nb fuel e r).2) ∧
        I (fastLoop tt nb fuel e r).1.walk := by
  induction fuel with
  | zero => intro e r hr; cases e <;> exact ⟨by trivial, hr⟩
  | succ fuel ih =>
    intro e r hr
    have hav : (mapRegs φ r).avail = r.avail := rfl
    have hwk : (mapRegs φ r).walk = φ r.walk := rfl
    have hk0 : (mapRegs φ r).k0 = r.k0 := rfl
    have hlen : (mapRegs φ r).len = r.len := rfl
    cases e with
    | top =>
      have ew : (mapRegs φ r).write (min (r.len - 1) r.avail) =
          mapRegs φ (r.write (min (r.len - 1) r.avail)) := write_mapRegs φ r _
      have hw : I (r.write (min (r.len - 1) r.avail)).walk := by rwa [write_walk]
      simp only [fastLoop, hlen, hav, ew]
      generalize r.write (min (r.len - 1) r.avail) = r1 at hw ⊢
      have hav1 : (mapRegs φ r1).avail = r1.avail := rfl
      simp only [hav1]
      by_cases c0 : r.len > 0
      · simp only [c0, ↓reduceIte]
        by_cases c1 : (r1.avail == 0) = true
        · simp only [c1, ↓reduceIte]
          exact ⟨by trivial, hw⟩
        simp only [c1, Bool.false_eq_true, ↓reduceIte]
        exact ih .oneLeft r1 hw
      · simp only [c0, ↓reduceIte]
        exact ih .newRun r hr
    | oneLeft =>
      have ho : (mapRegs φ r).out = r.out := rfl
      have hc : (mapRegs φ r).crc = r.crc := rfl
      have hch : (mapRegs φ r).ch = r.ch := rfl
      simp only [fastLoop, hav, ho, hc, hch]
      by_cases c0 : (r.avail == 0) = true
      · simp only [c0, ↓reduceIte]
        exact ⟨by trivial, hr⟩
      simp only [c0, Bool.false_eq_true, ↓reduceIte]
      rcases emit r.out r.crc r.ch 1 with ⟨out, crc⟩
      exact ih .newRun { r with out, crc, avail := r.avail - 1 } hr
    | newRun =>
      simp only [fastLoop, hwk, hk0, h.used]
      by_cases c2 : r.walk.used > nb + 1
      · simp only [c2, ↓reduceIte]
        exact ⟨by trivial, hr⟩
      simp only [c2, ↓reduceIte]
      by_cases c1 : (r.walk.used == nb + 1) = true
      · simp only [c1, ↓reduceIte]
        exact ⟨by trivial, hr⟩
      simp only [c1, Bool.false_eq_true, ↓reduceIte]
      rw [h.next _ false hr]
      have hw1 := h.keep _ false hr
      generalize r.walk.next tt false = p at hw1 ⊢
      obtain ⟨k1, w1⟩ := p
      simp only [h.used] at hw1 ⊢
      by_cases f1 : (k1 != r.k0) = true
      · simp only [f1, ↓reduceIte]
        exact ih .oneLeft { r with ch := r.k0, walk := w1, k0 := k1 } hw1
      simp only [f1, Bool.false_eq_true, ↓reduceIte]
      by_cases d1 : (w1.used == nb + 1) = true
      · simp only [d1, ↓reduceIte]
        exact ih .oneLeft { r with ch := r.k0, walk := w1 } hw1
      simp only [d1, Bool.false_eq_true, ↓reduceIte]
      rw [h.next _ false hw1]
      have hw2 := h.keep _ false hw1
      generalize w1.next tt false = p at hw2 ⊢
      obtain ⟨k2, w2⟩ := p
      simp only [h.used] at hw2 ⊢
      by_cases d2 : (w2.used == nb + 1) = true
      · simp only [d2, ↓reduceIte]
        exact ih .top { r with len := 2, ch := r.k0, walk := w2 } hw2
      simp only [d2, Bool.false_eq_true, ↓reduceIte]
      by_cases f2 : (k2 != r.k0) = true
      · simp only [f2, ↓reduceIte]
        exact ih .top { r with len := 2, ch := r.k0, walk := w2, k0 := k2 } hw2
      simp only [f2, Bool.false_eq_true, ↓reduceIte]
      rw [h.next _ false hw2]
      have hw3 := h.keep _ false hw2
      generalize w2.next tt false = p at hw3 ⊢
      obtain ⟨k3, w3⟩ := p
      simp only [h.used] at hw3 ⊢
      by_cases d3 : (w3.used == nb + 1) = true
      · simp only [d3, ↓reduceIte]
        exact ih .top { r with len := 3, ch := r.k0, walk := w3 } hw3
      simp only [d3, Bool.false_eq_true, ↓reduceIte]
      by_cases f3 : (k3 != r.k0) = true
      · simp only [f3, ↓reduceIte]
        exact ih .top { r with len := 3, ch := r.k0, walk := w3, k0 := k3 } hw3
      simp only [f3, Bool.false_eq_true, ↓reduceIte]
      rw [h.next _ false hw3]
      have hw4 := h.keep _ false hw3
      generalize w3.next tt false = p at hw4 ⊢
      obtain ⟨k4, w4⟩ := p
      simp only at hw4 ⊢
      rw [h.next _ false hw4]
      have hw5 := h.keep _ false hw4
      generalize w4.next tt false = p at hw5 ⊢
      obtain ⟨k5, w5⟩ := p
      simp only at hw5 ⊢
      exact ih .top { r with len := k4.toNat + 4, ch := r.k0, walk := w5, k0 := k5 } hw5

/-- One output call on `tt'` from `φ` of the walk does what it does on `tt`: the same bytes, room
and verdict, and the state moved by `φ`. -/
theorem sim_run (h : Sim tt tt' φ I) (small : Bool) (o : State) (avail : Nat) (ho : o.tt = tt)
    (hw : I o.walk) :
    run small (mapState tt' φ o) avail =
        { run small o avail with state := mapState tt' φ (run small o avail).state } ∧
      (run small o avail).state.tt = tt ∧ I (run small o avail).state.walk := by
  let r : Regs :=
    { len := o.stateOutLen, ch := o.stateOutCh, k0 := o.k0, walk := o.walk, crc := o.crc,
      avail, out := ByteArray.empty }
  have htt : (mapState tt' φ o).tt = tt' := rfl
  have hrnd : (mapState tt' φ o).randomised = o.randomised := rfl
  have hnb : (mapState tt' φ o).nblock = o.nblock := rfl
  have hregs :
      (⟨(mapState tt' φ o).stateOutLen, (mapState tt' φ o).stateOutCh, (mapState tt' φ o).k0,
        (mapState tt' φ o).walk, (mapState tt' φ o).crc, avail, ByteArray.empty⟩ : Regs) =
      mapRegs φ r := rfl
  unfold run
  simp only [htt, hrnd, hnb, hregs, ho]
  by_cases hs : (small || o.randomised) = true
  · simp only [hs, ↓reduceIte]
    have hl := sim_smallLoop h o.randomised o.nblock (o.nblock + 4) r hw
    rw [hl.1]
    exact ⟨rfl, ho, hl.2⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hl := sim_fastLoop h o.nblock (3 * o.nblock + 12) .top r hw
    rw [hl.1]
    rcases hres : fastLoop tt o.nblock (3 * o.nblock + 12) .top r with ⟨r', c⟩
    rw [hres] at hl
    cases c
    · exact ⟨rfl, ho, hl.2⟩
    · exact ⟨rfl, ho, hw⟩

end Bzip2.Bridge.Fn.BZ2_decompress
