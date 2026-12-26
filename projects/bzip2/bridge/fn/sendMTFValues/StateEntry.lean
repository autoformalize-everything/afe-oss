import fn.sendMTFValues.StateFrame

/-!
# `sendMTFValues`: the entry block (`compress.c:239-266`)

`entry_reaches`: from the entry, `bb` allocates the four stack objects, loads `s->mtfv` and
`s->verbosity`, and (no message, `verbosity < 2`) `bb68` computes `alphaSize`; after two blocks
the run is at the first section (`fillCut`), where `AtCut` holds and every object of the caller is
as it was.
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

/-- A new stack object of `n` bytes, at the address `a`. -/
private def slot (n a : Nat) : Obj :=
  { bytes := Array.replicate n .undef, kind := .stack, addr := some a }

private theorem push_old {m : Mem} {o : Obj} {b : Nat} (h : b < m.size) :
    (m.push o)[b]? = m[b]? := by
  rw [Array.getElem?_push, if_neg (by omega)]

private theorem local_push (m : Mem) (n a : Nat) : Local (m.push (slot n a)) m.size n :=
  ⟨slot n a, by simp, rfl, rfl, rfl, by simp [slot]⟩

private theorem local_keep {m : Mem} {o : Obj} {b n : Nat} (h : Local m b n) :
    Local (m.push o) b n := by
  obtain ⟨x, hx, h'⟩ := h
  refine ⟨x, ?_, h'⟩
  have : b < m.size := lt_of_get? hx
  rw [push_old this]
  exact hx

/-- The four stack objects pushed after `m`, at whatever addresses the placement gives. -/
private theorem entry_memory (E : Env) (c : Call) (m : Mem) (h : AtEntry E c m) :
    ∃ a1 a2 a3 a4 : Nat,
      let m1 := m.push (slot 12 a1)
      let m2 := m1.push (slot 24 a2)
      let m3 := m2.push (slot 6 a3)
      let m4 := m3.push (slot 16 a4)
      (alloca E 12).run m = .ok (.mem (m.size : Nat) 0, m1) ∧
      (alloca E 24).run m1 = .ok (.mem (m.size + 1 : Nat) 0, m2) ∧
      (alloca E 6).run m2 = .ok (.mem (m.size + 2 : Nat) 0, m3) ∧
      (alloca E 16).run m3 = .ok (.mem (m.size + 3 : Nat) 0, m4) ∧
      (∀ b < m.size, m4[b]? = m[b]?) ∧ Locals m4 c m.size ∧ StackRoom E m4 5216 := by
  have hs : Mem.stackUse m + 5312 ≤ E.stack := h.stack
  have hr : Mem.reserve 12 = 16 ∧ Mem.reserve 24 = 32 ∧ Mem.reserve 6 = 16 ∧
      Mem.reserve 16 = 32 := by decide
  have use : ∀ (x : Mem) (n a : Nat), Mem.stackUse (x.push (slot n a)) =
      Mem.stackUse x + Mem.reserve n := by
    intro x n a
    rw [Mem.stackUse_push_stack _ _ rfl rfl]
    simp [slot]
  refine ⟨E.stackPlace m 12, ?_⟩
  refine ⟨E.stackPlace (m.push (slot 12 (E.stackPlace m 12))) 24, ?_⟩
  refine ⟨E.stackPlace ((m.push (slot 12 (E.stackPlace m 12))).push
    (slot 24 (E.stackPlace (m.push (slot 12 (E.stackPlace m 12))) 24))) 6, ?_⟩
  refine ⟨E.stackPlace (((m.push (slot 12 (E.stackPlace m 12))).push
    (slot 24 (E.stackPlace (m.push (slot 12 (E.stackPlace m 12))) 24))).push
    (slot 6 (E.stackPlace ((m.push (slot 12 (E.stackPlace m 12))).push
    (slot 24 (E.stackPlace (m.push (slot 12 (E.stackPlace m 12))) 24))) 6))) 16, ?_⟩
  intro m1 m2 m3 m4
  have z1 : m1.size = m.size + 1 := by simp [m1]
  have z2 : m2.size = m.size + 2 := by simp [m2, z1]
  have z3 : m3.size = m.size + 3 := by simp [m3, z2]
  have u1 : Mem.stackUse m1 = Mem.stackUse m + 16 := by rw [← hr.1]; exact use _ _ _
  have u2 : Mem.stackUse m2 = Mem.stackUse m + 48 := by
    have : Mem.stackUse m2 = Mem.stackUse m1 + Mem.reserve 24 := use _ _ _
    omega
  have u3 : Mem.stackUse m3 = Mem.stackUse m + 64 := by
    have : Mem.stackUse m3 = Mem.stackUse m2 + Mem.reserve 6 := use _ _ _
    omega
  have u4 : Mem.stackUse m4 = Mem.stackUse m + 96 := by
    have : Mem.stackUse m4 = Mem.stackUse m3 + Mem.reserve 16 := use _ _ _
    omega
  have keep : ∀ b < m.size, m4[b]? = m[b]? := by
    intro b hb
    simp only [m4, m3, m2, m1]
    rw [push_old (by simp; omega), push_old (by simp; omega), push_old (by simp; omega),
      push_old hb]
  have l1 : Local m4 m.size 12 :=
    local_keep (local_keep (local_keep (local_push m 12 _)))
  have l2 : Local m4 (m.size + 1) 24 := by
    rw [← z1]
    exact local_keep (local_keep (local_push m1 24 _))
  have l3 : Local m4 (m.size + 2) 6 := by
    rw [← z2]
    exact local_keep (local_push m2 6 _)
  have l4 : Local m4 (m.size + 3) 16 := by
    rw [← z3]
    exact local_push m3 16 _
  refine ⟨run_alloca E 12 m (by omega), ?_, ?_, ?_, keep, ⟨l1, l2, l3, l4, h.hyps.s_obj.lt,
    h.hyps.v_obj.lt, h.hyps.z_obj.lt⟩, ?_⟩
  · rw [run_alloca E 24 m1 (by omega), z1]
    rfl
  · rw [run_alloca E 6 m2 (by omega), z2]
    rfl
  · rw [run_alloca E 16 m3 (by omega), z3]
    rfl
  · show Mem.stackUse m4 + 5216 ≤ E.stack
    omega

/-- The caller's objects as they were, so the facts that read them hold. -/
private theorem atCut_of_entry {E : Env} {c : Call} {m m' : Mem} (h : AtEntry E c m)
    (keep : ∀ b < m.size, m'[b]? = m[b]?) (hl : Locals m' c m.size) (hs : StackRoom E m' 5216) :
    AtCut E c m.size m' := by
  have sb := h.hyps.s_obj.lt
  have vb := h.hyps.v_obj.lt
  have zb := h.hyps.z_obj.lt
  have bs : bytesOf m' c.sb = bytesOf m c.sb := by unfold bytesOf; rw [keep _ sb]
  have bv : bytesOf m' c.vb = bytesOf m c.vb := by unfold bytesOf; rw [keep _ vb]
  have bz : bytesOf m' c.zb = bytesOf m c.zb := by unfold bytesOf; rw [keep _ zb]
  have obj : ∀ b n, b < m.size → Obj8 m b n → Obj8 m' b n := by
    rintro b n hb ⟨o, ho, h'⟩
    exact ⟨o, by rw [keep _ hb]; exact ho, h'⟩
  have writer : bsW.Holds m' c.sb c.so c.zb c.zo c.Z c.buff c.live := by
    obtain ⟨⟨os, ho, h'⟩, ⟨oz, hz, h''⟩⟩ := h.hyps.writer
    exact ⟨⟨os, by rw [keep _ sb]; exact ho, h'⟩, ⟨oz, by rw [keep _ zb]; exact hz, h''⟩⟩
  refine ⟨?_, ⟨by rw [bz]; exact h.room.fits, h.room.lt⟩, hl, hs⟩
  · exact
      { h.hyps with
        writer := writer
        s_obj := obj _ _ sb h.hyps.s_obj
        v_obj := obj _ _ vb h.hyps.v_obj
        z_obj := obj _ _ zb h.hyps.z_obj
        mtfv_ptr := by rw [bs]; exact h.hyps.mtfv_ptr
        zbits_ptr := by rw [bs]; exact h.hyps.zbits_ptr
        nMTF_word := by rw [bs]; exact h.hyps.nMTF_word
        nInUse_word := by rw [bs]; exact h.hyps.nInUse_word
        verbosity_word := by rw [bs]; exact h.hyps.verbosity_word
        mtfv_bytes := by rw [bv]; exact h.hyps.mtfv_bytes
        inUse_bytes := by rw [bs]; exact h.hyps.inUse_bytes
        mtfFreq_words := by rw [bs]; exact h.hyps.mtfFreq_words }
/-- **The entry block** (`compress.c:239-266`): in two blocks (`bb`, `bb68`) the four stack
objects are allocated and the run is at the first section, `fillCut`, where the facts of a cut
hold. Every object of the caller is as it was. -/
theorem entry_reaches (E : Env) (c : Call) (m : Mem) (h : AtEntry E c m) :
    ∃ m', Reach E 2 (entryCut c) m (fillCut c m.size) m' ∧ AtCut E c m.size m' ∧
      (∀ b < m.size, m'[b]? = m[b]?) ∧ m'.size = m.size + 4 := by
  obtain ⟨a1, a2, a3, a4, e1, e2, e3, e4, keep, hl, hs⟩ := entry_memory E c m h
  generalize hm4 : (((m.push (slot 12 a1)).push (slot 24 a2)).push (slot 6 a3)).push (slot 16 a4)
    = m4 at e4 keep hl hs
  have hc := atCut_of_entry h keep hl hs
  refine ⟨m4, ?_, hc, keep, by rw [← hm4]; simp⟩
  have H := hc.hyps
  have so8 := H.s_align
  have hin := H.nInUse_le
  have g72 : (gep (.mem c.sb c.so) [72]).run m4 = .ok (.mem c.sb (c.so + 72 : Nat), m4) := by
    exact_mod_cast gep1 H.s_obj c.so 72 (by omega) (by omega) (by omega) (by omega)
  have l72 : (loadPtr (.mem c.sb (c.so + 72 : Nat)) 8).run m4 = .ok (.mem c.vb c.vo, m4) :=
    load_ptr H.s_obj (c.so + 72) 8 _ (by omega) (by omega) H.mtfv_ptr
  have g656 : (gep (.mem c.sb c.so) [656]).run m4 = .ok (.mem c.sb (c.so + 656 : Nat), m4) := by
    exact_mod_cast gep1 H.s_obj c.so 656 (by omega) (by omega) (by omega) (by omega)
  have l656 : (load 32 (.mem c.sb (c.so + 656 : Nat)) 8).run m4 =
      .ok (Bits.ofBitVec c.verbosity, m4) :=
    load_32 H.s_obj (c.so + 656) 8 _ (by omega) (by omega) H.verbosity_word
  have g124 : (gep (.mem c.sb c.so) [124]).run m4 = .ok (.mem c.sb (c.so + 124 : Nat), m4) := by
    exact_mod_cast gep1 H.s_obj c.so 124 (by omega) (by omega) (by omega) (by omega)
  have l124 : (load 32 (.mem c.sb (c.so + 124 : Nat)) 4).run m4 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.nInUse), m4) :=
    load_32 H.s_obj (c.so + 124) 4 _ (by omega) (by omega) H.nInUse_word
  have verb : BitVec.sle (3 : BitVec 32) c.verbosity = false := by
    have := H.verbosity_lt
    rw [BitVec.sle, show (3 : BitVec 32).toInt = 3 from rfl]
    exact decide_eq_false (by omega)
  have add2 : (add true false (Bits.ofBitVec (BitVec.ofNat 32 c.nInUse))
      (Bits.ofBitVec (2 : BitVec 32))).run m4 =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 c.alpha), m4) := by
    rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      run_add_nsw (by rw [bsW.saddOverflow_ofNat32 _ _ (by omega)]; simp), bsW.ofNat_add32]
    rfl
  have b1 : Reach E 1 (entryCut c) m
      (.bb68 (.mem c.sb c.so) (.mem (m.size : Nat) 0) (.mem (m.size + 1 : Nat) 0)
        (.mem (m.size + 2 : Nat) 0) (.mem (m.size + 3 : Nat) 0) (.mem c.vb c.vo)) m4 := by
    refine Reach.block ?_
    simp only [step, entryCut, bb, run_bind, run_pure, bits_simp, e1, e2, e3, e4, g72, l72, g656,
      l656, Bits.run_branch, verb, Bool.false_eq_true, ↓reduceIte]
  have b2 : Reach E 1 (.bb68 (.mem c.sb c.so) (.mem (m.size : Nat) 0) (.mem (m.size + 1 : Nat) 0)
        (.mem (m.size + 2 : Nat) 0) (.mem (m.size + 3 : Nat) 0) (.mem c.vb c.vo)) m4
      (fillCut c m.size) m4 := by
    refine Reach.block ?_
    simp only [step, bb68, fillCut, run_bind, run_pure, bits_simp, g124, l124, add2]
    rfl
  exact b1.trans b2

end Bzip2.Bridge.Fn.sendMTFValues
