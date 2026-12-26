import fn.sendMTFValues.State

/-!
# `sendMTFValues`: the initial fill of `len` (`compress.c:267-269`)

`fill_len`: from `fillCut`, the fill stores `BZ_GREATER_ICOST` (15) in the `alphaSize` first
entries of each of the six rows of `len`, changes nothing else, and reaches `compress.c:272`
(`bb88`).
-/

namespace Bzip2.Bridge.Fn.sendMTFValues

open Bzip2.Bridge

section
variable (E : Env) (sb so st vb vo alpha : Nat)

/-- The inner loop (`compress.c:268-269`): the labels and values it holds. -/
private def inner (t v : Nat) : Label :=
  .bb75 (BitVec.ofNat 32 v) (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha)
    (BitVec.ofNat 32 t)

private def outer (t : Nat) : Label :=
  .bb72 (BitVec.ofNat 32 t) (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
    (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha)

private def done : Label :=
  .bb88 (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
    (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha)

private theorem inner_loop (ha : alpha ≤ 258) (t : Nat) (ht : t < 6) :
    ∀ n v, v + n = alpha → ∀ m : Mem, Obj8 m sb (so + 55768) →
      ∃ m', Reach E (2 * n + 1) (inner sb so st vb vo alpha t v) m
          (.bb86 (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
            (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha) (BitVec.ofNat 32 t)) m' ∧
        Unchanged (fun b i => b = sb ∧ so + 37708 + 258 * t + v ≤ i ∧
          i < so + 37708 + 258 * t + alpha) m m' ∧
        ∀ j, v ≤ j → j < alpha → (bytesOf m' sb)[so + 37708 + 258 * t + j]! = .val 15 := by
  intro n
  induction n with
  | zero =>
    intro v hv m _
    refine ⟨m, Reach.block ?_, Unchanged.refl _ _, fun j h1 h2 => by omega⟩
    simp only [step, inner, bb75, run_bind, br_slt v alpha (by omega) (by omega),
      show ¬ v < alpha by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro v hv m hm
    have hlt : v < alpha := by omega
    obtain ⟨m1, s1, u1, b1⟩ := store_8 hm (so + 37708 + 258 * t + v) 15 (by omega)
    obtain ⟨m', r, u, f⟩ := ih (v + 1) (by omega) m1 (u1.obj8 hm)
    have h1 : Reach E 1 (inner sb so st vb vo alpha t v) m
        (.bb77 (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0) (.mem (st + 2 : Nat) 0)
          (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha) (BitVec.ofNat 32 t)
          (BitVec.ofNat 32 v)) m := by
      refine Reach.block ?_
      simp only [step, inner, bb75, run_bind, br_slt v alpha (by omega) (by omega), hlt,
        decide_true, ↓reduceIte, run_pure]
    have h2 : Reach E 1 (.bb77 (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha)
          (BitVec.ofNat 32 t) (BitVec.ofNat 32 v)) m
        (inner sb so st vb vo alpha t (v + 1)) m1 := by
      refine Reach.block ?_
      have g1 : (gep (.mem sb so) [37708]).run m = .ok (.mem sb (so + 37708 : Nat), m) := by
        exact_mod_cast gep1 hm so 37708 (by omega) (by omega) (by omega) (by omega)
      have g2 : (gep (.mem sb (so + 37708 : Nat)) [(t : Int) * 258]).run m =
          .ok (.mem sb (so + 37708 + 258 * t : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3; push_cast; ring
      have g3 : (gep (.mem sb (so + 37708 + 258 * t : Nat)) [(v : Int)]).run m =
          .ok (.mem sb (so + 37708 + 258 * t + v : Nat), m) := by
        rw [gep1 hm _ _ (by omega) (by omega) (by omega) (by omega)]
        congr 3
      simp only [step, bb77, inner, run_bind, run_pure, bits_simp, g1, g2, g3,
        idx32 t (by omega), idx32 v (by omega), s1, inc32 v (by omega)]
    refine ⟨m', ?_, (u1.mono ?_).trans (u.mono ?_), ?_⟩
    · rw [show 2 * (n + 1) + 1 = 1 + 1 + (2 * n + 1) by omega]
      exact (h1.trans h2).trans r
    · rintro b i ⟨e1, e2⟩; exact ⟨e1, by omega, by omega⟩
    · rintro b i ⟨e1, e2, e3⟩; exact ⟨e1, by omega, e3⟩
    · intro j hj1 hj2
      rcases Nat.eq_or_lt_of_le hj1 with e | hj
      · subst e
        rw [u.byte (u1.obj8 hm).lt (by omega), b1]
      · exact f j hj hj2

private theorem outer_loop (ha : alpha ≤ 258) :
    ∀ n t, t + n = 6 → ∀ m : Mem, Obj8 m sb (so + 55768) →
      ∃ m', Reach E (n * (2 * alpha + 3) + 1) (outer sb so st vb vo alpha t) m
          (done sb so st vb vo alpha) m' ∧
        Unchanged (fun b i => b = sb ∧ so + 37708 + 258 * t ≤ i ∧ i < so + 37708 + 1548) m m' ∧
        ∀ t', t ≤ t' → t' < 6 → ∀ j < alpha,
          (bytesOf m' sb)[so + 37708 + 258 * t' + j]! = .val 15 := by
  intro n
  induction n with
  | zero =>
    intro t ht m _
    refine ⟨m, ?_, Unchanged.refl _ _, fun t' h1 h2 => by omega⟩
    rw [Nat.zero_mul]
    refine Reach.block ?_
    simp only [step, outer, done, bb72, run_bind,
      show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega),
      show ¬ t < 6 by omega, decide_false, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro t ht m hm
    have hlt : t < 6 := by omega
    obtain ⟨m1, r1, u1, f1⟩ := inner_loop E sb so st vb vo alpha ha t hlt alpha 0 (by omega) m hm
    obtain ⟨m', r, u, f⟩ := ih (t + 1) (by omega) m1 (u1.obj8 hm)
    have h1 : Reach E 1 (outer sb so st vb vo alpha t) m (inner sb so st vb vo alpha t 0) m := by
      refine Reach.block ?_
      simp only [step, outer, bb72, run_bind,
        show (6 : BitVec 32) = BitVec.ofNat 32 6 from rfl, br_slt t 6 (by omega) (by omega), hlt,
        decide_true, ↓reduceIte, run_pure]
      rfl
    have h2 : Reach E 1 (.bb86 (.mem sb so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem vb vo) (BitVec.ofNat 32 alpha)
          (BitVec.ofNat 32 t)) m1 (outer sb so st vb vo alpha (t + 1)) m1 := by
      refine Reach.block ?_
      simp only [step, bb86, outer, run_bind, run_pure, bits_simp, inc32 t (by omega)]
    refine ⟨m', ?_, (u1.mono ?_).trans (u.mono ?_), ?_⟩
    · rw [show (n + 1) * (2 * alpha + 3) + 1 =
        1 + (2 * alpha + 1) + 1 + (n * (2 * alpha + 3) + 1) by ring]
      exact ((h1.trans r1).trans h2).trans r
    · rintro b i ⟨e1, e2, e3⟩; exact ⟨e1, by omega, by omega⟩
    · rintro b i ⟨e1, e2, e3⟩; exact ⟨e1, by omega, e3⟩
    · intro t' ht1 ht2 j hj
      rcases Nat.eq_or_lt_of_le ht1 with e | ht'
      · subst e
        rw [u.byte (u1.obj8 hm).lt (by omega)]
        exact f1 j (by omega) hj
      · exact f t' ht' ht2 j hj

end

/-- **The initial fill of `len`** (`compress.c:267-269`), for every `alphaSize` up to 258: from
`fillCut` the run reaches `compress.c:272` (`bb88`) with `len[t][v] = 15` for all six `t` and
all `v < alphaSize`, and nothing else changed. -/
theorem fill_len (E : Env) (c : Call) (st : Nat) (m : Mem) (hm : Obj8 m c.sb (c.so + 55768))
    (ha : c.alpha ≤ 258) :
    ∃ m', Reach E (6 * (2 * c.alpha + 3) + 1) (fillCut c st) m
        (.bb88 (.mem c.sb c.so) (.mem (st : Nat) 0) (.mem (st + 1 : Nat) 0)
          (.mem (st + 2 : Nat) 0) (.mem (st + 3 : Nat) 0) (.mem c.vb c.vo)
          (BitVec.ofNat 32 c.alpha)) m' ∧
      Unchanged (InField c 37708 1548) m m' ∧
      ∀ t < 6, ∀ v < c.alpha, (bytesOf m' c.sb)[c.so + 37708 + 258 * t + v]! = .val 15 := by
  obtain ⟨m', r, u, f⟩ := outer_loop E c.sb c.so st c.vb c.vo c.alpha ha 6 0 rfl m hm
  exact ⟨m', r, u.mono fun _ _ ⟨e1, e2, e3⟩ => ⟨e1, by omega, e3⟩,
    fun t ht v hv => f t (by omega) ht v hv⟩

end Bzip2.Bridge.Fn.sendMTFValues
