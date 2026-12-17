import BZ2_hbMakeCodeLengths.MergeLoop

/-!
# `BZ2_hbMakeCodeLengths`: the lengths loop (`huffman.c:114-121`, nodes 41 to 44)

For each leaf `i` the C walks up `parent` (nodes 42 and 43, `huffman.c:117-118`) and stores the
number of steps in `len[i-1]` (node 44, `huffman.c:119-120`). `walk_loop` follows the Oracle's
`Chain.Reaches`, which `Walk.walkLoop_spec` gives for the Oracle's walk; `lengths_loop` is the
fold of `Walk.lengthStep` (`Walk.lengthsLoop_eq`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Chain Bzip2.Proofs.Huffman.Walk

variable {X : Env}

/-- A walk up valid parents stays within `N`. -/
theorem reaches_le {p : Array Nat} {N : Nat} (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N)
    {k r d : Nat} (hr : Reaches p k r d) : k ≤ N → k + d ≤ N := by
  induction hr with
  | root _ => intro h; omega
  | @step x r' d' hne _ ih =>
    intro _
    have := hv x hne
    have := ih this.2
    omega

/-- The `while` of the lengths loop (nodes 42 and 43, `huffman.c:117-118`): from node `k`
with `j` steps so far, the C reaches node 44 at the root `r`, `d` steps further, as
`Reaches p k r d` says. -/
theorem walk_loop (a N : Nat) (p : Array Nat) (P : Nat → Int) (hN : N < 516)
    (hP : ∀ j, 1 ≤ j → j ≤ N → P j = enc p[j]!)
    (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N) {k r d : Nat} (hr : Reaches p k r d) :
    1 ≤ k → k ≤ N → ∀ (j : Nat) (st : St) (s : GlobalState) (H W : Nat → Int),
    Mem3 s a H W P → j + d < 2 ^ 31 → st 19 = v32 k → st 20 = v32 j →
    st 24 = (PoisonOr.value (pP a) : SLLVM.Ptr) →
    ∃ st', Steps X 42 st s 44 st' s ∧ st' 19 = v32 r ∧ st' 20 = v32 ((j + d : Nat) : Int) ∧
      (∀ q, q ≠ 19 → q ≠ 20 → st' q = st q) := by
  induction hr with
  | @root x h0 =>
    intro h1 h2 j st s H W m hj h19 h20 h24
    have hPx : P x = -1 := by rw [hP x h1 h2, h0, enc_zero]
    have e := step42 (env X) st s a x m (by omega) (by rw [hPx]; exact ⟨by decide, by decide⟩)
      h19 h24
    rw [ite_of_false (by rw [hPx]; omega)] at e
    exact ⟨st, Steps.of_step e, h19, by rw [Nat.add_zero]; exact h20, fun _ _ _ => rfl⟩
  | @step x r' d' hne _ ih =>
    intro h1 h2 j st s H W m hj h19 h20 h24
    have hpx := hv x hne
    have hPx : P x = (p[x]! : Int) := by rw [hP x h1 h2, enc_pos hne]
    have e42 := step42 (env X) st s a x m (by omega)
      (by rw [hPx]; exact R32.of_nat (by omega)) h19 h24
    rw [ite_of_true (by rw [hPx]; omega)] at e42
    have e43 := step43 (env X) st s a x j m (by omega) (by omega) h19 h24 h20
    rw [hPx] at e43
    obtain ⟨st', hS, h19', h20', hk'⟩ := ih (by omega) hpx.2 (j + 1)
      (Function.update (Function.update st 19 (v32 (p[x]! : Int))) 20
        (v32 ((j + 1 : Nat) : Int))) s H W m (by omega)
      (by simp) (by simp) (by simp [h24])
    refine ⟨st', (Steps.of_step e42).trans ((Steps.of_step e43).trans hS), h19', ?_,
      fun q a1 a2 => ?_⟩
    · rw [h20', show j + 1 + d' = j + (d' + 1) by omega]
    · rw [hk' q a1 a2]; simp [a1, a2]

theorem lengthStep_size (p : Array Nat) (mx : Nat) (b : Array Nat × Bool) (i : Nat) :
    (lengthStep p mx b i).1.size = b.1.size := by
  unfold lengthStep; split <;> simp

theorem lengthFold_size (p : Array Nat) (mx : Nat) (len : Array Nat) (k : Nat) :
    ((List.range' 1 k).foldl (lengthStep p mx) (len, false)).1.size = len.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [foldl_range'_succ, lengthStep_size, ih]

/-- The lengths loop (nodes 41 to 44, `huffman.c:115-121`), after `k` leaves: `len[0..k)` holds
the Oracle's lengths and `tooLong` its flag. -/
theorem lengths_loop (al a : Nat) (ln fr : Pointer) (mx N : Nat) (p len : Array Nat)
    {H W P : Nat → Int} (hal : al ≤ 258) (hmx : mx < 2 ^ 31) (hNal : al ≤ N) (hN : N < 516)
    (hln : ln.id.id < a) (h64 : ln.offset.toNat + al ≤ 2 ^ 64) (hlen : len.size = al)
    (hP : ∀ j, 1 ≤ j → j ≤ N → P j = enc p[j]!)
    (hv : ∀ x : Nat, p[x]! ≠ 0 → x < p[x]! ∧ p[x]! ≤ N) (s0 : GlobalState) (hlive : Live s0 ln al)
    (st0 : St) (sA : GlobalState) (hX : Fix st0 a ln fr al mx) (m : Mem3 sA a H W P)
    (hlo : LenOut s0 sA a ln al) (h17 : st0 17 = f8 false) (h18 : st0 18 = v32 1) :
    ∀ k ≤ al, ∃ st s, Steps X 41 st0 sA 41 st s ∧ Fix st a ln fr al mx ∧
      st 18 = v32 ((k + 1 : Nat) : Int) ∧
      st 17 = f8 ((List.range' 1 k).foldl (lengthStep p mx) (len, false)).2 ∧
      Mem3 s a H W P ∧ LenOut s0 s a ln al ∧
      LenAt s ln ((List.range' 1 k).foldl (lengthStep p mx) (len, false)).1 k := by
  have hvp : ValidParents p (N + 1) := fun x hx => by have := hv x hx; omega
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨st0, sA, Steps.refl _ _ _, hX, h18, h17, m, hlo, fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨st, s, hS, hX1, h18', h17', m1, hlo1, hat⟩ := ih (by omega)
    set b := (List.range' 1 k).foldl (lengthStep p mx) (len, false) with hb
    have hbs : b.1.size = al := by rw [hb, lengthFold_size, hlen]
    -- node 41: leaf `k + 1`
    have e41 := step41 (env X) st s al (k + 1) (by omega) (by omega) hX1.s2 h18'
    rw [ite_of_true (by omega), ite_of_true (by omega)] at e41
    obtain ⟨r, d, hr, hwk⟩ := walkLoop_spec hvp 0 (k + 1)
    have hd := reaches_le hv hr (by omega)
    obtain ⟨st2, hS2, -, h20, hk2⟩ := walk_loop (X := X) a N p P hN hP hv hr (by omega)
      (by omega) 0 (Function.update (Function.update st 19 (v32 ((k + 1 : Nat) : Int))) 20
        (v32 0)) s H W m1 (by omega) (by simp) (by simp)
      (by simp; exact hX1.s24)
    have hst2 : ∀ q, q ≠ 19 → q ≠ 20 → st2 q = st q := fun q a1 a2 => by
      rw [hk2 q a1 a2]; simp [a1, a2]
    -- node 44: `len[i-1] = j; if (j > maxLen) tooLong = True; i++`
    have hlive1 := hlo1.live hlive
    obtain ⟨u, hu⟩ := hlive1.bits (off := 8 * (ln.offset.toNat + (k + 1 - 1))) (w := 8)
      (by omega)
    obtain ⟨s', e44, hSt⟩ := step44 (env X) st2 s (k + 1) (0 + d) mx ln (by omega) (by omega)
      (by omega) hmx h20 (by rw [hst2 18 (by omega) (by omega)]; exact h18')
      (by rw [hst2 0 (by omega) (by omega)]; exact hX1.s0)
      (by rw [hst2 3 (by omega) (by omega)]; exact hX1.s3) (by omega) u hu
    refine ⟨_, s', hS.trans ((Steps.of_step e41).trans (hS2.trans (Steps.of_step e44))),
      ?_, by simp, ?_, m1.keep hSt hln, hlo1.stored (j := k) (by omega) (by simpa using hSt),
      ?_⟩
    · refine Fix.of_eq hX1 (fun q hq => ?_)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hst2 q (by omega) (by omega)]
    · rw [foldl_range'_succ, Function.update_of_ne (by omega), Function.update_self,
        hst2 17 (by omega) (by omega), h17', show 1 + k = k + 1 by omega]
      unfold lengthStep
      rw [hwk]
      by_cases hc : mx < 0 + d
      · rw [ite_of_true hc, ite_of_true (by simpa using hc)]
      · rw [ite_of_false hc, ite_of_false (by simpa using hc)]
        rfl
    · intro j hj
      rw [foldl_range'_succ, show 1 + k = k + 1 by omega]
      have hset : ∀ (c : Array Nat × Bool) (v : Nat), c.1.size = al →
          ((c.1.set! (k + 1 - 1) v)[j]! = if j = k then v else c.1[j]!) := by
        intro c v hc
        rw [getElem!_set!]
        by_cases hjk : j = k
        · rw [ite_of_true ⟨by omega, by omega⟩, ite_of_true hjk]
        · rw [ite_of_false (by omega), ite_of_false hjk]
      have hL : (lengthStep p mx b (k + 1)).1[j]! = if j = k then 0 + d else b.1[j]! := by
        unfold lengthStep
        rw [hwk]
        split
        · exact hset b _ hbs
        · exact hset b _ hbs
      rw [hL]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_of_true rfl]
        simpa using hSt.same
      · rw [ite_of_false hjk]
        exact hSt.keep (hat j (by omega)) (Or.inr (by omega))

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
