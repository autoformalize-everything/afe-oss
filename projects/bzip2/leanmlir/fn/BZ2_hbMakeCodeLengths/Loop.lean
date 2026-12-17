import BZ2_hbMakeCodeLengths.Trip

/-!
# `BZ2_hbMakeCodeLengths`: the outer loop (`huffman.c:82-147`)

`outer_loop` repeats `trip` (node 5 to node 45) until `tooLong` is false (node 45 to 48, the
`break` of `huffman.c:123`), with the scaling of `huffman.c:142-146` (`flatten_loop`) between
trips, as the loop of the Oracle's `outer` with `Outer.body` (`Outer.outer_eq`). It ends because
the Oracle's measure `Outer.mu` (the sum of the leaf counts) falls on every trip that goes on
(`Outer.body_yield`, with the Oracle's `Tree.pass_spec`).
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Outer

variable {X : Env}

/-- The outer loop, from its head (node 5) to `return` (node 49): `len[0..alphaSize)` holds the
lengths of the Oracle's loop from the state `b`. -/
theorem outer_loop (al a : Nat) (ln fr : Pointer) (mx : Nat) (s0 : GlobalState)
    (hal2 : 2 ≤ al) (hal : al ≤ 258) (hmx15 : 15 ≤ mx) (hmx : mx < 2 ^ 31) (hln : ln.id.id < a)
    (h64 : ln.offset.toNat + al ≤ 2 ^ 64) (hlive : Live s0 ln al) :
    ∀ (d : Nat) (b : Array Nat × Array Nat), mu al b = d → Inv al b →
    (∀ j : Nat, b.1[j]! < 2 ^ 31) → mu al b + al ≤ 2 ^ 23 →
    ∀ (st : St) (s : GlobalState) (H P : Nat → Int), Fix st a ln fr al mx →
    Mem3 s a H (wf b.1) P → LenOut s0 s a ln al →
    ∃ st' s', Steps X 5 st s 49 st' s' ∧ LenOut s0 s' a ln al ∧
      LenAt s' ln (forIn (m := Id) Lean.Loop.mk b (body al mx)).2 al := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro b hbd hinv hwb hmu st s H P hX m hlo
  obtain ⟨w, len⟩ := b
  obtain ⟨st1, s1, H1, P1, hS1, hX1, h17, m1, hlo1, hat1, hwb1⟩ :=
    trip (X := X) al a ln fr mx s0 w len hal2 hal hmx hln h64 hlive hinv hwb hmu st s hX m hlo
  rw [forIn_loop_unfold]
  cases hc : (pass w al mx len).2.2 with
  | false =>
    have hbody : body al mx () (w, len) =
        ForInStep.done ((pass w al mx len).1, (pass w al mx len).2.1) := by
      unfold body; simp [hc]
    rw [hbody]
    have e45 := step45 (env X) st1 s1 false (by rw [h17, hc])
    simp only [Bool.false_eq_true, ite_false] at e45
    have e48 := step48 (env X) (Function.update st1 21 (st1 21)) s1
    exact ⟨_, s1, hS1.trans ((Steps.of_step e45).trans (Steps.of_step e48)), hlo1, hat1⟩
  | true =>
    have hbody : body al mx () (w, len) =
        ForInStep.yield (flatten (pass w al mx len).1 al, (pass w al mx len).2.1) := by
      unfold body; simp [hc]
    rw [hbody]
    obtain ⟨hinv', hlt⟩ := body_yield hal2 hal hmx15 (Tree.pass_spec al mx) hinv hbody
    have e45 := step45 (env X) st1 s1 true (by rw [h17, hc])
    simp only [ite_true] at e45
    have hpw := (Tree.pass_spec al mx w len hal2 hal hinv.1 hinv.2.1 hinv.2.2).1
    obtain ⟨st2, s2, hS2, hX2, h212, m2, hs2⟩ :=
      flatten_loop (X := X) al a ln fr mx (pass w al mx len).1 hal hpw hwb1
        (Function.update st1 21 (v32 1)) s1 (hX1.upd (k := 21) (by omega) (v32 1)) (by simp) m1
        al le_rfl
    have e46 := step46 (env X) st2 s2 al (al + 1) (by omega) (by omega) hX2.s2 h212
    rw [ite_of_false (by omega)] at e46
    rw [← flatten_eq] at m2
    obtain ⟨st3, s3, hS3, hlo3, hat3⟩ :=
      ih (mu al (flatten (pass w al mx len).1 al, (pass w al mx len).2.1))
        (by rw [← hbd]; exact hlt) _ rfl hinv' (flatten_lt _ al hwb1) (by omega) st2 s2 H1 P1 hX2 m2
        (hlo1.same hs2 hln)
    exact ⟨st3, s3, hS1.trans ((Steps.of_step e45).trans (hS2.trans ((Steps.of_step e46).trans
      hS3))), hlo3, hat3⟩

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
