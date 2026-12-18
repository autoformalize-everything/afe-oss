import fn.BZ2_hbMakeCodeLengths.Trip

/-!
# `BZ2_hbMakeCodeLengths`: the outer loop

The `while (True)` loop (`huffman.c:82-147`) from `bb40` to the return: the Oracle's loop of
`Outer.body`, by strong induction on its measure `Outer.mu` (the sum of the leaves' counts), which
falls on every trip that goes on (`Outer.body_yield`, given `Tree.pass_spec`).
-/

namespace Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths

open Bzip2.Bridge
open Bzip2.Proofs.Huffman.Loops (forIn_loop_unfold)
open Bzip2.Proofs.Huffman.Pass (pass flatten)
open Bzip2.Proofs.Huffman.Outer (Inv mu body flatten_eq body_yield)

section
variable {E : Env} {m : Mem} {lb : Nat} {ol : Obj}

/-- **The outer loop** (`huffman.c:82-147`), from `bb40` to the return: the `len` bytes end up
holding the lengths of the Oracle's loop of `body`. -/
theorem outer_loop (lo α mx : Nat) (h2 : 2 ≤ α) (h258 : α ≤ 258) (hmx : mx < 2 ^ 31)
    (hmx15 : 15 ≤ mx) (hlb : lb < m.size) (hol : ol.live = true) (how : ol.writable = true) :
    ∀ M (s : Array Nat × Array Nat) (LBs : Array Byte) (H W P : Nat → Option Nat), mu α s ≤ M →
      Inv α s → (∀ j : Nat, s.1[j]! < 2 ^ 31) → mu α s + α ≤ 2 ^ 23 → lo + α ≤ LBs.size →
      (∀ j, 1 ≤ j → j ≤ α → W j = some s.1[j]!) →
      ∃ k ≤ 1500600 * (M + 1), ∃ H' W' P' : Nat → Option Nat, ∀ fuel,
        (Step.run (step E) (fuel + k) (.bb40 (.mem lb (lo : Int)) (BitVec.ofNat 32 α)
          (BitVec.ofNat 32 mx) (.mem m.size 0) (.mem (m.size + 1) 0) (.mem (m.size + 2) 0))).run
          (St E m lb ol LBs H W P) =
        .ok ((), St E m lb ol (putLens LBs lo (forIn (m := Id) Lean.Loop.mk s (body α mx)).2 α)
          H' W' P') := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro s LBs H W P hM hinv hwlt hmu hlo hW
  obtain ⟨w, len⟩ := s
  obtain ⟨k1, hk1, H1, W1, P1, hW1, hwlt1, hrun1⟩ := trip_run (E := E) (m := m) (lb := lb)
    (ol := ol) lo H W P LBs α mx w len h2 h258 hmx hlb hol how hlo hinv hwlt hmu hW
  cases hf : (pass w α mx len).2.2 with
  | false =>
    have hb : body α mx () (w, len) =
        ForInStep.done ((pass w α mx len).1, (pass w α mx len).2.1) := by
      unfold body
      simp only [hf]
      rfl
    rw [forIn_loop_unfold, hb]
    refine ⟨k1 + 2, by omega, H1, W1, P1, fun fuel => ?_⟩
    rw [show fuel + (k1 + 2) = fuel + 2 + k1 by omega, hrun1, hf, blk292_done]
  | true =>
    have hb : body α mx () (w, len) =
        ForInStep.yield (flatten (pass w α mx len).1 α, (pass w α mx len).2.1) := by
      unfold body
      simp only [hf]
      rfl
    obtain ⟨hws, hls, hleaf⟩ := hinv
    have hps := Bzip2.Proofs.Huffman.Tree.pass_spec α mx w len h2 h258 hws hls hleaf
    have hy := body_yield h2 h258 hmx15 (Bzip2.Proofs.Huffman.Tree.pass_spec α mx)
      ⟨hws, hls, hleaf⟩ hb
    obtain ⟨k2, hk2, W2, hW2, hrun2⟩ := flatten_loop (E := E) (m := m) (lb := lb) (ol := ol)
      (LB := putLens LBs lo (pass w α mx len).2.1 α) (.mem lb (lo : Int)) (BitVec.ofNat 32 mx)
      H1 P1 α h258 α 0 W1 (pass w α mx len).1 (by omega) hps.1 hW1 hwlt1
    rw [Nat.zero_add, ← flatten_eq] at hW2
    obtain ⟨k3, hk3, H3, W3, P3, hrun3⟩ := ih (mu α (flatten (pass w α mx len).1 α,
      (pass w α mx len).2.1)) (by have := hy.2; omega)
      (flatten (pass w α mx len).1 α, (pass w α mx len).2.1)
      (putLens LBs lo (pass w α mx len).2.1 α) H1 W2 P1 le_rfl hy.1
      (flatten_lt _ α hwlt1) (by have := hy.2; omega) (by rw [putLens_size]; exact hlo) hW2
    rw [putLens_putLens] at hrun3
    rw [forIn_loop_unfold, hb]
    refine ⟨k1 + 1 + k2 + k3, by have := hy.2; omega, H3, W3, P3, fun fuel => ?_⟩
    rw [show fuel + (k1 + 1 + k2 + k3) = fuel + k3 + k2 + 1 + k1 by omega, hrun1, hf,
      blk292_more, hrun2]
    exact hrun3 fuel

end

end Bzip2.Bridge.Fn.BZ2_hbMakeCodeLengths
