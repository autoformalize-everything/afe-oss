import BZ2_hbMakeCodeLengths.Loop

/-!
# `BZ2_hbMakeCodeLengths` refines the Oracle's `makeCodeLengths` (L2)

`hbMakeCodeLengths_refines` is about `sem X`, the imported program `fn` (`Program.lean`) run by
the track's CFG semantics: on any memory where `freq` points at the `alphaSize` counts `F` and
`len` at `alphaSize` bytes of a live block, with `2 ≤ alphaSize ≤ 258`, the counts adding up to
at most `2^22` and `15 ≤ maxLen < 2^31`, the run has no UB and returns (`sem` is UB on a run that
never returns), changes nothing outside `len[0..alphaSize)` but the three local arrays it
allocates, and leaves in `len[0..alphaSize)` the low bytes of the Oracle's
`Bzip2.Oracle.Compress.Huffman.makeCodeLengths F maxLen`.
-/

namespace Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths

open LeanMLIR Bzip2LeanMLIR.CFG
open Bzip2.Oracle.Compress.Huffman Bzip2.Proofs.Huffman Bzip2.Proofs.Huffman.Loops
  Bzip2.Proofs.Huffman.Pass Bzip2.Proofs.Huffman.Outer

/-- The arguments `(len, freq, alphaSize, maxLen)`: two pointers and two `Int32`s. -/
def args (ln fr : Pointer) (al mx : Nat) : HVector TyDenote.toType fn.argTys :=
  (show SLLVM.Ptr from .value ln) ::ₕ (show SLLVM.Ptr from .value fr) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 al)) ::ₕ
  (show LLVM.IntW 32 from .value (BitVec.ofNat 32 mx)) ::ₕ .nil

theorem v32_nat (n : Nat) : v32 (n : Int) = PoisonOr.value (BitVec.ofNat 32 n) := by
  simp only [v32, BitVec.ofInt_natCast]

/-- What a run from `s` changes: the allocator moves on by the three local arrays (`alloca`s at
block ids `a .. a + 2`, `a = s.alloc.nextFreeBlock`), every other block but `len`'s is as in
`s`, and `len`'s block keeps its length and every bit outside `len[0..al)`. -/
def Out (s s' : GlobalState) (ln : Pointer) (al : Nat) : Prop :=
  s'.alloc.nextFreeBlock = s.alloc.nextFreeBlock + 3 ∧
  (∀ b : BlockId, (b.id < s.alloc.nextFreeBlock ∨ s.alloc.nextFreeBlock + 3 ≤ b.id) →
    b ≠ ln.id → s'.mem.mem[b]? = s.mem.mem[b]?) ∧
  ∃ n, ∃ B B' : BitVec (8 * n), s.mem.mem[ln.id]? = some (.live ⟨n, B⟩) ∧
    s'.mem.mem[ln.id]? = some (.live ⟨n, B'⟩) ∧
    ∀ k, (k < 8 * ln.offset.toNat ∨ 8 * (ln.offset.toNat + al) ≤ k) → B'.getLsbD k = B.getLsbD k

theorem out_of_lenOut {s s' : GlobalState} {ln : Pointer} {al : Nat}
    (h : LenOut (alloc3 s) s' s.alloc.nextFreeBlock ln al)
    (hln : ln.id.id < s.alloc.nextFreeBlock) : Out s s' ln al := by
  obtain ⟨h1, h2, n, B, B', e0, e1, h3⟩ := h
  refine ⟨by rw [h1]; rfl, fun b hb hne => (h2 b hb hne).trans (same_alloc3 s b hb), n, B, B',
    (same_alloc3 s ln.id (Or.inl hln)).symm.trans e0, e1, h3⟩

/-! ### The Oracle's initial weights -/

theorem initStep_get (F w : Array Nat) (k j : Nat) (hk : k + 1 < w.size) :
    (initStep F w k)[j]! =
      if j = k + 1 then (if F[k]! = 0 then 1 else F[k]!) * 256 else w[j]! := by
  unfold initStep
  rw [getElem!_set!]
  by_cases hj : j = k + 1
  · have hc : k + 1 = j ∧ k + 1 < w.size := ⟨hj.symm, hk⟩
    rw [ite_of_true hc, ite_of_true hj]
    by_cases hz : F[k]! = 0 <;> simp [hz, Nat.shiftLeft_eq]
  · have hc : ¬ (k + 1 = j ∧ k + 1 < w.size) := fun h => hj h.1.symm
    rw [ite_of_false hc, ite_of_false hj]

/-- The weights `huffman.c:79-80` sets: leaf `j` has `max (freq[j-1], 1) * 256`. -/
theorem initWeight_get (F : Array Nat) (j : Nat) :
    (initWeight F)[j]! =
      if 1 ≤ j ∧ j ≤ F.size then (if F[j - 1]! = 0 then 1 else F[j - 1]!) * 256 else 0 := by
  rw [initWeight_eq]
  suffices h : ∀ k ≤ F.size,
      ((List.range' 0 k).foldl (initStep F) (Array.replicate (F.size * 2 + 2) 0))[j]! =
        if 1 ≤ j ∧ j ≤ k then (if F[j - 1]! = 0 then 1 else F[j - 1]!) * 256 else 0 from
    h F.size le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    simp only [List.range'_zero, List.foldl_nil]
    rw [getElem!_replicate]
    have hc : ¬ (1 ≤ j ∧ j ≤ 0) := by omega
    rw [ite_of_false hc]
    split <;> rfl
  | succ k ih =>
    intro hk
    rw [foldl_range'_succ, Nat.zero_add]
    have hsz := (initWeight_fold F k (by omega)).1
    rw [initStep_get F _ k j (by omega), ih (by omega)]
    by_cases hj : j = k + 1
    · subst hj
      have hc : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := ⟨by omega, le_rfl⟩
      rw [ite_of_true (rfl : k + 1 = k + 1), ite_of_true hc, Nat.add_sub_cancel]
    · rw [ite_of_false hj]
      by_cases h1 : 1 ≤ j ∧ j ≤ k
      · have h1' : 1 ≤ j ∧ j ≤ k + 1 := ⟨h1.1, by omega⟩
        rw [ite_of_true h1, ite_of_true h1']
      · have h1' : ¬ (1 ≤ j ∧ j ≤ k + 1) := by omega
        rw [ite_of_false h1, ite_of_false h1']

theorem freq_le_sum (F : Array Nat) {i : Nat} (hi : i < F.size) :
    F[i]! ≤ ∑ k ∈ Finset.range F.size, F[k]! :=
  Finset.single_le_sum (f := fun k => F[k]!) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

/-- The Oracle's measure at the start: the counts, each at least 1. -/
theorem mu_init_le (F : Array Nat) :
    mu F.size (initWeight F, Array.replicate F.size 0) ≤
      ∑ i ∈ Finset.range F.size, F[i]! + F.size := by
  unfold mu
  calc ∑ i ∈ Finset.range F.size, ((initWeight F, Array.replicate F.size 0).1[i + 1]! >>> 8)
      ≤ ∑ i ∈ Finset.range F.size, (F[i]! + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        simp only
        rw [initWeight_get, ite_of_true ⟨by omega, by omega⟩, Nat.add_sub_cancel,
          Nat.shiftRight_eq_div_pow]
        split <;> omega
    _ = ∑ i ∈ Finset.range F.size, F[i]! + F.size := by
        rw [Finset.sum_add_distrib]; simp

theorem initWeight_lt (F : Array Nat) (hsum : ∑ i ∈ Finset.range F.size, F[i]! ≤ 2 ^ 22) :
    ∀ j : Nat, (initWeight F)[j]! < 2 ^ 31 := by
  intro j
  rw [initWeight_get]
  split
  · rename_i hj
    have := freq_le_sum F (i := j - 1) (by omega)
    split <;> omega
  · omega

/-- **`BZ2_hbMakeCodeLengths` computes the Oracle's `makeCodeLengths`.**

Let `freq` point at the `alphaSize` counts `F` (32-bit words, `2 ≤ alphaSize ≤ 258`, adding up
to at most `2^22`), `len` at `alphaSize` bytes, both inside live blocks of `s` below the
allocator's next id and below `2^64`, and `15 ≤ maxLen < 2^31`. Then the imported function
returns, without UB, a memory `s'` in which:
* nothing outside `len[0..alphaSize)` has changed but the three local arrays the run allocates
  (`Out`);
* `len[0..alphaSize)` holds the low bytes of `makeCodeLengths F maxLen`. -/
theorem hbMakeCodeLengths_refines (X : Env) (s : GlobalState) (ln fr : Pointer) (F : Array Nat)
    (mx : Nat) (h2 : 2 ≤ F.size) (h258 : F.size ≤ 258)
    (hsum : ∑ i ∈ Finset.range F.size, F[i]! ≤ 2 ^ 22) (hmx15 : 15 ≤ mx) (hmx : mx < 2 ^ 31)
    (hfr : FreqAt s fr F) (hfr64 : fr.offset.toNat + 4 * F.size ≤ 2 ^ 64)
    (hfrb : fr.id.id < s.alloc.nextFreeBlock)
    (hln : Live s ln F.size) (hln64 : ln.offset.toNat + F.size ≤ 2 ^ 64)
    (hlnb : ln.id.id < s.alloc.nextFreeBlock) :
    ∃ s', (sem X (args ln fr F.size mx) : StateT GlobalState PoisonOr _) s = .value (.nil, s') ∧
      Out s s' ln F.size ∧
      ∀ j < F.size, Bits s' ln.id (8 * (ln.offset.toNat + j)) 8
        (BitVec.ofNat 8 (makeCodeLengths F mx)[j]!) := by
  set a := s.alloc.nextFreeBlock with ha
  set st0 := fn.init (env X) (args ln fr F.size mx) with hst0
  -- node 0: the three `alloca`s, `i = 0`
  have e0 := step0 (env X) st0 s
  set st1 := Function.update (Function.update (Function.update (Function.update st0 4
    (v32 0)) 23 (.value (hP a))) 22 (.value (wP a))) 24 (.value (pP a)) with hst1
  have hX1 : Fix st1 a ln fr F.size mx :=
    ⟨rfl, rfl, (v32_nat F.size).symm, (v32_nat mx).symm, by simp [hst1], by simp [hst1],
      by simp [hst1]⟩
  -- nodes 1 to 4: the weights of the leaves (`huffman.c:79-80`)
  have hFb : ∀ i < F.size, F[i]! < 2 ^ 23 := fun i hi => by
    have := freq_le_sum F hi; omega
  have m0 : Mem3 (alloc3 s) a (fun _ => 0) (wf (Array.replicate (F.size * 2 + 2) 0))
      (fun _ => 0) := by
    rw [wf_replicate]; exact mem3_alloc3 s
  obtain ⟨st2, s2, hS2, hX2, h42, m2, hs2⟩ :=
    init_loop (X := X) F a ln fr mx h258 hFb hfr64 st1 (alloc3 s) hX1 (by simp [hst1])
      (fun k hk => (hfr k hk).alloc3 hfrb) hfrb m0 F.size le_rfl
  rw [← initWeight_eq] at m2
  have e1 := step1_ge (env X) st2 s2 F.size F.size (by omega) (by omega) hX2.s2 h42 le_rfl
  -- the outer loop
  have hlive : Live (alloc3 s) ln F.size := hln.alloc3 hlnb
  obtain ⟨st3, s3, hS3, hlo3, hat3⟩ :=
    outer_loop (X := X) F.size a ln fr mx (alloc3 s) h2 h258 hmx15 hmx hlnb hln64 hlive _
      (initWeight F, Array.replicate F.size 0) rfl (inv_init F) (initWeight_lt F hsum)
      (by have := mu_init_le F; omega) st2 s2 _ _ hX2 m2 ((LenOut.refl hlive).same hs2 hlnb)
  obtain ⟨n, hn⟩ := (Steps.of_step e0).trans (hS2.trans ((Steps.of_step e1).trans hS3))
  refine ⟨s3, ?_, out_of_lenOut hlo3 hlnb, ?_⟩
  · apply Fn.run_of_runFuel (env X) fn _ s s3 (n + 1) .nil
    rw [hn 1]
    exact runFuel_ret (env X) 0 _ s3
  · rw [makeCodeLengths_eq, outer_eq]
    exact hat3

end Bzip2LeanMLIR.Fn.BZ2_hbMakeCodeLengths
