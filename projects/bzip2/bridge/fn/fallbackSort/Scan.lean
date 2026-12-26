import fn.fallbackSort.Setup

/-!
# `fallbackSort`: finding the next bucket (`blocksort.c:278-292`)

```c
k = r + 1;
while (ISSET_BH(k) && UNALIGNED_BH(k)) k++;
if (ISSET_BH(k)) {
   while (WORD_BH(k) == 0xffffffff) k += 32;
   while (ISSET_BH(k)) k++;
}
l = k - 1;
if (l >= nblock) break;
while (!ISSET_BH(k) && UNALIGNED_BH(k)) k++;
if (!ISSET_BH(k)) {
   while (WORD_BH(k) == 0x00000000) k += 32;
   while (!ISSET_BH(k)) k++;
}
r = k - 1;
if (r >= nblock) break;
```

With the sentinels in place (`Good`), the first half stops at a clear bit at most `N + 1` and the
second at a set bit at most `N`. `run_scan`: from a set bit `k = r + 1 ≤ N` the scan either leaves
the bucket loop, with every bit from `k` to `N - 1` set, or finds `k ≤ l < r' < N`: the bits
`k .. l` are set, `l + 1 .. r'` clear and `r' + 1` set. The bucket is never a singleton, so
`fallbackQSort3` is called (`blocksort.c:295-297`), and `r` strictly increases.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (toInt_ofNat32 slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32
  one32 toNat_ofNat32)

theorem sle_ofNat32 (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    BitVec.sle (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.sle, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
  simp

/-- `UNALIGNED_BH(k)`. -/
theorem unaligned (k : Nat) :
    (BitVec.ofNat 32 (k % 32) != (0 : BitVec 32)) = decide (k % 32 ≠ 0) := by
  by_cases h : k % 32 = 0
  · rw [h]; decide
  · have h2 : BitVec.ofNat 32 (k % 32) ≠ (0 : BitVec 32) := by
      intro e
      have := congrArg BitVec.toNat e
      rw [toNat_ofNat32 _ (by omega)] at this
      exact h this
    simp only [ne_eq, h, not_false_eq_true, decide_true, bne_iff_ne]; exact h2

theorem not_ofBool (b : Bool) : Bits.ofBool b ^^^ Bits.ofBool true = Bits.ofBool (!b) := by
  cases b <;> rfl

/-- The bits `k .. k' - 1` of `T` are all `b`: what a scan has passed over. -/
def Run (T : Nat → Option Bool) (b : Bool) (k k' : Nat) : Prop :=
  ∀ x, k ≤ x → x < k' → T x = some b

theorem Run.nil (T : Nat → Option Bool) (b : Bool) (k : Nat) : Run T b k k :=
  fun x h1 h2 => absurd h2 (by omega)

theorem Run.append {T : Nat → Option Bool} {b : Bool} {k k' k'' : Nat} (h : Run T b k k')
    (h' : Run T b k' k'') : Run T b k k'' := fun x h1 h2 => by
  by_cases hx : x < k'
  · exact h x h1 hx
  · exact h' x (by omega) h2

theorem Run.cons {T : Nat → Option Bool} {b : Bool} {k k' : Nat} (h : T k = some b)
    (h' : Run T b (k + 1) k') : Run T b k k' := fun x h1 h2 => by
  rcases Nat.eq_or_lt_of_le h1 with e | hx
  · rw [← e]; exact h
  · exact h' x hx h2

theorem Run.word {T : Nat → Option Bool} {b : Bool} {k : Nat} (h : ∀ j < 32, T (k + j) = some b) :
    Run T b k (k + 32) := fun x h1 h2 => by
  have := h (x - k) (by omega)
  rwa [show k + (x - k) = x by omega] at this

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat} {v : BitVec 32}
  {F C : Nat → Option Nat} {M : Mem} {fb eb hb : Array Byte} {T : Nat → Option Bool}
  {i25 : Ptr} {h nd : Nat}

/-- What `ISSET_BH(k)` runs: the index and the shift, the address, the word and the test. -/
theorem isset_facts (A : Args m bf be bh of oe oh N)
    (S : St E m bf be bh of oe oh M fb eb hb F C) (hT : Marks hb ((N + 63) / 32 + 1) T) {k : Nat}
    (hk : k < N + 64) {b : Bool} (hb' : T k = some b) :
    (ashr (Bits.ofBitVec (BitVec.ofNat 32 k)) (Bits.ofBitVec (5 : BitVec 32))).run M =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (k / 32)), M) ∧
      ((BitVec.ofNat 32 (k / 32)).signExtend 64).toInt = (k / 32 : Nat) ∧
      (gep (.mem bh 0) [((k / 32 : Nat) : Int) * 4]).run M =
        .ok (.mem bh (((k / 32 : Nat) : Int) * 4), M) ∧
      (shl false false (Bits.ofBitVec (BitVec.ofNat 32 1))
        (Bits.ofBitVec (BitVec.ofNat 32 (k % 32)))).run M = .ok (Bits.ofBitVec (bitw (k % 32)), M) ∧
      ∃ a : Bits 32, (load 32 (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok (a, M) ∧
        Bits.ne (a &&& Bits.ofBitVec (bitw (k % 32))) (Bits.ofBitVec 0) = Bits.ofBool b := by
  have hN := A.N_lt
  exact ⟨run_ashr5 k (by omega) M, toInt_signExtend_ofNat32 _ (by omega),
    S.gep_h A _ (by omega), run_shl1 _ (by omega) M, S.isset A hT hk hb'⟩

theorem Good.get (G : Good T N) {k : Nat} (hk : k < N + 64) : T k = some true ∨ T k = some false :=
  by
  have := G.dfn k hk
  cases h : T k with
  | none => exact absurd h this
  | some b => cases b <;> simp

/-- `WORD_BH(k)` for an aligned `k`: the word is defined, and it equals `0xffffffff` (`b = true`) or
0 (`b = false`) only if all its bits are `b`. -/
theorem word_facts (A : Args m bf be bh of oe oh N)
    (S : St E m bf be bh of oe oh M fb eb hb F C) (hT : Marks hb ((N + 63) / 32 + 1) T)
    (G : Good T N) {k : Nat} (hk : k ≤ N + 1) (hal : k % 32 = 0) (b : Bool) :
    ∃ (a : Bits 32) (c : Bool),
      (load 32 (.mem bh (((k / 32 : Nat) : Int) * 4)) 4).run M = .ok (a, M) ∧
      Bits.eq a (Bits.ofBitVec (if b then BitVec.ofInt 32 (-1) else 0)) = Bits.ofBool c ∧
      (c = true → ∀ j < 32, T (k + j) = some b) := by
  obtain ⟨a, h1, h2⟩ := S.load_h A hT (k / 32) (by omega)
  have e : 32 * (k / 32) = k := by omega
  rw [e] at h2
  refine ⟨a, _, h1, word_eq a _ (fun j hj => by rw [h2 j hj]; exact G.dfn _ (by omega)),
    fun hc j hj => ?_⟩
  have hv : a.val = if b then BitVec.ofInt 32 (-1) else 0 := by simpa using hc
  have h3 := h2 j hj
  rcases G.get (show k + j < N + 64 by omega) with h4 | h4 <;> rw [h4] at h3 ⊢ <;>
    have h5 := tb_val h3 <;> rw [hv] at h5
  · cases b
    · simp at h5
    · rfl
  · cases b
    · rfl
    · rw [ite_pos rfl, show BitVec.ofInt 32 (-1) = BitVec.allOnes 32 from rfl,
        BitVec.getLsbD_allOnes] at h5
      simp [hj] at h5

/-- `while (ISSET_BH(k) && UNALIGNED_BH(k)) k++;` (`blocksort.c:279`). -/
theorem loop_189 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) :
    ∀ (n k : Nat), N + 1 - k = n → k ≤ N + 1 → ∃ k', k ≤ k' ∧ k' ≤ N + 1 ∧
      (T k' = some true → k' % 32 = 0) ∧
      Run T true k k' ∧
      Reach E (2 * n + 1) (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
        (.bb205 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25
        (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) (BitVec.ofNat 32 k')) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk
    obtain rfl : k = N + 1 := by omega
    refine ⟨N + 1, le_refl _, le_refl _, by rw [G.atN1]; simp, Run.nil _ _ _, Reach.one ?_⟩
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) G.atN1
    simp only [step, bb189, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, unaligned, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  | succ n ih =>
    intro k hn hk
    by_cases hc : T k = some true ∧ k % 32 ≠ 0
    · obtain ⟨hc1, hc2⟩ := hc
      obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hc1
      have ad := run_add_ofNat32 k 1 M (by omega)
      obtain ⟨k', h1, h2, h3, h5, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨k', by omega, h2, h3, Run.cons hc1 h5, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb203 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h4)
      · simp only [step, bb189, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, unaligned, Bits.run_select_bits, Bits.run_branch, hc2, ne_eq, not_false_eq_true,
          decide_true, ↓reduceIte, run_pure]
      · simp only [step, bb203, run_bind, bits_simp, one32, ad, run_pure]
    · refine ⟨k, le_refl _, hk, fun h => by_contra fun h' => hc ⟨h, h'⟩, Run.nil _ _ _,
        (Reach.one ?_).mono (by omega)⟩
      rcases G.get (show k < N + 64 by omega) with hb1 | hb1
      · have hc2 : k % 32 = 0 := by_contra fun h' => hc ⟨hb1, h'⟩
        obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
        have u := unaligned k
        simp only [hc2, ne_eq, not_true_eq_false, decide_false] at u f4 f6
        simp only [step, bb189, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          hc2, f4, f6, u, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
          run_pure]
      · obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
        simp only [step, bb189, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, unaligned, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
          run_pure]

/-- `while (WORD_BH(k) == 0xffffffff) k += 32;` (`blocksort.c:281`). -/
theorem loop_215 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) :
    ∀ (n k : Nat), N + 1 - k ≤ n → k ≤ N + 1 → k % 32 = 0 → ∃ k', k ≤ k' ∧ k' ≤ N + 1 ∧ Run T true k k' ∧
      Reach E (2 * n + 1) (.bb215 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
        (.bb224 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
        (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk hal
    obtain ⟨a, c, w1, w2, w3⟩ := word_facts A S hT G hk hal true
    have hc : c = false := by
      by_contra hc
      have := w3 (by simpa using hc) 0 (by omega)
      rw [show k + 0 = N + 1 by omega, G.atN1] at this
      simp at this
    subst hc
    rw [ite_pos rfl] at w2
    have f1 := run_ashr5 k (by omega) M
    have f2 := toInt_signExtend_ofNat32 (k / 32) (by omega)
    have f3 := S.gep_h A (k / 32) (by omega)
    refine ⟨k, le_refl _, hk, Run.nil _ _ _, Reach.one ?_⟩
    simp only [step, bb215, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro k hn hk hal
    obtain ⟨a, c, w1, w2, w3⟩ := word_facts A S hT G hk hal true
    rw [ite_pos rfl] at w2
    have f1 := run_ashr5 k (by omega) M
    have f2 := toInt_signExtend_ofNat32 (k / 32) (by omega)
    have f3 := S.gep_h A (k / 32) (by omega)
    cases c with
    | false =>
      refine ⟨k, le_refl _, hk, Run.nil _ _ _, (Reach.one ?_).mono (by omega)⟩
      simp only [step, bb215, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    | true =>
      have hk' : k + 32 ≤ N + 1 := by
        by_contra h'
        have := w3 rfl (N + 1 - k) (by omega)
        rw [show k + (N + 1 - k) = N + 1 by omega, G.atN1] at this
        simp at this
      obtain ⟨k', h1, h2, h4, h3⟩ := ih (k + 32) (by omega) (by omega) (by omega)
      have ad := run_add_ofNat32 k 32 M (by omega)
      have e32 : (32 : BitVec 32) = BitVec.ofNat 32 32 := rfl
      refine ⟨k', by omega, h2, (Run.word (w3 rfl)).append h4, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb221 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h3)
      · simp only [step, bb215, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
          Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb221, run_bind, bits_simp, e32, ad, run_pure]

/-- `while (ISSET_BH(k)) k++;` (`blocksort.c:282`). -/
theorem loop_224 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) :
    ∀ (n k : Nat), N + 1 - k = n → k ≤ N + 1 → ∃ k', k ≤ k' ∧ k' ≤ N + 1 ∧ T k' = some false ∧ Run T true k k' ∧
      Reach E (2 * n + 1) (.bb224 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
        (.bb236 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
        (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk
    obtain rfl : k = N + 1 := by omega
    refine ⟨N + 1, le_refl _, le_refl _, G.atN1, Run.nil _ _ _, Reach.one ?_⟩
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) G.atN1
    simp only [step, bb224, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro k hn hk
    rcases G.get (show k < N + 64 by omega) with hb1 | hb1 <;>
      obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
    · have ad := run_add_ofNat32 k 1 M (by omega)
      obtain ⟨k', h1, h2, h3, h5, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨k', by omega, h2, h3, Run.cons hb1 h5, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb233 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h4)
      · simp only [step, bb224, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb233, run_bind, bits_simp, one32, ad, run_pure]
    · refine ⟨k, le_refl _, hk, hb1, Run.nil _ _ _, (Reach.one ?_).mono (by omega)⟩
      simp only [step, bb224, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
        f6, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- `while (!ISSET_BH(k) && UNALIGNED_BH(k)) k++;` (`blocksort.c:286`), with `l = i237`. -/
theorem loop_241 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (l : BitVec 32) :
    ∀ (n k : Nat), N - k = n → k ≤ N → ∃ k', k ≤ k' ∧ k' ≤ N ∧
      (T k' = some false → k' % 32 = 0) ∧
      Run T false k k' ∧
      Reach E (2 * n + 1) (.bb241 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l)
        M
        (.bb257 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0)
          i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l (BitVec.ofNat 32 k')) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk
    obtain rfl : k = N := by omega
    refine ⟨k, le_refl _, le_refl _, by rw [G.atN]; simp, Run.nil _ _ _, Reach.one ?_⟩
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) G.atN
    simp only [step, bb241, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, unaligned, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  | succ n ih =>
    intro k hn hk
    by_cases hc : T k = some false ∧ k % 32 ≠ 0
    · obtain ⟨hc1, hc2⟩ := hc
      obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hc1
      have ad := run_add_ofNat32 k 1 M (by omega)
      obtain ⟨k', h1, h2, h3, h5, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨k', by omega, h2, h3, Run.cons hc1 h5, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb255 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h4)
      · simp only [step, bb241, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, unaligned, Bits.run_select_bits, Bits.run_branch, hc2, ne_eq, not_false_eq_true,
          decide_true, Bool.false_eq_true, ↓reduceIte, run_pure]
      · simp only [step, bb255, run_bind, bits_simp, one32, ad, run_pure]
    · refine ⟨k, le_refl _, hk, fun h => by_contra fun h' => hc ⟨h, h'⟩, Run.nil _ _ _,
        (Reach.one ?_).mono (by omega)⟩
      rcases G.get (show k < N + 64 by omega) with hb1 | hb1
      · obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
        simp only [step, bb241, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, unaligned, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
          run_pure]
      · have hc2 : k % 32 = 0 := by_contra fun h' => hc ⟨hb1, h'⟩
        obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
        have u := unaligned k
        simp only [hc2, ne_eq, not_true_eq_false, decide_false] at u f4 f6
        simp only [step, bb241, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          hc2, f4, f6, u, Bits.run_select_bits, Bits.run_branch, Bool.false_eq_true, ↓reduceIte,
          run_pure]

/-- `while (WORD_BH(k) == 0x00000000) k += 32;` (`blocksort.c:288`). -/
theorem loop_267 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (l : BitVec 32) :
    ∀ (n k : Nat), N - k ≤ n → k ≤ N → k % 32 = 0 → ∃ k', k ≤ k' ∧ k' ≤ N ∧ Run T false k k' ∧
      Reach E (2 * n + 1) (.bb267 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l)
        M
        (.bb276 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk hal
    obtain ⟨a, c, w1, w2, w3⟩ := word_facts A S hT G (by omega) hal false
    have hc : c = false := by
      by_contra hc
      have := w3 (by simpa using hc) 0 (by omega)
      rw [show k + 0 = N by omega, G.atN] at this
      simp at this
    subst hc
    rw [ite_neg (by simp)] at w2
    have f1 := run_ashr5 k (by omega) M
    have f2 := toInt_signExtend_ofNat32 (k / 32) (by omega)
    have f3 := S.gep_h A (k / 32) (by omega)
    refine ⟨k, le_refl _, hk, Run.nil _ _ _, Reach.one ?_⟩
    simp only [step, bb267, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
      Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro k hn hk hal
    obtain ⟨a, c, w1, w2, w3⟩ := word_facts A S hT G (by omega) hal false
    rw [ite_neg (by simp)] at w2
    have f1 := run_ashr5 k (by omega) M
    have f2 := toInt_signExtend_ofNat32 (k / 32) (by omega)
    have f3 := S.gep_h A (k / 32) (by omega)
    cases c with
    | false =>
      refine ⟨k, le_refl _, hk, Run.nil _ _ _, (Reach.one ?_).mono (by omega)⟩
      simp only [step, bb267, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    | true =>
      have hk' : k + 32 ≤ N := by
        by_contra h'
        have := w3 rfl (N - k) (by omega)
        rw [show k + (N - k) = N by omega, G.atN] at this
        simp at this
      obtain ⟨k', h1, h2, h4, h3⟩ := ih (k + 32) (by omega) (by omega) (by omega)
      have ad := run_add_ofNat32 k 32 M (by omega)
      have e32 : (32 : BitVec 32) = BitVec.ofNat 32 32 := rfl
      refine ⟨k', by omega, h2, (Run.word (w3 rfl)).append h4, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb273 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h3)
      · simp only [step, bb267, run_bind, bits_simp, Bits.run_index, f1, f2, f3, w1, w2,
          Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb273, run_bind, bits_simp, e32, ad, run_pure]

/-- `while (!ISSET_BH(k)) k++;` (`blocksort.c:289`). -/
theorem loop_276 (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (l : BitVec 32) :
    ∀ (n k : Nat), N - k = n → k ≤ N → ∃ k', k ≤ k' ∧ k' ≤ N ∧ T k' = some true ∧
      Run T false k k' ∧ Reach E (2 * n + 1) (.bb276 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l)
        M
        (.bb289 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l) M := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro k hn hk
    obtain rfl : k = N := by omega
    refine ⟨k, le_refl _, le_refl _, G.atN, Run.nil _ _ _, Reach.one ?_⟩
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) G.atN
    simp only [step, bb276, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, not_ofBool, Bool.not_true, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
  | succ n ih =>
    intro k hn hk
    rcases G.get (show k < N + 64 by omega) with hb1 | hb1 <;>
      obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
    · refine ⟨k, le_refl _, hk, hb1, Run.nil _ _ _, (Reach.one ?_).mono (by omega)⟩
      simp only [step, bb276, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
        f6, not_ofBool, Bool.not_true, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    · have ad := run_add_ofNat32 k 1 M (by omega)
      obtain ⟨k', h1, h2, h3, h5, h4⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨k', by omega, h2, h3, Run.cons hb1 h5, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb286 (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l
        (BitVec.ofNat 32 k)) ?_ (Reach.head ?_ h4)
      · simp only [step, bb276, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31,
          f4, f6, not_ofBool, Bool.not_false, Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb286, run_bind, bits_simp, one32, ad, run_pure]

/-- The first half, `blocksort.c:279-285`: a clear bit `k'`, `1 ≤ k' ≤ N + 1`. -/
theorem scan_clear (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (k : Nat) (hk : k ≤ N) :
    ∃ k', k ≤ k' ∧ 1 ≤ k' ∧ k' ≤ N + 1 ∧ T k' = some false ∧ Run T true k k' ∧
      Reach E (6 * N + 12) (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
        (.bb236 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
        (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M := by
  have hN := A.N_lt
  have pos : ∀ x, T x = some false → 1 ≤ x := fun x hx => by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; rw [G.zero] at hx; simp at hx
    · exact h
  obtain ⟨k1, a1, a2, a3, a5, R1⟩ := loop_189 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G _ k
    rfl (by omega)
  rcases G.get (show k1 < N + 64 by omega) with hb1 | hb1 <;>
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
  · obtain ⟨k2, b1, b2, b4, R2⟩ := loop_215 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G _ k1
      (le_refl _) a2 (a3 hb1)
    obtain ⟨k3, c1, c2, c3, c4, R3⟩ := loop_224 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G _ k2
      rfl b2
    refine ⟨k3, by omega, pos _ c3, c2, c3, a5.append (b4.append c4),
      (R1.trans (Reach.head ?_ (R2.trans R3))).mono (by omega)⟩
    simp only [step, bb205, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, Bits.run_branch, ↓reduceIte, run_pure]
  · refine ⟨k1, a1, pos _ hb1, a2, hb1, a5, (R1.trans (Reach.one ?_)).mono (by omega)⟩
    simp only [step, bb205, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- The second half, `blocksort.c:286-292`: a set bit `k' ≤ N`. -/
theorem scan_set (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (l : BitVec 32) (k : Nat) (hk : k ≤ N) :
    ∃ k', k ≤ k' ∧ k' ≤ N ∧ T k' = some true ∧ Run T false k k' ∧
      Reach E (6 * N + 12) (.bb241 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l)
        M
        (.bb289 (BitVec.ofNat 32 k') (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) l) M := by
  have hN := A.N_lt
  obtain ⟨k1, a1, a2, a3, a5, R1⟩ := loop_241 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G l _ k
    rfl
    (by omega)
  rcases G.get (show k1 < N + 64 by omega) with hb1 | hb1 <;>
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
  · refine ⟨k1, a1, a2, hb1, a5, (R1.trans (Reach.one ?_)).mono (by omega)⟩
    simp only [step, bb257, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, Bits.run_branch, ↓reduceIte, run_pure]
  · obtain ⟨k2, b1, b2, b4, R2⟩ := loop_267 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G l _ k1
      (le_refl _) a2 (a3 hb1)
    obtain ⟨k3, c1, c2, c3, c4, R3⟩ := loop_276 (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G l _
      k2
      rfl b2
    refine ⟨k3, by omega, c2, c3, a5.append (b4.append c4), (R1.trans (Reach.head ?_ (R2.trans R3))).mono (by omega)⟩
    simp only [step, bb257, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
      f6, Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **The next bucket** (`blocksort.c:278-295`): from `k = r + 1 ≤ N`, the scan leaves the bucket
loop (`bb322`) with every bit from `k` to `N - 1` set, or reaches the call (`bb295`) with a bucket
`[l, r']`, `k ≤ l < r' < N`: the bits `k .. l` are set, `l + 1 .. r'` are clear and `r' + 1` is
set. -/
theorem run_scan (A : Args m bf be bh of oe oh N) (S : St E m bf be bh of oe oh M fb eb hb F C)
    (hT : Marks hb ((N + 63) / 32 + 1) T) (G : Good T N) (k : Nat) (hk : k ≤ N)
    (hk1 : T k = some true) :
    (Run T true k N ∧ Reach E (12 * N + 30) (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
      (.bb322 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25
      (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M) ∨
    ∃ l r', k ≤ l ∧ l < r' ∧ r' < N ∧ Run T true k (l + 1) ∧ Run T false (l + 1) (r' + 1) ∧
      T (r' + 1) = some true ∧
      Reach E (12 * N + 30) (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)) M
        (.bb295 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0)
          i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd) (BitVec.ofNat 32 l) (BitVec.ofNat 32 r')) M
          := by
  have hN := A.N_lt
  obtain ⟨k1, a1, a2, a3, a4, a5, R1⟩ := scan_clear (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G
    k hk
  have sb := run_sub_one32 k1 M a2 (by omega)
  have cl := sle_ofNat32 N (k1 - 1) (by omega) (by omega)
  by_cases hl : N ≤ k1 - 1
  · left
    simp only [hl, decide_true] at cl
    refine ⟨fun x h1 h2 => a5 x h1 (by omega), ?_⟩
    refine (R1.trans (Reach.one ?_)).mono (by omega)
    simp only [step, bb236, run_bind, bits_simp, sb, cl, Bits.run_branch, ↓reduceIte, run_pure]
  · right
    simp only [hl, decide_false] at cl
    obtain ⟨k2, b1, b2, b3, b4, R2⟩ := scan_set (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G
      (BitVec.ofNat 32 (k1 - 1)) k1 (by omega)
    have hne : k1 ≠ k2 := by rintro rfl; rw [a4] at b3; simp at b3
    have sb2 := run_sub_one32 k2 M (by omega) (by omega)
    have cl2 := sle_ofNat32 N (k2 - 1) (by omega) (by omega)
    have cl3 := slt_ofNat32 (k1 - 1) (k2 - 1) (by omega) (by omega)
    simp only [show ¬ N ≤ k2 - 1 by omega, decide_false] at cl2
    simp only [show k1 - 1 < k2 - 1 by omega, decide_true] at cl3
    have hkk : k ≠ k1 := by rintro rfl; rw [hk1] at a4; simp at a4
    have e1 : k1 - 1 + 1 = k1 := by omega
    have e2 : k2 - 1 + 1 = k2 := by omega
    refine ⟨k1 - 1, k2 - 1, by omega, by omega, by omega, by rw [e1]; exact a5,
      by rw [e1, e2]; exact b4, by rw [e2]; exact b3, (R1.trans (Reach.head (M' := M)
      (l' := .bb241 (BitVec.ofNat 32 k1) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
        (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)
        (BitVec.ofNat 32 (k1 - 1))) ?_
      (R2.trans (Reach.head (M' := M)
        (l' := .bb293 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd)
          (BitVec.ofNat 32 (k1 - 1)) (BitVec.ofNat 32 (k2 - 1))) ?_
        (Reach.one ?_))))).mono (by omega)⟩
    · simp only [step, bb236, run_bind, bits_simp, sb, cl, Bits.run_branch, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · simp only [step, bb289, run_bind, bits_simp, sb2, cl2, Bits.run_branch, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · simp only [step, bb293, run_bind, bits_simp, cl3, Bits.run_branch, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.fallbackSort
