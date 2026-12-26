import fn.fallbackSort.Loop

/-!
# `fallbackSort`: the block written back (`blocksort.c:315-328`)

```c
j = 0;
for (i = 0; i < nblock; i++) {
   while (ftabCopy[j] == 0) j++;
   ftabCopy[j]--;
   eclass8[fmap[i]] = (UChar)j;
}
AssertH ( j < 256, 1005 );
```

`ftabCopy[c]` starts as the number of bytes `c` in the block, so `ftabCopy[j] + .. + ftabCopy[255]`
is `nblock - i` throughout (`rest`). While `i < nblock` that sum is positive, so the inner loop
stops at some `j < 256`, and `BZ2_bz__AssertH__fail` is not called.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size run_gep_arr run_load_arr run_store_arr toInt_ofNat32
  slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 run_add_minus_one32 zero32 one32
  toNat_ofNat32)
open fallbackSimpleSort (writeBytes_size writeBytes_get! decode_encode32 toInt_setWidth_lt
  encode32_length)

/-- `g j + .. + g 255`. -/
def rest (g : Nat → Nat) (j : Nat) : Nat := ∑ c ∈ Finset.Ico j 256, g c

theorem rest_step (g : Nat → Nat) {j : Nat} (hj : j < 256) : rest g j = g j + rest g (j + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot hj g

theorem rest_end (g : Nat → Nat) : rest g 256 = 0 := by simp [rest]

theorem cum_eq (g : Nat → Nat) (c : Nat) : cum g c = ∑ x ∈ Finset.range (c + 1), g x := by
  induction c with
  | zero => simp [cum]
  | succ c ih => rw [cum, ih, Finset.sum_range_succ _ (c + 1)]

theorem rest_zero (g : Nat → Nat) : rest g 0 = cum g 255 := by
  rw [cum_eq, rest, Finset.range_eq_Ico]

/-- `g` with one less at `j`. -/
def dec (g : Nat → Nat) (j : Nat) : Nat → Nat := fun c => if c = j then g j - 1 else g c

theorem rest_dec (g : Nat → Nat) {j : Nat} (hj : j < 256) (h : g j ≠ 0) :
    rest (dec g j) j + 1 = rest g j := by
  rw [rest_step _ hj, rest_step g hj]
  have : rest (dec g j) (j + 1) = rest g (j + 1) := by
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_Ico] at hc
    unfold dec; rw [ite_neg (by omega)]
  rw [this]
  unfold dec; rw [ite_pos rfl]; omega

/-- The first `n` bytes of `bs` are defined. -/
def Bytes (bs : Array Byte) (n : Nat) : Prop := ∀ x < n, ∃ b, bs[x]! = .val b

/-- Defined words are defined bytes. -/
theorem bytes_of_def {bs : Array Byte} {N : Nat} (hs : 4 * N ≤ bs.size)
    (h : ∀ j < N, Def bs N j) : Bytes bs (4 * N) := by
  intro x hx
  obtain ⟨u, -, hu⟩ := h (x / 4) (by omega)
  rw [readBytes_four _ _ (by omega), encode32] at hu
  simp only [List.cons.injEq, and_true] at hu
  obtain ⟨h0, h1, h2, h3⟩ := hu
  obtain ⟨d, hd, e⟩ : ∃ d < 4, x = 4 * (x / 4) + d := ⟨x % 4, by omega, by omega⟩
  rw [e]
  interval_cases d
  · exact ⟨_, h0⟩
  · exact ⟨_, h1⟩
  · exact ⟨_, h2⟩
  · exact ⟨_, h3⟩

theorem encode8 (b : BitVec 8) : encode 8 b = [.val b] := by
  simp [encode, List.range_succ]

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat} {v : BitVec 32}
  {F : Nat → Option Nat}

/-- `while (ftabCopy[j] == 0) j++;` (`blocksort.c:324`). -/
theorem loop_skip {M : Mem} {fb eb hb : Array Byte} {g : Nat → Nat}
    (S : St E m bf be bh of oe oh M fb eb hb F (fun c => some (g c)))
    (hg : ∀ c < 256, g c < 2 ^ 31) {i : BitVec 32} :
    ∀ (n j : Nat), 256 - j = n → 0 < rest g j → ∃ j' < 256, g j' ≠ 0 ∧ rest g j' = rest g j ∧
      Reach E (2 * n + 1)
        (.bb343 (BitVec.ofNat 32 j) (.mem bf 0) (BitVec.ofNat 32 N) (.mem (m.size + 1) 0)
          (.mem be 0) i) M
        (.bb350 (.mem bf 0) (BitVec.ofNat 32 N) (.mem (m.size + 1) 0) (.mem be 0) i
          (BitVec.ofNat 32 j')) M := by
  intro n
  induction n with
  | zero =>
    intro j hn hp
    rw [rest, Finset.Ico_eq_empty (by omega)] at hp
    simp at hp
  | succ n ih =>
    intro j hn hp
    have hj : j < 256 := by omega
    have ix := toInt_signExtend_ofNat32 j (by omega)
    have g1 := run_gep_arr S.copy ((j : Int) * 4) (by omega) (by omega)
    have l1 := run_load_arr S.copy j hj (g j) rfl
    by_cases h : g j = 0
    · have hr := rest_step g hj
      rw [h] at hr l1
      obtain ⟨j', h1, h2, h3, h4⟩ := ih (j + 1) (by omega) (by omega)
      have ad := run_add_ofNat32 j 1 M (by omega)
      have c : (BitVec.ofNat 32 0 == (0 : BitVec 32)) = true := by decide
      refine ⟨j', h1, h2, by omega, ?_⟩
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
      refine Reach.head (M' := M) (l' := .bb348 (.mem bf 0) (BitVec.ofNat 32 N)
        (.mem (m.size + 1) 0) (.mem be 0) i (BitVec.ofNat 32 j)) ?_ (Reach.head ?_ h4)
      · simp only [step, bb343, run_bind, bits_simp, Bits.run_index, ix, g1, l1, c, Bits.run_branch,
          ↓reduceIte, run_pure]
      · simp only [step, bb348, run_bind, bits_simp, one32, ad, run_pure]
    · have c : (BitVec.ofNat 32 (g j) == (0 : BitVec 32)) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [toNat_ofNat32 _ (by have := hg j hj; omega)] at this
        exact h this
      refine ⟨j, hj, h, rfl, (Reach.one ?_).mono (by omega)⟩
      simp only [step, bb343, run_bind, bits_simp, Bits.run_index, ix, g1, l1, c, Bits.run_branch,
        Bool.false_eq_true, ↓reduceIte, run_pure]

/-- **The reconstruction** (`blocksort.c:323-328`), to the return. -/
theorem loop_rebuild (A : Args m bf be bh of oe oh N) {fb hb : Array Byte}
    (hf : ∀ j < N, Def fb N j) :
    ∀ (n i j : Nat) (M : Mem) (eb : Array Byte) (g : Nat → Nat), N - i = n → i ≤ N → j < 256 →
      St E m bf be bh of oe oh M fb eb hb F (fun c => some (g c)) → (∀ c < 256, g c ≤ N) →
      rest g j = N - i → Bytes eb (4 * N) →
      ∃ M' eb' C', St E m bf be bh of oe oh M' fb eb' hb F C' ∧ Bytes eb' (4 * N) ∧
        Reach E (520 * n + 2)
          (.bb340 (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) (.mem bf 0) (BitVec.ofNat 32 N)
            (.mem (m.size + 1) 0) (.mem be 0)) M
          .bb366 M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i j M eb g hn hi hj S hg hr hB
    obtain rfl : i = N := by omega
    refine ⟨M, eb, _, S, hB, (Reach.head (M' := M) (l' := .bb363 (BitVec.ofNat 32 j)) ?_
      (Reach.one ?_)).mono (by omega)⟩
    · have c := slt_ofNat32 i i (by omega) (by omega)
      simp only [Nat.lt_irrefl, decide_false] at c
      simp only [step, bb340, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true,
        ↓reduceIte, run_pure]
    · have c : BitVec.slt (BitVec.ofNat 32 j) (256 : BitVec 32) = true := by
        rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
          slt_ofNat32 j 256 (by omega) (by omega)]
        simp [hj]
      simp only [step, bb363, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
  | succ n ih =>
    intro i j M eb g hn hi hj S hg hr hB
    have hiN : i < N := by omega
    have c := slt_ofNat32 i N (by omega) (by omega)
    simp only [hiN, decide_true] at c
    obtain ⟨j1, hj1, hne, hr1, R1⟩ := loop_skip (N := N) (i := BitVec.ofNat 32 i) S
      (fun c hc => by have := hg c hc; omega) _ j rfl (by omega)
    obtain ⟨p, hp, hpr⟩ := hf i hiN
    have hgj := hg j1 hj1
    have ix := toInt_signExtend_ofNat32 j1 (by omega)
    have g1 := run_gep_arr S.copy ((j1 : Int) * 4) (by omega) (by omega)
    have l1 := run_load_arr S.copy j1 hj1 (g j1) rfl
    have a1 := run_add_minus_one32 (g j1) M (by omega) (by omega)
    have st := run_store_arr S.copy j1 hj1 (BitVec.ofNat 32 (g j1 - 1))
    have hC : upd (fun c => some (g c)) j1 (BitVec.ofNat 32 (g j1 - 1)).toNat =
        fun c => some (dec g j1 c) := by
      funext c
      unfold upd dec
      rw [toNat_ofNat32 _ (by omega)]
      split <;> rfl
    rw [hC] at st
    have S1 := S.set_C A (fun c => some (dec g j1 c))
    generalize M.set! (m.size + 1) (arr (aC E m) 256 fun c => some (dec g j1 c)) = M1 at st S1
    have ix2 := toInt_signExtend_ofNat32 i (by omega)
    have g2 := S1.gep_f A i hiN
    have l2 := S1.load_f A hiN hpr
    have ix3 := toInt_setWidth_lt (BitVec.ofNat 32 p)
    rw [toNat_ofNat32 p (by omega)] at ix3
    have hes := A.e_size
    have hS2 := S1.es
    have g3 : (gep (.mem be 0) [(p : Int)]).run M1 = .ok (.mem be (p : Int), M1) := by
      rw [run_gep S1.e A.e_live (by simp [inbounds]; omega)]; simp
    have st2 := run_store (w := 8) (v := (BitVec.ofNat 32 j1).setWidth 8) (o := (p : Int))
      (align := 1) S1.e A.e_live A.e_writable (by omega) (by simp only; omega) (by omega)
    simp only [Int.toNat_natCast] at st2
    have S2 := S1.set_e A (eb' := writeBytes eb p (encode 8 ((BitVec.ofNat 32 j1).setWidth 8)))
      (writeBytes_size _ _ _)
    have a2 := fun M => run_add_ofNat32 i 1 M (by omega)
    have hB2 : Bytes (writeBytes eb p (encode 8 ((BitVec.ofNat 32 j1).setWidth 8))) (4 * N) := by
      intro x hx
      rw [writeBytes_get! _ _ _ _ (by omega), encode8]
      split
      · rename_i h
        have : x - p = 0 := by simp only [List.length_singleton] at h; omega
        rw [this]; exact ⟨_, rfl⟩
      · exact hB x hx
    obtain ⟨M', eb', C', r1, r2, r3⟩ := ih (i + 1) j1 _ _ _ (by omega) (by omega) hj1 S2
      (fun c hc => by
        have := hg c hc
        unfold dec; split <;> omega)
      (by have := rest_dec g hj1 hne; omega) hB2
    refine ⟨M', eb', C', r1, r2, (Reach.head (M' := M) (l' := .bb343 (BitVec.ofNat 32 j)
      (.mem bf 0) (BitVec.ofNat 32 N) (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 i)) ?_
      (R1.trans (Reach.head ?_ r3))).mono (by omega)⟩
    · simp only [step, bb340, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb350, run_bind, bits_simp, Bits.run_index, ix, g1, l1, a1, st, ix2, g2, l2,
        ix3, g3, st2, one32, a2, run_pure]

/-- From the end of the rounds (`bb334`) to the return, with `verb < 4`. -/
theorem run_rebuild (A : Args m bf be bh of oe oh N) (hv : v.toInt < 4) {M : Mem}
    {fb eb hb : Array Byte} {g : Nat → Nat} (hf : ∀ j < N, Def fb N j) (he : ∀ j < N, Def eb N j)
    (S : St E m bf be bh of oe oh M fb eb hb F (fun c => some (g c))) (hg : ∀ c < 256, g c ≤ N)
    (hr : rest g 0 = N) :
    ∃ M' eb' C', St E m bf be bh of oe oh M' fb eb' hb F C' ∧ Bytes eb' (4 * N) ∧
      Reach E (520 * N + 4)
        (.bb334 (.mem bf 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)) M
        .bb366 M' := by
  have c : BitVec.sle (4 : BitVec 32) v = false := by
    rw [BitVec.sle]; simp only [decide_eq_false_iff_not]
    rw [show (4 : BitVec 32).toInt = 4 from rfl]; omega
  obtain ⟨M', eb', C', r1, r2, r3⟩ := loop_rebuild A hf N 0 0 M eb g (by omega) (by omega)
    (by omega) S hg (by omega) (bytes_of_def (by rw [S.es]; exact A.e_size) he)
  refine ⟨M', eb', C', r1, r2, (Reach.head (M' := M) (l' := .bb339 (.mem bf 0) (BitVec.ofNat 32 N)
    (.mem (m.size + 1) 0) (.mem be 0)) ?_ (Reach.head ?_ r3)).mono (by omega)⟩
  · simp only [step, bb334, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · simp only [step, bb339, run_pure, zero32]

end

end Bzip2.Bridge.Fn.fallbackSort
