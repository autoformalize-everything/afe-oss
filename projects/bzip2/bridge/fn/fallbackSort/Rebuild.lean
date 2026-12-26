import fn.fallbackSort.Loop

/-!
# `fallbackSort`: the block written back (`blocksort.c:322-328`)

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

`fmap` is in the order of the rotations, so of their first bytes, and `ftabCopy[c]` counts the
bytes `c` of the block at the places of `fmap` not yet taken. So the inner loop stops at the byte
of the rotation `fmap[i]`, and `eclass8` gets the block back.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.Fallback.Radix (keyOf keyOf_lt countEq)
open Bzip2.Proofs.Compress.Fallback.Sort (Final)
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

/-- The positive counts from `j` on include that of each `c ≥ j`. -/
theorem rest_above (g : Nat → Nat) {j c j' : Nat} (h1 : j ≤ c) (h2 : c < j') (h3 : c < 256) :
    g c + rest g j' ≤ rest g j := by
  unfold rest
  rw [← Finset.sum_insert (s := Finset.Ico j' 256) (a := c) (by simp; omega)]
  apply Finset.sum_le_sum_of_subset
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_Ico] at hx ⊢
  omega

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

/-- **The reconstruction** (`blocksort.c:323-328`), to the return. From place `i`: `ftabCopy[c]`
counts the bytes `c` at the places from `i` on, none of which is below `j`, and the bytes of the
places before `i` are back. -/
theorem loop_rebuild (A : Args m bf be bh of oe oh N) {fb hb : Array Byte} {p : Array Nat}
    (hf : Idx fb N p) {w : ByteArray} (hw : w.size = N) (hfin : Final w p) :
    ∀ (n i j : Nat) (M : Mem) (eb : Array Byte) (g : Nat → Nat), N - i = n → i ≤ N → j < 256 →
      St E m bf be bh of oe oh M fb eb hb F (fun c => some (g c)) → (∀ c < 256, g c ≤ N) →
      rest g j = N - i → Bytes eb (4 * N) →
      (∀ c < 256, g c = (p.toList.drop i).countP (fun x => decide (keyOf w x = c))) →
      (∀ x ∈ p.toList.drop i, j ≤ keyOf w x) →
      (∀ x ∈ p.toList.take i, eb[x]! = .val (w.get! x).toBitVec) →
      ∃ M' eb' C', St E m bf be bh of oe oh M' fb eb' hb F C' ∧ Bytes eb' (4 * N) ∧
        (∀ x ∈ p.toList, eb'[x]! = .val (w.get! x).toBitVec) ∧
        Reach E (520 * n + 2)
          (.bb340 (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) (.mem bf 0) (BitVec.ofNat 32 N)
            (.mem (m.size + 1) 0) (.mem be 0)) M
          .bb366 M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i j M eb g hn hi hj S hg hr hB _ _ hdone
    obtain rfl : i = N := by omega
    rw [List.take_of_length_le (by rw [Array.length_toList, hf.size])] at hdone
    refine ⟨M, eb, _, S, hB, hdone, (Reach.head (M' := M) (l' := .bb363 (BitVec.ofNat 32 j)) ?_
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
    intro i j M eb g hn hi hj S hg hr hB hcnt hge hdone
    have hiN : i < N := by omega
    have c := slt_ofNat32 i N (by omega) (by omega)
    simp only [hiN, decide_true] at c
    obtain ⟨j1, hj1, hne, hr1, R1⟩ := loop_skip (N := N) (i := BitVec.ofNat 32 i) S
      (fun c hc => by have := hg c hc; omega) _ j rfl (by omega)
    obtain ⟨q, hq⟩ : ∃ q, p[i]! = q := ⟨_, rfl⟩
    have hp : q < N := hq ▸ hf.lt i hiN
    have hpr : readBytes fb (4 * i) 4 = encode 32 (BitVec.ofNat 32 q) := hq ▸ hf.words i hiN
    -- the inner loop stops at the byte of the rotation at place `i`
    have hlen : p.toList.length = N := by rw [Array.length_toList, hf.size]
    have hdrop : p.toList.drop i = q :: p.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), ← hq, getElem!_pos p i (by rw [hf.size]; omega),
        Array.getElem_toList]
    have hsorted : ∀ x ∈ p.toList.drop i, keyOf w q ≤ keyOf w x := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.length_drop] at hd
      rw [List.getElem_drop, Array.getElem_toList,
        ← getElem!_pos p (i + d) (by rw [hf.size]; omega), ← hq]
      exact first_byte hfin (by omega) (by omega)
    have hqc : keyOf w q < 256 := keyOf_lt w q
    have hmem : q ∈ p.toList.drop i := by rw [hdrop]; exact List.mem_cons_self ..
    have hgq : 0 < g (keyOf w q) := by
      rw [hcnt _ hqc, List.countP_pos_iff]
      exact ⟨q, hmem, by simp⟩
    have hkey : j1 = keyOf w q := by
      have low : keyOf w q ≤ j1 := by
        have h' : 0 < g j1 := Nat.pos_of_ne_zero hne
        rw [hcnt _ hj1, List.countP_pos_iff] at h'
        obtain ⟨x, hx, hxk⟩ := h'
        have hxk : keyOf w x = j1 := by simpa using hxk
        exact hxk ▸ hsorted x hx
      by_contra hne'
      have := rest_above g (hge q hmem) (show keyOf w q < j1 by omega) hqc
      omega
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
    have ix3 := toInt_setWidth_lt (BitVec.ofNat 32 q)
    rw [toNat_ofNat32 q (by omega)] at ix3
    have hes := A.e_size
    have hS2 := S1.es
    have g3 : (gep (.mem be 0) [(q : Int)]).run M1 = .ok (.mem be (q : Int), M1) := by
      rw [run_gep S1.e A.e_live (by simp [inbounds]; omega)]; simp
    have st2 := run_store (w := 8) (v := (BitVec.ofNat 32 j1).setWidth 8) (o := (q : Int))
      (align := 1) S1.e A.e_live A.e_writable (by omega) (by simp only; omega) (by omega)
    simp only [Int.toNat_natCast] at st2
    have S2 := S1.set_e A (eb' := writeBytes eb q (encode 8 ((BitVec.ofNat 32 j1).setWidth 8)))
      (writeBytes_size _ _ _)
    have a2 := fun M => run_add_ofNat32 i 1 M (by omega)
    have hB2 : Bytes (writeBytes eb q (encode 8 ((BitVec.ofNat 32 j1).setWidth 8))) (4 * N) := by
      intro x hx
      rw [writeBytes_get! _ _ _ _ (by omega), encode8]
      split
      · rename_i h
        have : x - q = 0 := by simp only [List.length_singleton] at h; omega
        rw [this]; exact ⟨_, rfl⟩
      · exact hB x hx
    obtain ⟨M', eb', C', r1, r2, r4, r3⟩ := ih (i + 1) j1 _ _ _ (by omega) (by omega) hj1 S2
      (fun c hc => by
        have := hg c hc
        unfold dec; split <;> omega)
      (by have := rest_dec g hj1 hne; omega) hB2
      (fun c hc => by
        have := hcnt c hc
        rw [hdrop, List.countP_cons] at this
        simp only [decide_eq_true_eq] at this
        unfold dec
        by_cases e : c = j1
        · subst e
          rw [ite_eq_left rfl, this, ite_eq_left hkey.symm]
          omega
        · rw [ite_eq_right e, this, ite_eq_right (fun h => e (by omega))]
          omega)
      (fun x hx => by
        rw [hkey]
        exact hsorted x (by rw [hdrop]; exact List.mem_cons_of_mem _ hx))
      (fun x hx => by
        have hxN : x < N := List.mem_range.1
          ((Bzip2.Proofs.Compress.Fallback.Marks.toList_perm_range hf.size
            (hw ▸ hfin.2.1)).mem_iff.1 (List.mem_of_mem_take hx))
        rw [writeBytes_get! _ _ _ _ (by omega), encode8]
        by_cases e : x = q
        · subst e
          rw [ite_eq_left (by simp)]
          simp only [Nat.sub_self, List.getElem!_cons_zero]
          congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, toNat_ofNat32 _ (by omega), hkey, UInt8.toNat_toBitVec]
          exact Nat.mod_eq_of_lt (keyOf_lt w x)
        · rw [ite_eq_right (by simp only [List.length_singleton]; omega)]
          refine hdone x ?_
          rw [List.take_succ_eq_append_getElem (by omega), List.mem_append] at hx
          rcases hx with h | h
          · exact h
          · rw [List.mem_singleton, Array.getElem_toList,
              ← getElem!_pos p i (by rw [hf.size]; omega), hq] at h
            exact absurd h e)
    refine ⟨M', eb', C', r1, r2, r4, (Reach.head (M' := M) (l' := .bb343 (BitVec.ofNat 32 j)
      (.mem bf 0) (BitVec.ofNat 32 N) (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 i)) ?_
      (R1.trans (Reach.head ?_ r3))).mono (by omega)⟩
    · simp only [step, bb340, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb350, run_bind, bits_simp, Bits.run_index, ix, g1, l1, a1, st, ix2, g2, l2,
        ix3, g3, st2, one32, a2, run_pure]

/-- From the end of the rounds (`bb334`) to the return, with `verb < 4`: with `fmap` in the order
of the rotations and `ftabCopy` the counts of the bytes, the block is back in `eclass`. -/
theorem run_rebuild (A : Args m bf be bh of oe oh N) (hv : v.toInt < 4) {M : Mem}
    {fb eb hb : Array Byte} {g : Nat → Nat} {p : Array Nat} (hf : Idx fb N p) {w : ByteArray}
    (hw : w.size = N) (hfin : Final w p) (he : ∀ j < N, Def eb N j)
    (S : St E m bf be bh of oe oh M fb eb hb F (fun c => some (g c))) (hg : ∀ c < 256, g c ≤ N)
    (hr : rest g 0 = N) (hcnt : ∀ c < 256, g c = countEq w c N) :
    ∃ M' eb' C', St E m bf be bh of oe oh M' fb eb' hb F C' ∧ Bytes eb' (4 * N) ∧
      (∀ x < N, eb'[x]! = .val (w.get! x).toBitVec) ∧
      Reach E (520 * N + 4)
        (.bb334 (.mem bf 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)) M
        .bb366 M' := by
  have c : BitVec.sle (4 : BitVec 32) v = false := by
    rw [BitVec.sle]; simp only [decide_eq_false_iff_not]
    rw [show (4 : BitVec 32).toInt = 4 from rfl]; omega
  have hperm : p.toList.Perm (List.range N) :=
    Bzip2.Proofs.Compress.Fallback.Marks.toList_perm_range hf.size (hw ▸ hfin.2.1)
  obtain ⟨M', eb', C', r1, r2, r4, r3⟩ := loop_rebuild A hf hw hfin N 0 0 M eb g (by omega)
    (by omega) (by omega) S hg (by omega) (bytes_of_def (by rw [S.es]; exact A.e_size) he)
    (fun c hc => by rw [hcnt c hc, List.drop_zero, hperm.countP_eq]; rfl)
    (fun _ _ => Nat.zero_le _) (fun x hx => by simp at hx)
  refine ⟨M', eb', C', r1, r2, fun x hx => r4 x (hperm.mem_iff.2 (List.mem_range.2 hx)),
    (Reach.head (M' := M) (l' := .bb339 (.mem bf 0) (BitVec.ofNat 32 N)
      (.mem (m.size + 1) 0) (.mem be 0)) ?_ (Reach.head ?_ r3)).mono (by omega)⟩
  · simp only [step, bb334, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · simp only [step, bb339, run_pure, zero32]

end

end Bzip2.Bridge.Fn.fallbackSort
