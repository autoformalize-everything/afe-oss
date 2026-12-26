import fn.fallbackSort.Scan

/-!
# `fallbackSort`: the doubling loop (`blocksort.c:261-313`)

Each round, for `H = 1, 2, 4, ..`:
* `loop_eclass` (`blocksort.c:266-271`): `eclass[(fmap[i] - H) mod nblock] = j`, a bucket start.
  The first round defines every word of `eclass`, because `fmap` is then a permutation
  (`fmap_perm`); later rounds store over words that are already defined (`Def`).
* `loop_buckets` (`blocksort.c:273-306`): `run_scan` finds a bucket `[l, r]` with
  `0 ≤ l < r < nblock`, and `fallbackQSort3.Spec` applies to it (`call_qsort`); then
  `loop_header` sets header bits below `nblock` (`blocksort.c:300-304`), which keeps `Good`.
* `run_rounds`: `H` doubles and stays at most `nblock`, so the loop ends.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (toInt_ofNat32 slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32
  one32 toNat_ofNat32 stk stk_size stk_old)
open fallbackSimpleSort (fm Win Out Hyps writeBytes_size readBytes_writeBytes_four
  readBytes_four_ne decode_encode32 lt_size_of_get? run_add_ofInt32 run_sub_ofInt32 toInt_ofInt32
  toInt_setWidth_lt)

/-! ## Values -/

theorem encode_inj {a b : BitVec 32} (h : encode 32 a = encode 32 b) : a = b := by
  have := congrArg (decode 32) h
  rw [decode_encode32, decode_encode32] at this
  exact Option.some.inj this

/-- Word `x` of `bs` is defined and below `N`. -/
def Def (bs : Array Byte) (N x : Nat) : Prop :=
  ∃ u < N, readBytes bs (4 * x) 4 = encode 32 (BitVec.ofNat 32 u)

/-- `(p - H) mod N`, as `blocksort.c:269` computes it. -/
def back (N H p : Nat) : Nat := if p < H then p + N - H else p - H

theorem ofInt_pred (r : Nat) : BitVec.ofNat 32 r = BitVec.ofInt 32 (((r + 1 : Nat) : Int) - 1) := by
  rw [show ((r + 1 : Nat) : Int) - 1 = (r : Int) by omega, BitVec.ofInt_natCast]

/-- `k = r + 1` from `r = k - 1`, which may be `-1`. -/
theorem run_add_pred (k : Nat) (M : Mem) (hk : k < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 ((k : Int) - 1)))
      (Bits.ofBitVec (BitVec.ofNat 32 1))).run M = .ok (Bits.ofBitVec (BitVec.ofNat 32 k), M) := by
  have := run_add_ofInt32 ((k : Int) - 1) 1 M (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  rw [show (k : Int) - 1 + 1 = (k : Int) by omega, BitVec.ofInt_natCast] at this
  exact this

theorem run_sub_ofNat32 (a b : Nat) (M : Mem) (ha : a < 2 ^ 31) (h : b ≤ a) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - b)), M) := by
  have := run_sub_ofInt32 a b M (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show (a : Int) - b = ((a - b : Nat) : Int) by omega] at this
  simpa only [BitVec.ofInt_natCast] using this

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat} {v : BitVec 32}
  {F C : Nat → Option Nat}

/-! ## `blocksort.c:266-271` -/

/-- The words of `eclass` that are defined after `i` steps: those of `G`, and those stored. -/
def Got (fb : Array Byte) (N H : Nat) (G : Nat → Prop) (i x : Nat) : Prop :=
  G x ∨ ∃ i' < i, ∃ p < N, readBytes fb (4 * i') 4 = encode 32 (BitVec.ofNat 32 p) ∧ back N H p = x

theorem loop_eclass (A : Args m bf be bh of oe oh N) {fb hb : Array Byte}
    {T : Nat → Option Bool} (hT : Marks hb ((N + 63) / 32 + 1) T) (hG : Good T N)
    (hf : ∀ j < N, Def fb N j) {H : Nat} (hH1 : 1 ≤ H) (hH : 0 < N → H ≤ N) (G : Nat → Prop) :
    ∀ (n i j : Nat) (M : Mem) (eb : Array Byte), N - i = n → i ≤ N → j ≤ i →
      St E m bf be bh of oe oh M fb eb hb F C →
      (∀ x < N, Got fb N H G i x → Def eb N x) →
      ∃ M' eb', St E m bf be bh of oe oh M' fb eb' hb F C ∧
        (∀ x < N, Got fb N H G N x → Def eb' N x) ∧
        Reach E (2 * n + 1)
          (.bb161 (BitVec.ofNat 32 i) (BitVec.ofNat 32 j) (.mem bf 0) (.mem be 0) (.mem bh 0)
            (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)) M
          (.bb187 (BitVec.ofInt 32 (((0 : Nat) : Int) - 1)) (BitVec.ofNat 32 0) (.mem bf 0)
            (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)
            (BitVec.ofNat 32 H)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i j M eb hn hi hj S hD
    obtain rfl : i = N := by omega
    refine ⟨M, eb, S, hD, Reach.one ?_⟩
    have c := slt_ofNat32 i i (by omega) (by omega)
    simp only [Nat.lt_irrefl, decide_false] at c
    simp only [step, bb161, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure, zero32]
    rfl
  | succ n ih =>
    intro i j M eb hn hi hj S hD
    have hi' : i < N := by omega
    have hHN := hH (by omega)
    have c := slt_ofNat32 i N (by omega) (by omega)
    simp only [hi', decide_true] at c
    obtain ⟨p, hp, hpr⟩ := hf i hi'
    obtain ⟨b, hb1⟩ := Option.ne_none_iff_exists'.1 (hG.dfn i (by omega))
    obtain ⟨f1, f2, f3, f4, a, f5, f6⟩ := isset_facts A S hT (by omega) hb1
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := S.gep_f A i hi'
    have l1 := S.load_f A hi' hpr
    -- `k = fmap[i] - H`
    have sb : (sub false false (Bits.ofBitVec (BitVec.ofNat 32 p))
        (Bits.ofBitVec (BitVec.ofNat 32 H))).run M =
        .ok (Bits.ofBitVec (BitVec.ofInt 32 ((p : Int) - H)), M) := by
      rw [run_sub (by simp) (by simp), ← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast]
      congr 3
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
      simp
    have c2 : BitVec.slt (BitVec.ofInt 32 ((p : Int) - H)) (0 : BitVec 32) = decide (p < H) := by
      rw [BitVec.slt, toInt_ofInt32 _ (by omega) (by omega), show (0 : BitVec 32).toInt = 0 from
        rfl]
      simp only [decide_eq_decide]; omega
    have ad := run_add_ofInt32 ((p : Int) - H) N M (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    rw [BitVec.ofInt_natCast] at ad
    have hk : (if decide (p < H) = true then BitVec.ofInt 32 ((p : Int) - H + N)
        else BitVec.ofInt 32 ((p : Int) - H)) = BitVec.ofNat 32 (back N H p) := by
      unfold back
      by_cases h : p < H
      · simp only [h, decide_true, ↓reduceIte]
        rw [show (p : Int) - H + N = ((p + N - H : Nat) : Int) by omega, BitVec.ofInt_natCast]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [show (p : Int) - H = ((p - H : Nat) : Int) by omega, BitVec.ofInt_natCast]
    have hkN : back N H p < N := by unfold back; split <;> omega
    have ix2 := toInt_signExtend_ofNat32 (back N H p) (by omega)
    have g2 := S.gep_e A _ hkN
    -- `j`
    have hj' : (if b = true then BitVec.ofNat 32 i else BitVec.ofNat 32 j) =
        BitVec.ofNat 32 (if b = true then i else j) := by split <;> rfl
    have hjl : (if b = true then i else j) ≤ i := by split <;> omega
    generalize (if b = true then i else j) = j' at hj' hjl
    have st := S.store_e A hkN (BitVec.ofNat 32 j')
    have S' := S.set_e A (eb' := writeBytes eb (4 * back N H p) (encode 32 (BitVec.ofNat 32 j')))
      (writeBytes_size _ _ _)
    have ad2 := fun M => run_add_ofNat32 i 1 M (by omega)
    have hsz := A.e_size
    have hes := S.es
    obtain ⟨M', eb', r1, r2, r3⟩ := ih (i + 1) j' _ _ (by omega) (by omega) (by omega) S'
      (fun x hx hgot => by
        by_cases e : x = back N H p
        · subst e
          exact ⟨j', by omega, readBytes_writeBytes_four _ _ _ (by omega)⟩
        · obtain ⟨u, hu, hur⟩ := hD x hx (by
            rcases hgot with h | ⟨i', hi2, q, hq, hqr, hqx⟩
            · exact .inl h
            · rcases Nat.lt_or_ge i' i with h | h
              · exact .inr ⟨i', h, q, hq, hqr, hqx⟩
              · obtain rfl : i' = i := by omega
                have h1 := encode_inj (hqr.symm.trans hpr)
                have h2 := congrArg BitVec.toNat h1
                rw [toNat_ofNat32 q (by omega), toNat_ofNat32 p (by omega)] at h2
                subst h2; exact absurd hqx.symm e)
          exact ⟨u, hu, by rw [readBytes_four_ne _ _ _ _ (by omega) (by omega)]; exact hur⟩)
    refine ⟨M', eb', r1, r2, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    refine Reach.head (M' := M) (l' := .bb163 (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)
      (BitVec.ofNat 32 i) (BitVec.ofNat 32 j)) ?_ (Reach.head ?_ r3)
    · simp only [step, bb161, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb163, run_bind, bits_simp, Bits.run_index, one32, f1, f2, f3, f5, and31, f4,
        f6, Bits.run_select, hj', ix, g1, l1, sb, c2, ad, hk, ix2, g2, st, ad2, run_pure]

/-! ## `blocksort.c:297-304`: one bucket -/

theorem killStack_get? (n : Nat) (M : Mem) (k : Nat) (hk : k < n) :
    (killStack n M)[k]? = M[k]? := by
  unfold killStack
  rw [Array.getElem?_mapIdx]
  cases M[k]? with
  | none => rfl
  | some o => simp [show ¬ n ≤ k by omega]

/-- **The call `fallbackQSort3 (fmap, eclass, l, r)`** (`blocksort.c:297`) meets the callee's
`Spec`, and leaves `fmap` with values below `N` and everything else as it was. -/
theorem call_qsort (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) {M : Mem} {fb eb hb : Array Byte}
    (S : St E m bf be bh of oe oh M fb eb hb F C) (hf : ∀ j < N, Def fb N j)
    (he : ∀ j < N, Def eb N j) {l r : Nat} (hlr : l < r) (hrN : r < N) :
    ∃ M' fb', St E m bf be bh of oe oh M' fb' eb hb F C ∧ (∀ j < N, Def fb' N j) ∧
      (E.call "fallbackQSort3" [.ptr (.mem bf 0), .ptr (.mem be 0),
        .int 32 (BitVec.ofNat 32 l), .int 32 (BitVec.ofNat 32 r)]).run M = .ok (.void, M') := by
  have hN := A.N_lt
  have hfs := A.f_size
  have hes := A.e_size
  have hS1 := S.fs
  have hS2 := S.es
  have hroom : StackRoom E M 832 := by
    unfold StackRoom at hr ⊢; rw [S.use]; omega
  have hy : Hyps M bf be { of with bytes := fb } { oe with bytes := eb } (r : Int) N :=
    ⟨S.f, A.f_live, A.f_writable, by simp only; omega, S.e, A.e_live, A.ne_ef, by simp only; omega,
      fun x hx => by obtain ⟨u, -, hu⟩ := he x hx; exact ⟨_, hu⟩, by omega⟩
  obtain ⟨L, H, bs', q1, q2, q3, -, q4⟩ := hspec M bf be _ _ (l : Int) (r : Int) N hroom hy
    (fun x hx c hc => by
      obtain ⟨u, hu, hur⟩ := he x hx
      have := encode_inj (hc.symm.trans hur)
      rw [this, toNat_ofNat32 u (by omega)]; omega)
    (by omega) (by omega) (by omega)
    (fun k hk0 hk1 => by
      obtain ⟨u, hu, hur⟩ := hf k.toNat (by omega)
      exact ⟨_, hur, by rw [toNat_ofNat32 u (by omega)]; exact hu⟩)
  simp only [BitVec.ofInt_natCast] at q4
  have hbM : bf < M.size := lt_size_of_get? S.f
  have hsz := S.size
  have lt1 := A.lt_f; have lt2 := A.lt_e; have lt3 := A.lt_h
  have ne1 := A.ne_ef; have ne2 := A.ne_hf
  -- what the memory left holds
  have key : ∀ k < M.size, (killStack M.size (fm (stk E M L H) bf { of with bytes := fb } bs'))[k]?
    =
      if k = bf then some { of with bytes := bs' } else M[k]? := by
    intro k hk
    rw [killStack_get? _ _ _ hk]
    unfold fm
    rw [get?_set! _ _ (by rw [stk_size]; omega), stk_old E M L H k hk]
  refine ⟨_, bs', ⟨?_, ?_, ?_, ?_, q1.trans S.fs, S.es, S.hs, ?_, ?_, ?_, ?_⟩, ?_, q4⟩
  · simp [killStack, fm, stk_size]; omega
  · rw [key _ (by omega), ite_pos rfl]
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.e
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.h
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.tab
  · rw [key _ (by omega), ite_neg (by omega)]; exact S.copy
  · intro k hk h1 h2 h3
    rw [key _ (by omega), ite_neg h1]; exact S.old k hk h1 h2 h3
  · rw [← S.use]
    apply Mem.stackUse_congr
    intro k
    rw [Mem.stackSize_killStack]
    by_cases hk : k < M.size
    · rw [ite_pos hk]
      have := key k hk
      rw [killStack_get? _ _ _ hk] at this
      unfold Mem.stackSize
      rw [this]
      by_cases e : k = bf
      · subst e
        rw [ite_pos rfl, S.f]
        simp only at q1 ⊢
        rw [q1]
      · rw [ite_neg e]
    · rw [ite_neg hk, Mem.stackSize_of_ge (by omega)]
  · intro j hj
    by_cases hin : l ≤ j ∧ j ≤ r
    · obtain ⟨u, hu, hu'⟩ := q2 (j : Int) (by omega) (by omega)
      refine ⟨u.toNat, hu', ?_⟩
      rw [show ((j : Int)).toNat = j by omega] at hu
      rw [hu]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    · obtain ⟨u, hu, hu'⟩ := hf j hj
      refine ⟨u, hu, ?_⟩
      have o := q3.2
      simp only at o q1
      rw [← hu', readBytes_four _ _ (by omega), readBytes_four _ _ (by omega),
        o _ (by omega), o _ (by omega), o _ (by omega), o _ (by omega)]

/-- **The header bits** (`blocksort.c:300-304`): bits `l .. r` below `N` may be set. -/
theorem loop_header (A : Args m bf be bh of oe oh N) {fb eb : Array Byte}
    (hf : ∀ j < N, Def fb N j) (he : ∀ j < N, Def eb N j) {r : Nat} (hrN : r < N)
    {i25 : Ptr} {h nd : BitVec 32} :
    ∀ (n i : Nat) (cc : BitVec 32) (M : Mem) (hb : Array Byte) (T : Nat → Option Bool),
      r + 1 - i = n → i ≤ r + 1 → St E m bf be bh of oe oh M fb eb hb F C →
      Marks hb ((N + 63) / 32 + 1) T → Good T N →
      ∃ M' hb' T', St E m bf be bh of oe oh M' fb eb hb' F C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧
        Reach E (4 * n + 1)
          (.bb299 (BitVec.ofNat 32 i) cc (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd) M
          (.bb321 nd (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i cc M hb T hn hi S hT G
    obtain rfl : i = r + 1 := by omega
    refine ⟨M, hb, T, S, hT, G, Reach.one ?_⟩
    have c := sle_ofNat32 (r + 1) r (by omega) (by omega)
    simp only [show ¬ r + 1 ≤ r by omega, decide_false] at c
    simp only [step, bb299, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  | succ n ih =>
    intro i cc M hb T hn hi S hT G
    have c := sle_ofNat32 i r (by omega) (by omega)
    simp only [show i ≤ r by omega, decide_true] at c
    have hiN : i < N := by omega
    obtain ⟨p, hp, hpr⟩ := hf i hiN
    obtain ⟨e, he1, her⟩ := he p hp
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := S.gep_f A i hiN
    have l1 := S.load_f A hiN hpr
    have ix2 := toInt_setWidth_lt (BitVec.ofNat 32 p)
    rw [toNat_ofNat32 p (by omega)] at ix2
    have g2 := S.gep_e A p hp
    have l2 := S.load_e A hp her
    have R1 : (step E (.bb299 (BitVec.ofNat 32 i) cc (.mem bf 0) (.mem be 0) (.mem bh 0)
        (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd)).run M =
        .ok (.jump (.bb301 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd (BitVec.ofNat 32 i) cc), M) := by
      simp only [step, bb299, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    have ad := fun M => run_add_ofNat32 i 1 M (by omega)
    have R3 : ∀ (cc' : BitVec 32) (M' : Mem), (step E (.bb318 cc' (.mem bf 0) (.mem be 0)
        (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd
        (BitVec.ofNat 32 i))).run M' =
        .ok (.jump (.bb299 (BitVec.ofNat 32 (i + 1)) cc' (.mem bf 0) (.mem be 0) (.mem bh 0)
          (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h (BitVec.ofNat 32 r) nd), M') := by
      intro cc' M'
      simp only [step, bb318, run_bind, bits_simp, one32, ad, run_pure]
    cases hc : (cc != BitVec.ofNat 32 e) with
    | false =>
      obtain ⟨M', hb', T', r1, r2, r3, r4⟩ := ih (i + 1) cc M hb T (by omega) (by omega) S hT G
      refine ⟨M', hb', T', r1, r2, r3, (Reach.head R1 (Reach.head ?_ (Reach.head (R3 cc M)
        r4))).mono (by omega)⟩
      simp only [step, bb301, run_bind, bits_simp, Bits.run_index, ix, g1, l1, ix2, g2, l2, hc,
        Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
    | true =>
      obtain ⟨a, M1, hb1, l3, st, S1, hT1⟩ := S.setbh A hT (k := i) (by omega)
      have s1 := run_shl1 (i % 32) (by omega) M
      have s2 := run_ashr5 i (by omega) M
      have ix3 := toInt_signExtend_ofNat32 (i / 32) (by omega)
      have g3 := S.gep_h A (i / 32) (by omega)
      obtain ⟨M', hb', T', r1, r2, r3, r4⟩ := ih (i + 1) (BitVec.ofNat 32 e) M1 hb1 _ (by omega)
        (by omega) S1 hT1 (G.mark hiN)
      refine ⟨M', hb', T', r1, r2, r3, (Reach.head R1 (Reach.head (M' := M) (l' := .bb309
        (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 h
        (BitVec.ofNat 32 r) nd (BitVec.ofNat 32 i) (BitVec.ofNat 32 e)) ?_ (Reach.head ?_
        (Reach.head (R3 _ M1) r4)))).mono (by omega)⟩
      · simp only [step, bb301, run_bind, bits_simp, Bits.run_index, ix, g1, l1, ix2, g2, l2, hc,
          Bits.run_branch, ↓reduceIte, run_pure]
      · simp only [step, bb309, run_bind, bits_simp, Bits.run_index, one32, and31, s1, s2, ix3, g3,
          l3, st, run_pure]

/-! ## `blocksort.c:273-306`: all the buckets -/

/-- The blocks one bucket takes at most. -/
def bucketBlocks (N : Nat) : Nat := 16 * N + 60

/-- **All the buckets**: from `r = k - 1`, with `nNotDone ≤ 2 * k`, to `bb322`. -/
theorem loop_buckets (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) {eb : Array Byte}
    (he : ∀ j < N, Def eb N j) {i25 : Ptr} {h : Nat} :
    ∀ (n k nd : Nat) (M : Mem) (fb hb : Array Byte) (T : Nat → Option Bool), N - k = n → k ≤ N →
      nd ≤ 2 * k → St E m bf be bh of oe oh M fb eb hb F C → Marks hb ((N + 63) / 32 + 1) T →
      Good T N → (∀ j < N, Def fb N j) →
      ∃ M' fb' hb' T' nd', St E m bf be bh of oe oh M' fb' eb hb' F C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ (∀ j < N, Def fb' N j) ∧
        Reach E ((n + 1) * bucketBlocks N)
          (.bb187 (BitVec.ofInt 32 ((k : Int) - 1)) (BitVec.ofNat 32 nd) (.mem bf 0) (.mem be 0)
            (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)) M
          (.bb322 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h) (BitVec.ofNat 32 nd')) M' := by
  have hN := A.N_lt
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k nd M fb hb T hn hk hnd S hT G hf
    have ad := run_add_pred k M (by omega)
    have R1 : (step E (.bb187 (BitVec.ofInt 32 ((k : Int) - 1)) (BitVec.ofNat 32 nd) (.mem bf 0)
        (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25
        (BitVec.ofNat 32 h))).run M =
        .ok (.jump (.bb189 (BitVec.ofNat 32 k) (.mem bf 0) (.mem be 0) (.mem bh 0)
          (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)
          (BitVec.ofNat 32 nd)), M) := by
      simp only [step, bb187, run_bind, bits_simp, one32, ad, run_pure]
    rcases run_scan (v := v) (i25 := i25) (h := h) (nd := nd) A S hT G k hk with
      R2 | ⟨l, r, h1, h2, h3, R2⟩
    · refine ⟨M, fb, hb, T, nd, S, hT, G, hf, (Reach.head R1 R2).mono ?_⟩
      have := Nat.mul_le_mul_right (bucketBlocks N) (show 1 ≤ n + 1 by omega)
      unfold bucketBlocks at this ⊢; omega
    · obtain ⟨M1, fb1, S1, hf1, call⟩ := call_qsort A hr hspec S hf he h2 h3
      have sb := run_sub_ofNat32 r l M (by omega) (by omega)
      have a1 := run_add_ofNat32 (r - l) 1 M (by omega)
      have a2 := run_add_ofNat32 nd (r - l + 1) M (by omega)
      obtain ⟨M2, hb2, T2, S2, hT2, G2, R3⟩ := loop_header (v := v) (i25 := i25)
        (h := BitVec.ofNat 32 h) (nd := BitVec.ofNat 32 (nd + (r - l + 1))) A hf1 he h3 _ l
        (BitVec.ofInt 32 (-1)) M1 hb T rfl (by omega) S1 hT G
      obtain ⟨M3, fb3, hb3, T3, nd3, r1, r2, r3, r4, R4⟩ := ih (N - (r + 1)) (by omega) (r + 1)
        (nd + (r - l + 1)) M2 fb1 hb2 T2 rfl (by omega) (by omega) S2 hT2 G2 hf1
      have R5 : (step E (.bb321 (BitVec.ofNat 32 (nd + (r - l + 1))) (.mem bf 0) (.mem be 0)
          (.mem bh 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)
          (BitVec.ofNat 32 r))).run M2 =
          .ok (.jump (.bb187 (BitVec.ofInt 32 (((r + 1 : Nat) : Int) - 1))
            (BitVec.ofNat 32 (nd + (r - l + 1))) (.mem bf 0) (.mem be 0) (.mem bh 0)
            (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 h)), M2) := by
        rw [← ofInt_pred]
        simp only [step, bb321, bits_simp, run_pure]
      refine ⟨M3, fb3, hb3, T3, nd3, r1, r2, r3, r4,
        (Reach.head R1 (R2.trans (Reach.head ?_ (R3.trans (Reach.head R5 R4))))).mono ?_⟩
      · simp only [step, bb295, run_bind, bits_simp, sb, one32, a1, a2, call, run_pure]
      · have := Nat.mul_le_mul_right (bucketBlocks N) (show N - (r + 1) + 1 + 1 ≤ n + 1 by omega)
        rw [Nat.add_mul (N - (r + 1) + 1) 1] at this
        unfold bucketBlocks at this ⊢; omega

/-! ## The rounds -/

/-- The blocks one round takes at most. -/
def roundBlocks (N : Nat) : Nat := (N + 2) * bucketBlocks N

/-- One round (`blocksort.c:263-311`) with `verb < 4`, to the test of `blocksort.c:312`. -/
theorem run_round (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) (hv : v.toInt < 4)
    {M : Mem} {fb eb hb : Array Byte} {T : Nat → Option Bool}
    (S : St E m bf be bh of oe oh M fb eb hb F C) (hT : Marks hb ((N + 63) / 32 + 1) T)
    (G : Good T N) (hf : ∀ j < N, Def fb N j) {H : Nat} (hH1 : 1 ≤ H) (hH : 0 < N → H ≤ N)
    (hD : (∀ x < N, Def eb N x) ∨
      ∀ p < N, ∃ i < N, readBytes fb (4 * i) 4 = encode 32 (BitVec.ofNat 32 p)) :
    ∃ M' fb' eb' hb' T' nd, St E m bf be bh of oe oh M' fb' eb' hb' F C ∧
      Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ (∀ j < N, Def fb' N j) ∧
      (∀ j < N, Def eb' N j) ∧
      Reach E (roundBlocks N)
        (.bb155 (BitVec.ofNat 32 H) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) (.mem be 0)) M
        (.bb327 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H) (BitVec.ofNat 32 nd)) M' := by
  have hN := A.N_lt
  have c : BitVec.sle (4 : BitVec 32) v = false := by
    rw [BitVec.sle]; simp only [decide_eq_false_iff_not]
    rw [show (4 : BitVec 32).toInt = 4 from rfl]; omega
  obtain ⟨M1, eb1, S1, D1, R1⟩ := loop_eclass (E := E) (v := v) A hT G hf hH1 hH
    (fun x => Def eb N x) N 0 0 M eb (by omega) (by omega) (by omega) S
    (fun x _ hg => by
      rcases hg with h | ⟨i, hi, _⟩
      · exact h
      · exact absurd hi (by omega))
  have he : ∀ x < N, Def eb1 N x := by
    intro x hx
    refine D1 x hx ?_
    rcases hD with h | h
    · exact .inl (h x hx)
    · have hHN := hH (by omega)
      by_cases e : x + H < N
      · obtain ⟨i, hi, hir⟩ := h (x + H) e
        exact .inr ⟨i, hi, x + H, e, hir, by unfold back; rw [ite_neg (by omega)]; omega⟩
      · obtain ⟨i, hi, hir⟩ := h (x + H - N) (by omega)
        exact .inr ⟨i, hi, x + H - N, by omega, hir, by
          unfold back; rw [ite_pos (by omega)]; omega⟩
  obtain ⟨M2, fb2, hb2, T2, nd, S2, hT2, G2, hf2, R2⟩ := loop_buckets (v := v)
    (i25 := .mem be 0) (h := H) A hr hspec he N 0 0 M1 fb hb T (by omega) (by omega) (by omega) S1
    hT G hf
  refine ⟨M2, fb2, eb1, hb2, T2, nd, S2, hT2, G2, hf2, he,
    (Reach.head (M' := M) (l' := .bb160 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
      (.mem (m.size + 1) 0) (.mem be 0) (BitVec.ofNat 32 H)) ?_ (Reach.head ?_ (R1.trans
      (R2.trans (Reach.one ?_))))).mono ?_⟩
  · simp only [step, bb155, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · simp only [step, bb160, run_pure, zero32]
  · simp only [step, bb322, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure]
  · unfold roundBlocks
    rw [show N + 2 = N + 1 + 1 by omega, Nat.add_mul (N + 1) 1]
    unfold bucketBlocks; omega

/-- **The doubling loop** (`blocksort.c:261-313`): `H` doubles and stays at most `N` at the head,
so at most `N + 1` rounds lead to `bb334`. -/
theorem run_rounds (A : Args m bf be bh of oe oh N) (hr : StackRoom E m 2912)
    (hspec : fallbackQSort3.Spec E (E.call "fallbackQSort3")) (hv : v.toInt < 4) :
    ∀ (n H : Nat) (M : Mem) (fb eb hb : Array Byte) (T : Nat → Option Bool), N - H ≤ n →
      St E m bf be bh of oe oh M fb eb hb F C → Marks hb ((N + 63) / 32 + 1) T → Good T N →
      (∀ j < N, Def fb N j) → 1 ≤ H → (0 < N → H ≤ N) → H ≤ N + 1 →
      ((∀ x < N, Def eb N x) ∨
        ∀ p < N, ∃ i < N, readBytes fb (4 * i) 4 = encode 32 (BitVec.ofNat 32 p)) →
      ∃ M' fb' eb' hb', St E m bf be bh of oe oh M' fb' eb' hb' F C ∧
        (∀ j < N, Def fb' N j) ∧ (∀ j < N, Def eb' N j) ∧
        Reach E ((n + 1) * (roundBlocks N + 1))
          (.bb155 (BitVec.ofNat 32 H) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) (.mem be 0)) M
          (.bb334 (.mem bf 0) (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) (.mem be 0)) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro H M fb eb hb T hn S hT G hf hH1 hH hH2 hD
    obtain ⟨M1, fb1, eb1, hb1, T1, nd, S1, hT1, G1, hf1, he1, R1⟩ :=
      run_round A hr hspec hv S hT G hf hH1 hH hD
    have mu := run_mul_ofNat32 H 2 M1 (by omega) (by omega) (by omega)
    have c := slt_ofNat32 N (H * 2) (by omega) (by omega)
    simp only [show N < H * 2 by omega, decide_true] at c
    refine ⟨M1, fb1, eb1, hb1, S1, hf1, he1, (R1.trans (Reach.one ?_)).mono (by omega)⟩
    have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
    simp only [step, bb327, run_bind, bits_simp, two, mu, c, Bits.run_select_bits, Bits.run_branch,
      ↓reduceIte, run_pure]
  | succ n ih =>
    intro H M fb eb hb T hn S hT G hf hH1 hH hH2 hD
    obtain ⟨M1, fb1, eb1, hb1, T1, nd, S1, hT1, G1, hf1, he1, R1⟩ :=
      run_round A hr hspec hv S hT G hf hH1 hH hD
    have mu := run_mul_ofNat32 H 2 M1 (by omega) (by omega) (by omega)
    have c := slt_ofNat32 N (H * 2) (by omega) (by omega)
    have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
    have hB : (n + 1 + 1) * (roundBlocks N + 1) =
        (n + 1) * (roundBlocks N + 1) + (roundBlocks N + 1) := by ring
    by_cases h1 : N < H * 2
    · simp only [h1, decide_true] at c
      refine ⟨M1, fb1, eb1, hb1, S1, hf1, he1, (R1.trans (Reach.one ?_)).mono
        (by rw [hB]; exact Nat.le_add_left _ _)⟩
      simp only [step, bb327, run_bind, bits_simp, two, mu, c, Bits.run_select_bits,
        Bits.run_branch, ↓reduceIte, run_pure]
    · simp only [h1, decide_false] at c
      cases h2 : (BitVec.ofNat 32 nd == (0 : BitVec 32)) with
      | true =>
        refine ⟨M1, fb1, eb1, hb1, S1, hf1, he1, (R1.trans (Reach.one ?_)).mono
          (by rw [hB]; exact Nat.le_add_left _ _)⟩
        simp only [step, bb327, run_bind, bits_simp, two, mu, c, h2, Bits.run_select_bits,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]
      | false =>
        obtain ⟨M2, fb2, eb2, hb2, r1, r2, r3, R2⟩ := ih (H * 2) M1 fb1 eb1 hb1 T1 (by omega) S1 hT1
          G1 hf1 (by omega) (by omega) (by omega) (.inl he1)
        refine ⟨M2, fb2, eb2, hb2, r1, r2, r3, (R1.trans (Reach.head ?_ R2)).mono
          (by rw [hB]; omega)⟩
        simp only [step, bb327, run_bind, bits_simp, two, mu, c, h2, Bits.run_select_bits,
          Bits.run_branch, Bool.false_eq_true, ↓reduceIte, run_pure]

end

end Bzip2.Bridge.Fn.fallbackSort
