import fn.fallbackSort.State

/-!
# `fallbackSort`: the bucket headers and the sentinels (`blocksort.c:243-257`)

```c
nBhtab = 2 + (nblock / 32);
for (i = 0; i < nBhtab; i++) bhtab[i] = 0;
for (i = 0; i < 256; i++) SET_BH(ftab[i]);
for (i = 0; i < 32; i++) { SET_BH(nblock + 2*i); CLEAR_BH(nblock + 2*i + 1); }
```

`run_setup`: from `bb94` to the head of the doubling loop (`bb155` with `H = 1`), where the bits
`0 .. nblock + 63` of `bhtab` are all defined, bits 0 and `nblock` are set and bit `nblock + 1` is
clear (`Good`), and a bit below `nblock` is set exactly where a bucket of the radix sort starts.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size run_gep_arr run_load_arr run_store_arr toInt_ofNat32
  slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32 one32 toNat_ofNat32)
open fallbackSimpleSort (writeBytes_size writeBytes_get! readBytes_writeBytes_four
  readBytes_four_ne decode_encode32)

/-- `a * b` for a product below `2 ^ 31` (`mul nsw`). -/
theorem run_mul_ofNat32 (a b : Nat) (M : Mem) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : a * b < 2 ^ 31) :
    (mul true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (BitVec.ofNat 32 b))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a * b)), M) := by
  have ho : BitVec.smulOverflow (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = false := by
    rw [BitVec.smulOverflow, toInt_ofNat32 a ha, toInt_ofNat32 b hb]
    have : (a : Int) * b < 2 ^ 31 := by exact_mod_cast h
    have : (0 : Int) ≤ (a : Int) * b := by positivity
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  rw [run_mul (by rw [ho]; simp) (by simp)]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]

/-- `nblock / 32`. -/
theorem run_sdiv32 (a : Nat) (M : Mem) (ha : a < 2 ^ 31) :
    (sdiv (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec (32 : BitVec 32))).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a / 32)), M) := by
  rw [run_sdiv (by decide) (by rintro ⟨-, h⟩; exact absurd h (by decide))]
  congr 3
  have h1 : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, toNat_ofNat32 a (by omega)]; omega
  rw [BitVec.sdiv_eq, h1, show (32 : BitVec 32).msb = false from by decide]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.udiv_eq, BitVec.toNat_udiv]
  rw [toNat_ofNat32 a (by omega), toNat_ofNat32 (a / 32) (by omega)]; rfl

/-- What the doubling loop needs of the bits of `bhtab`, and keeps: bits `0 .. N + 63` are
defined, 0 and `N` are set, `N + 1` is clear. -/
structure Good (T : Nat → Option Bool) (N : Nat) : Prop where
  dfn : ∀ i < N + 64, T i ≠ none
  zero : T 0 = some true
  atN : T N = some true
  atN1 : T (N + 1) = some false

/-- Setting a bit below `N` keeps `Good`. -/
theorem Good.mark {T : Nat → Option Bool} {N : Nat} (h : Good T N) {i : Nat} (hi : i < N) :
    Good (mark T i true) N := by
  refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩ <;> unfold fallbackSort.mark
  · split
    · simp
    · exact h.dfn j hj
  · split
    · rfl
    · exact h.zero
  · rw [ite_neg (by omega)]; exact h.atN
  · rw [ite_neg (by omega)]; exact h.atN1

section
variable {E : Env} {m : Mem} {bf be bh : Nat} {of oe oh : Obj} {N : Nat} {v : BitVec 32}
  {C : Nat → Option Nat}

/-- `blocksort.c:244`: words `0 .. n - 1` zeroed, the others untouched. -/
theorem loop_zeroH (A : Args m bf be bh of oe oh N) {i25 : Ptr} {F : Nat → Option Nat}
    {fb eb : Array Byte} :
    ∀ (n i : Nat) (M : Mem) (hb : Array Byte), 2 + N / 32 - i = n → i ≤ 2 + N / 32 →
      St E m bf be bh of oe oh M fb eb hb F C →
      (∀ w < i, readBytes hb (4 * w) 4 = encode 32 0) →
      (∀ w, i ≤ w → w < (N + 63) / 32 + 1 → readBytes hb (4 * w) 4 = readBytes oh.bytes (4 * w) 4) →
      ∃ M' hb', St E m bf be bh of oe oh M' fb eb hb' F C ∧
        (∀ w < 2 + N / 32, readBytes hb' (4 * w) 4 = encode 32 0) ∧
        (∀ w, 2 + N / 32 ≤ w → w < (N + 63) / 32 + 1 →
          readBytes hb' (4 * w) 4 = readBytes oh.bytes (4 * w) 4) ∧
        Reach E (2 * n + 1)
          (.bb97 (BitVec.ofNat 32 i) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 (2 + N / 32))) M
          (.bb105 (BitVec.ofNat 32 0) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) i25) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i M hb hn hi S h1 h2
    obtain rfl : i = 2 + N / 32 := by omega
    refine ⟨M, hb, S, h1, h2, Reach.one ?_⟩
    have c := slt_ofNat32 (2 + N / 32) (2 + N / 32) (by omega) (by omega)
    simp only [Nat.lt_irrefl, decide_false] at c
    simp only [step, bb97, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure, zero32]
  | succ n ih =>
    intro i M hb hn hi S h1 h2
    have hi' : i < 2 + N / 32 := by omega
    have c := slt_ofNat32 i (2 + N / 32) (by omega) (by omega)
    simp only [hi', decide_true] at c
    have hsz := A.h_size
    have hs := S.hs
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g := S.gep_h A i (by omega)
    have st := S.store_h A i (by omega) (Bits.ofBitVec 0)
    rw [bytes_ofBitVec] at st
    have S' := S.set_h A (hb' := writeBytes hb (4 * i) (encode 32 0)) (writeBytes_size _ _ _)
      (fun x hx => by rw [← bytes_ofBitVec]; exact writeBytes_clean _ _ _ rfl x hx)
    have a := run_add_ofNat32 i 1
      (M.set! bh { oh with bytes := writeBytes hb (4 * i) (encode 32 0) }) (by omega)
    obtain ⟨M', hb', r1, r2, r3, r4⟩ := ih (i + 1) _ _ (by omega) (by omega) S'
      (fun w hw => by
        by_cases e : w = i
        · subst e; exact readBytes_writeBytes_four _ _ _ (by omega)
        · rw [readBytes_four_ne _ _ _ _ (by omega) (by omega)]; exact h1 w (by omega))
      (fun w hw hw' => by
        rw [readBytes_four_ne _ _ _ _ (by omega) (by omega)]; exact h2 w (by omega) hw')
    refine ⟨M', hb', r1, r2, r3, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    refine Reach.head (M' := M) (l' := .bb99 (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem m.size 0) (.mem (m.size + 1) 0) i25
      (BitVec.ofNat 32 (2 + N / 32)) (BitVec.ofNat 32 i)) ?_ (Reach.head ?_ r4)
    · simp only [step, bb97, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb99, run_bind, bits_simp, Bits.run_index, ix, g, st, one32, a, run_pure]

/-- Whether one of the first `i` words of `ftab` is `x`. -/
def headBit (g : Nat → Nat) (i x : Nat) : Bool := (List.range i).any fun c => decide (g c = x)

theorem headBit_iff (g : Nat → Nat) (i x : Nat) : headBit g i x = true ↔ ∃ c < i, g c = x := by
  simp [headBit]

theorem headBit_succ (g : Nat → Nat) (i x : Nat) :
    headBit g (i + 1) x = (headBit g i x || decide (g i = x)) := by
  simp [headBit, List.range_succ]

/-- `blocksort.c:245`: `SET_BH(ftab[i])`, each `ftab[i] ≤ N`. The bits `0 .. N` are then those of the
`ftab` words. -/
theorem loop_heads (A : Args m bf be bh of oe oh N) {i25 : Ptr} {g : Nat → Nat}
    (hg : ∀ c < 256, g c ≤ N) {fb eb : Array Byte} :
    ∀ (n i : Nat) (M : Mem) (hb : Array Byte) (T : Nat → Option Bool), 256 - i = n → i ≤ 256 →
      St E m bf be bh of oe oh M fb eb hb (fun c => some (g c)) C →
      Marks hb ((N + 63) / 32 + 1) T → (∀ x < N + 1, T x = some (headBit g i x)) →
      ∃ M' hb' T', St E m bf be bh of oe oh M' fb eb hb' (fun c => some (g c)) C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ (∀ x < N + 1, T' x = some (headBit g 256 x)) ∧
        Reach E (2 * n + 1)
          (.bb105 (BitVec.ofNat 32 i) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem m.size 0) (.mem (m.size + 1) 0) i25) M
          (.bb124 (BitVec.ofNat 32 0) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i M hb T hn hi S hT h1
    obtain rfl : i = 256 := by omega
    refine ⟨M, hb, T, S, hT, h1, Reach.one ?_⟩
    have c : BitVec.slt (BitVec.ofNat 32 256) (256 : BitVec 32) = false := by decide
    simp only [step, bb105, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure, zero32]
  | succ n ih =>
    intro i M hb T hn hi S hT h1
    have hi' : i < 256 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        slt_ofNat32 i 256 (by omega) (by omega)]
      simp [hi']
    have hgi := hg i hi'
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := run_gep_arr S.tab ((i : Int) * 4) (by omega) (by omega)
    have l1 := run_load_arr S.tab i (by omega) (g i) rfl
    have s1 := run_shl1 (g i % 32) (by omega) M
    have s2 := run_ashr5 (g i) (by omega) M
    have ix2 := toInt_signExtend_ofNat32 (g i / 32) (by omega)
    have g2 := S.gep_h A (g i / 32) (by omega)
    obtain ⟨a, M1, hb1, l2, st, S1, hT1⟩ := S.setbh A hT (k := g i) (by omega)
    have ad := run_add_ofNat32 i 1 M1 (by omega)
    obtain ⟨M', hb', T', r1, r2, r3, r5⟩ := ih (i + 1) M1 hb1 _ (by omega) (by omega) S1 hT1
      (fun x hx => by
        unfold mark
        rw [headBit_succ]
        by_cases e : x = g i
        · rw [ite_eq_left e, decide_eq_true e.symm, Bool.or_true]
        · rw [ite_eq_right e, decide_eq_false (fun h => e h.symm), Bool.or_false, h1 x hx])
    refine ⟨M', hb', T', r1, r2, r3, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    refine Reach.head (M' := M) (l' := .bb107 (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem m.size 0) (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 i)) ?_
      (Reach.head ?_ r5)
    · simp only [step, bb105, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb107, run_bind, bits_simp, Bits.run_index, ix, g1, l1, and31, s1, s2, ix2,
        g2, l2, st, one32, ad, run_pure]

/-- `blocksort.c:254-257`: the sentinels. -/
theorem loop_sentinels (A : Args m bf be bh of oe oh N) {i25 : Ptr} {F : Nat → Option Nat}
    {fb eb : Array Byte} :
    ∀ (n i : Nat) (M : Mem) (hb : Array Byte) (T : Nat → Option Bool), 32 - i = n → i ≤ 32 →
      St E m bf be bh of oe oh M fb eb hb F C → Marks hb ((N + 63) / 32 + 1) T →
      (∀ x < N + 2 * i, T x ≠ none) → T 0 = some true →
      (1 ≤ i → T N = some true ∧ T (N + 1) = some false) →
      ∃ M' hb' T', St E m bf be bh of oe oh M' fb eb hb' F C ∧
        Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧ (∀ x < N, T' x = T x) ∧
        Reach E (2 * n + 1)
          (.bb124 (BitVec.ofNat 32 i) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25) M
          (.bb155 (BitVec.ofNat 32 1) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
            (.mem (m.size + 1) 0) i25) M' := by
  have hN := A.N_lt
  intro n
  induction n with
  | zero =>
    intro i M hb T hn hi S hT h1 h2 h3
    obtain rfl : i = 32 := by omega
    refine ⟨M, hb, T, S, hT, ⟨h1, h2, (h3 (by omega)).1, (h3 (by omega)).2⟩, fun _ _ => rfl,
      Reach.one ?_⟩
    have c : BitVec.slt (BitVec.ofNat 32 32) (32 : BitVec 32) = false := by decide
    simp only [step, bb124, run_bind, bits_simp, Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte,
      run_pure, one32]
  | succ n ih =>
    intro i M hb T hn hi S hT h1 h2 h3
    have hi' : i < 32 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (32 : BitVec 32) = true := by
      rw [show (32 : BitVec 32) = BitVec.ofNat 32 32 from rfl,
        slt_ofNat32 i 32 (by omega) (by omega)]
      simp [hi']
    have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
    have mu := fun M => run_mul_ofNat32 2 i M (by omega) (by omega) (by omega)
    have ad := fun M => run_add_ofNat32 N (2 * i) M (by omega)
    have ad1 := fun M => run_add_ofNat32 (N + 2 * i) 1 M (by omega)
    have s1 := fun M => run_shl1 ((N + 2 * i) % 32) (by omega) M
    have s2 := fun M => run_ashr5 (N + 2 * i) (by omega) M
    have ix := toInt_signExtend_ofNat32 ((N + 2 * i) / 32) (by omega)
    have g1 := S.gep_h A ((N + 2 * i) / 32) (by omega)
    obtain ⟨a, M1, hb1, l1, st1, S1, hT1⟩ := S.setbh A hT (k := N + 2 * i) (by omega)
    have t1 := fun M => run_shl1 ((N + 2 * i + 1) % 32) (by omega) M
    have t2 := fun M => run_ashr5 (N + 2 * i + 1) (by omega) M
    have ix2 := toInt_signExtend_ofNat32 ((N + 2 * i + 1) / 32) (by omega)
    have g2 := S1.gep_h A ((N + 2 * i + 1) / 32) (by omega)
    obtain ⟨b, M2, hb2, l2, st2, S2, hT2⟩ := S1.clearbh A hT1 (k := N + 2 * i + 1) (by omega)
    have ad2 := run_add_ofNat32 i 1 M2 (by omega)
    obtain ⟨M', hb', T', r1, r2, r3, r4, r5⟩ := ih (i + 1) M2 hb2 _ (by omega) (by omega) S2 hT2
      (fun x hx => by
        unfold mark
        split
        · simp
        · split
          · simp
          · exact h1 x (by omega))
      (by unfold mark
          rw [ite_neg (by omega)]
          split
          · rfl
          · exact h2)
      (fun _ => by
        unfold mark
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h; simp
        · obtain ⟨p, q⟩ := h3 h
          rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
          exact ⟨p, q⟩)
    have low : ∀ x < N, T' x = T x := fun x hx => by
      rw [r4 x hx]
      unfold mark
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨M', hb', T', r1, r2, r3, low, ?_⟩
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    refine Reach.head (M' := M) (l' := .bb126 (.mem bf 0) (.mem be 0) (.mem bh 0)
      (BitVec.ofNat 32 N) v (.mem (m.size + 1) 0) i25 (BitVec.ofNat 32 i)) ?_
      (Reach.head ?_ r5)
    · simp only [step, bb124, run_bind, bits_simp, Bits.run_branch, c, ↓reduceIte, run_pure]
    · simp only [step, bb126, run_bind, bits_simp, Bits.run_index, two, mu, ad, and31, s1, s2, ix,
        g1, l1, st1, one32, ad1, t1, t2, ix2, g2, l2, st2, ad2, run_pure]

/-- Bytes that are no pointer's decode to a word. -/
theorem decode_ne_none (b0 b1 b2 b3 : Byte) (h0 : b0.bits ≠ none) (h1 : b1.bits ≠ none)
    (h2 : b2.bits ≠ none) (h3 : b3.bits ≠ none) :
    ∃ a, Bits.decode 32 [b0, b1, b2, b3] = some a := by
  obtain ⟨x0, e0⟩ := Option.ne_none_iff_exists'.1 h0
  obtain ⟨x1, e1⟩ := Option.ne_none_iff_exists'.1 h1
  obtain ⟨x2, e2⟩ := Option.ne_none_iff_exists'.1 h2
  obtain ⟨x3, e3⟩ := Option.ne_none_iff_exists'.1 h3
  exact ⟨_, by simp only [Bits.decode, decodeNat2, e0, e1, e2, e3, Option.map_some]; rfl⟩

/-- **From `bb94` to the doubling loop** (`blocksort.c:243-257`). `hh`: the word of `bhtab` past
the zeroed ones, which the sentinels reach when `N % 32 ≠ 0`, holds no byte of a pointer. -/
theorem run_setup (A : Args m bf be bh of oe oh N) {i25 : Ptr} {g : Nat → Nat}
    (hg : ∀ c < 256, g c ≤ N) (hg0 : g 0 = 0)
    (hh : ∀ x, 4 * (2 + N / 32) ≤ x → x < 4 * ((N + 63) / 32 + 1) → (oh.bytes[x]!).bits ≠ none)
    {fb eb : Array Byte} {M : Mem}
    (S : St E m bf be bh of oe oh M fb eb oh.bytes (fun c => some (g c)) C) :
    ∃ M' hb' T', St E m bf be bh of oe oh M' fb eb hb' (fun c => some (g c)) C ∧
      Marks hb' ((N + 63) / 32 + 1) T' ∧ Good T' N ∧
      (∀ x < N, T' x = some (headBit g 256 x)) ∧
      Reach E (2 * N + 600)
        (.bb94 (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem m.size 0) (.mem (m.size + 1) 0) i25) M
        (.bb155 (BitVec.ofNat 32 1) (.mem bf 0) (.mem be 0) (.mem bh 0) (BitVec.ofNat 32 N) v
          (.mem (m.size + 1) 0) i25) M' := by
  have hN := A.N_lt
  have hsz := A.h_size
  obtain ⟨M1, hb1, S1, z1, z2, R1⟩ := loop_zeroH (E := E) (v := v) (i25 := i25) A (2 + N / 32) 0 M
    oh.bytes (by omega) (by omega) S (fun w hw => absurd hw (by omega)) (fun _ _ _ => rfl)
  -- the bits after the zeroing
  let T : Nat → Option Bool := fun i =>
    (Bits.decode 32 (readBytes hb1 (4 * (i / 32)) 4)).bind fun a => tb a (i % 32)
  have hdec : ∀ w < (N + 63) / 32 + 1, ∃ a, Bits.decode 32 (readBytes hb1 (4 * w) 4) = some a := by
    intro w hw
    by_cases e : w < 2 + N / 32
    · rw [z1 w e, ← bytes_ofBitVec, decode_bytes _ rfl]; exact ⟨_, rfl⟩
    · rw [z2 w (by omega) hw, readBytes_four _ _ (by omega)]
      exact decode_ne_none _ _ _ _ (hh _ (by omega) (by omega)) (hh _ (by omega) (by omega))
        (hh _ (by omega) (by omega)) (hh _ (by omega) (by omega))
  have hT : Marks hb1 ((N + 63) / 32 + 1) T := by
    intro w hw
    obtain ⟨a, ha⟩ := hdec w hw
    refine ⟨a, ha, fun j hj => ?_⟩
    show _ = Option.bind _ _
    rw [show (32 * w + j) / 32 = w by omega, show (32 * w + j) % 32 = j by omega, ha]; rfl
  have hT0 : ∀ x < N + 1, T x = some (headBit g 0 x) := by
    intro x hx
    show Option.bind _ _ = _
    rw [z1 _ (by omega), ← bytes_ofBitVec, decode_bytes _ rfl, Option.bind_some, tb_masked,
      tb_ofBitVec _ _ (by omega)]
    simp [headBit]
  obtain ⟨M2, hb2, T2, S2, hT2, t1, R2⟩ := loop_heads (E := E) (v := v) (i25 := i25) A hg
    256 0 M1 hb1 T rfl (by omega) S1 hT hT0
  obtain ⟨M3, hb3, T3, S3, hT3, G3, low, R3⟩ := loop_sentinels (E := E) (v := v) (i25 := i25) A
    32 0 M2 hb2 T2 rfl (by omega) S2 hT2 (fun x hx => by rw [t1 x (by omega)]; simp)
    (by rw [t1 0 (by omega), (headBit_iff g 256 0).2 ⟨0, by omega, hg0⟩])
    (fun h => absurd h (by omega))
  have heads : ∀ x < N, T3 x = some (headBit g 256 x) := fun x hx => by
    rw [low x hx, t1 x (by omega)]
  refine ⟨M3, hb3, T3, S3, hT3, G3, heads, (Reach.head ?_ ((R1.trans R2).trans R3)).mono (by omega)⟩
  have d := run_sdiv32 N M (by omega)
  have ad := run_add_ofNat32 2 (N / 32) M (by omega)
  have two : (2 : BitVec 32) = BitVec.ofNat 32 2 := rfl
  simp only [step, bb94, run_bind, d, two, ad, run_pure, zero32]

end

end Bzip2.Bridge.Fn.fallbackSort
