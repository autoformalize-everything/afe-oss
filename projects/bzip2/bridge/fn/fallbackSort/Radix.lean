import fn.fallbackSort.Mem

/-!
# `fallbackSort`: the initial radix sort (`blocksort.c:230-233`)

One lemma per loop, from its head to the head of the next loop, by induction on the iterations
left. Each gives the number of blocks it runs and the words of `ftab` and `ftabCopy` it leaves.
-/

namespace Bzip2.Bridge.Fn.fallbackSort

open Bzip2.Bridge
open fallbackQSort3 (arr upd arr_size run_gep_arr run_load_arr run_store_arr toInt_ofNat32
  slt_ofNat32 toInt_signExtend_ofNat32 run_add_ofNat32 zero32 one32)

section
variable {E : Env} {m : Mem} {fp ep hp : Ptr} {nb v : BitVec 32}

/-- **`for (i = 0; i < 257; i++) ftab[i] = 0;`** (`blocksort.c:230`): from `bb31` with
`ftab[0 .. i - 1]` zero, `2 * (257 - i) + 1` blocks reach `bb39` with all of `ftab` zero. -/
theorem loop_zero (C : Nat → Option Nat) :
    ∀ (n i : Nat) (F : Nat → Option Nat), 257 - i = n → i ≤ 257 → (∀ j < i, F j = some 0) →
      ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1))
          (.bb31 (BitVec.ofNat 32 i) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m F C) =
        (Step.run (step E) fuel
          (.bb39 (BitVec.ofNat 32 0) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m (fun _ => some 0) C) := by
  intro n
  induction n with
  | zero =>
    intro i F hn hi hF fuel
    obtain rfl : i = 257 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 257) (257 : BitVec 32) = false := by decide
    rw [arr_congr_fs F (fun _ => some 0) C (fun j hj => hF j hj)]
    simp only [Nat.mul_zero, Nat.zero_add, run_step_succ, step, bb31, run_bind, bits_simp,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, zero32]
  | succ n ih =>
    intro i F hn hi hF fuel
    have hi' : i < 257 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (257 : BitVec 32) = true := by
      rw [show (257 : BitVec 32) = BitVec.ofNat 32 257 from rfl,
        slt_ofNat32 i 257 (by omega) (by omega)]
      simp [hi']
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g := run_gep_arr (fs_F E m F C) ((i : Int) * 4) (by omega) (by omega)
    have st := run_store_arr (fs_F E m F C) i hi' (0 : BitVec 32)
    rw [fs_set_F] at st
    have a := run_add_ofNat32 i 1 (fs E m (upd F i (0 : BitVec 32).toNat) C) (by omega)
    rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega]
    simp only [run_step_succ, step, bb31, bb33, run_bind, bits_simp, Bits.run_branch, c,
      ↓reduceIte, run_pure, Bits.run_index, ix, g, st, one32, a]
    exact ih (i + 1) _ (by omega) (by omega) (fun j hj => by
      simp only [upd]
      split
      · rfl
      · exact hF j (by omega)) fuel

/-- The number of `j < i` whose block byte is `c`: `ftab[c]` after `i` iterations of
`blocksort.c:231`. -/
def cnt (blk : Nat → BitVec 8) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, c => cnt blk i c + if (blk i).toNat = c then 1 else 0

theorem cnt_le (blk : Nat → BitVec 8) : ∀ i c, cnt blk i c ≤ i
  | 0, _ => le_refl _
  | i + 1, c => by
    have := cnt_le blk i c
    simp only [cnt]; split <;> omega

theorem cnt_256 (blk : Nat → BitVec 8) : ∀ i, cnt blk i 256 = 0
  | 0 => rfl
  | i + 1 => by
    have := (blk i).isLt
    simp only [cnt, cnt_256 blk i]; split <;> omega

/-- A byte, zero-extended (`zext i8 to i64`). -/
theorem toInt_setWidth8 (b : BitVec 8) : (b.setWidth 64).toInt = b.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- What the radix sort needs of the block: `eclass` is the start of a live object `oe` of the
caller's memory, whose bytes `0 .. N - 1` are the defined bytes `blk j` (`eclass8`,
`blocksort.c:194-196`). -/
structure Blk (m : Mem) (be : Nat) (oe : Obj) (N : Nat) (blk : Nat → BitVec 8) : Prop where
  e_obj : m[be]? = some oe
  e_live : oe.live = true
  e_size : N ≤ oe.bytes.size
  e_bytes : ∀ j < N, readBytes oe.bytes j 1 = [.val (blk j)]

theorem Blk.lt {m : Mem} {be : Nat} {oe : Obj} {N : Nat} {blk : Nat → BitVec 8}
    (h : Blk m be oe N blk) : be < m.size :=
  (Array.getElem?_eq_some_iff.1 h.e_obj).1

/-- **`for (i = 0; i < nblock; i++) ftab[eclass8[i]]++;`** (`blocksort.c:231`): from `bb39`
with `ftab[c] = cnt blk i c`, `2 * (N - i) + 1` blocks reach `bb52` with `ftab[c]` the number of
bytes `c` in the block. -/
theorem loop_count {be : Nat} {oe : Obj} {N : Nat} {blk : Nat → BitVec 8} (hb : Blk m be oe N blk)
    (hN : N < 2 ^ 31) (C : Nat → Option Nat) :
    ∀ (n i : Nat) (F : Nat → Option Nat), N - i = n → i ≤ N → (∀ c < 257, F c = some (cnt blk i c)) →
      ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1))
          (.bb39 (BitVec.ofNat 32 i) fp (.mem be 0) hp (BitVec.ofNat 32 N) v (.mem m.size 0)
            (.mem (m.size + 1) 0) (.mem be 0))).run (fs E m F C) =
        (Step.run (step E) fuel
          (.bb52 (BitVec.ofNat 32 0) fp (.mem be 0) hp (BitVec.ofNat 32 N) v (.mem m.size 0)
            (.mem (m.size + 1) 0) (.mem be 0))).run
          (fs E m (fun c => some (cnt blk N c)) C) := by
  have hbe := hb.lt
  intro n
  induction n with
  | zero =>
    intro i F hn hi hF fuel
    obtain rfl : i = N := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (BitVec.ofNat 32 i) = false := by
      rw [slt_ofNat32 i i hN hN]; simp
    rw [arr_congr_fs F _ C (fun j hj => hF j hj)]
    simp only [Nat.mul_zero, Nat.zero_add, run_step_succ, step, bb39, run_bind, bits_simp,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, zero32]
  | succ n ih =>
    intro i F hn hi hF fuel
    have hi' : i < N := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (BitVec.ofNat 32 N) = true := by
      rw [slt_ofNat32 i N (by omega) hN]; simp [hi']
    have hbl := (blk i).isLt
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have he : (fs E m F C)[be]? = some oe := by rw [fs_old E m F C be hbe]; exact hb.e_obj
    have g1 : (gep (.mem be 0) [(i : Int)]).run (fs E m F C) = .ok (.mem be i, fs E m F C) := by
      rw [run_gep he hb.e_live (by simp [inbounds]; have := hb.e_size; omega)]
      simp
    have l1 : (load 8 (.mem be (i : Int)) 1).run (fs E m F C) =
        .ok (Bits.ofBitVec (blk i), fs E m F C) := by
      refine run_load he hb.e_live (by omega) (by have := hb.e_size; simp; omega) (by simp) ?_
      rw [show (i : Int).toNat = i by omega, hb.e_bytes i hi']
      simp [decode, decodeNat]
    have ix2 := toInt_setWidth8 (blk i)
    have g2 := run_gep_arr (fs_F E m F C) (((blk i).toNat : Int) * 4) (by omega) (by omega)
    have hFc := hF (blk i).toNat (by omega)
    have l2 := run_load_arr (fs_F E m F C) (blk i).toNat (by omega) _ hFc
    have hc := cnt_le blk i (blk i).toNat
    have a1 := run_add_ofNat32 (cnt blk i (blk i).toNat) 1 (fs E m F C) (by omega)
    have st := run_store_arr (fs_F E m F C) (blk i).toNat (by omega)
      (BitVec.ofNat 32 (cnt blk i (blk i).toNat + 1))
    rw [fs_set_F] at st
    have a2 := run_add_ofNat32 i 1 (fs E m (upd F (blk i).toNat
      (BitVec.ofNat 32 (cnt blk i (blk i).toNat + 1)).toNat) C) (by omega)
    rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega]
    simp only [run_step_succ, step, bb39, bb41, run_bind, bits_simp, Bits.run_branch, c,
      ↓reduceIte, run_pure, Bits.run_index, ix, g1, l1, ix2, g2, l2, one32, a1, st, a2]
    refine ih (i + 1) _ (by omega) (by omega) (fun d hd => ?_) fuel
    simp only [upd, cnt]
    by_cases e : d = (blk i).toNat
    · subst e
      simp only [↓reduceIte, fallbackQSort3.toNat_ofNat32 _ (show cnt blk i (blk i).toNat + 1 < 2 ^ 32 by omega)]
    · simp only [e, Ne.symm e, ↓reduceIte, hF d hd, Nat.add_zero]

/-- `x - 1` for `1 ≤ x < 2 ^ 31` (`sub nsw`). -/
theorem run_sub_one32 (a : Nat) (M : Mem) (h1 : 1 ≤ a) (h : a < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofNat 32 a)) (Bits.ofBitVec 1)).run M =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 (a - 1)), M) := by
  have ho : BitVec.ssubOverflow (BitVec.ofNat 32 a) 1 = false := by
    rw [BitVec.ssubOverflow, toInt_ofNat32 a h]
    rw [show (1 : BitVec 32).toInt = 1 from rfl]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  have e : BitVec.ofNat 32 a - 1 = BitVec.ofNat 32 (a - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [show (1 : BitVec 32).toNat = 1 from rfl]
    omega
  rw [run_sub_nsw (by rw [ho]; simp), e]

/-- **`for (i = 0; i < 256; i++) ftabCopy[i] = ftab[i];`** (`blocksort.c:232`): from `bb52` with
`ftab` holding `g` and `ftabCopy[0 .. i - 1]` copied, `2 * (256 - i) + 1` blocks reach `bb63` with
`ftabCopy` holding `g`. -/
theorem loop_copy (g : Nat → Nat) (hg : ∀ c, g c < 2 ^ 32) :
    ∀ (n i : Nat) (C : Nat → Option Nat), 256 - i = n → i ≤ 256 → (∀ j < i, C j = some (g j)) →
      ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1))
          (.bb52 (BitVec.ofNat 32 i) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m (fun c => some (g c)) C) =
        (Step.run (step E) fuel
          (.bb63 (BitVec.ofNat 32 1) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m (fun c => some (g c)) (fun c => some (g c))) := by
  intro n
  induction n with
  | zero =>
    intro i C hn hi hC fuel
    obtain rfl : i = 256 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 256) (256 : BitVec 32) = false := by decide
    rw [arr_congr_fs_C _ C _ (fun j hj => hC j hj)]
    simp only [Nat.mul_zero, Nat.zero_add, run_step_succ, step, bb52, run_bind, bits_simp,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, one32]
  | succ n ih =>
    intro i C hn hi hC fuel
    have hi' : i < 256 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (256 : BitVec 32) = true := by
      rw [show (256 : BitVec 32) = BitVec.ofNat 32 256 from rfl,
        slt_ofNat32 i 256 (by omega) (by omega)]
      simp [hi']
    have ix := toInt_signExtend_ofNat32 i (by omega)
    have g1 := run_gep_arr (fs_F E m (fun c => some (g c)) C) ((i : Int) * 4) (by omega) (by omega)
    have l1 := run_load_arr (fs_F E m (fun c => some (g c)) C) i (by omega) (g i) rfl
    have g2 := run_gep_arr (fs_C E m (fun c => some (g c)) C) ((i : Int) * 4) (by omega) (by omega)
    have st := run_store_arr (fs_C E m (fun c => some (g c)) C) i hi' (BitVec.ofNat 32 (g i))
    rw [fs_set_C] at st
    have a := run_add_ofNat32 i 1 (fs E m (fun c => some (g c))
      (upd C i (BitVec.ofNat 32 (g i)).toNat)) (by omega)
    rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega]
    simp only [run_step_succ, step, bb52, bb54, run_bind, bits_simp, Bits.run_branch, c,
      ↓reduceIte, run_pure, Bits.run_index, ix, g1, l1, g2, st, one32, a]
    refine ih (i + 1) _ (by omega) (by omega) (fun j hj => ?_) fuel
    simp only [upd]
    by_cases e : j = i
    · subst e; simp only [↓reduceIte, fallbackQSort3.toNat_ofNat32 _ (hg j)]
    · simp only [e, ↓reduceIte]; exact hC j (by omega)

/-- The running sums `g 0 + ... + g c`: `ftab[c]` after `blocksort.c:233`. -/
def cum (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | c + 1 => cum g c + g (c + 1)

theorem cum_cnt_succ (blk : Nat → BitVec 8) (i : Nat) : ∀ c,
    cum (cnt blk (i + 1)) c = cum (cnt blk i) c + if (blk i).toNat ≤ c then 1 else 0
  | 0 => by
    simp only [cum, cnt]
    by_cases e : (blk i).toNat = 0
    · simp [e]
    · simp only [e, ↓reduceIte]; rw [if_neg (by omega)]
  | c + 1 => by
    show cum (cnt blk (i + 1)) c + cnt blk (i + 1) (c + 1) =
      cum (cnt blk i) c + cnt blk i (c + 1) + _
    rw [cum_cnt_succ blk i c]
    simp only [cnt]
    by_cases e : (blk i).toNat = c + 1
    · simp only [e, ↓reduceIte, show ¬ c + 1 ≤ c by omega, le_refl]; omega
    · simp only [e, ↓reduceIte]
      by_cases e2 : (blk i).toNat ≤ c
      · simp only [e2, ↓reduceIte, show (blk i).toNat ≤ c + 1 by omega]; omega
      · simp only [e2, ↓reduceIte, show ¬ (blk i).toNat ≤ c + 1 by omega]; omega

theorem cum_cnt_zero (blk : Nat → BitVec 8) : ∀ c, cum (cnt blk 0) c = 0
  | 0 => rfl
  | c + 1 => by
    show cum (cnt blk 0) c + cnt blk 0 (c + 1) = 0
    rw [cum_cnt_zero blk c]; rfl

/-- The running sums of the counts never pass the number of bytes counted. -/
theorem cum_cnt_le (blk : Nat → BitVec 8) : ∀ i c, cum (cnt blk i) c ≤ i
  | 0, c => by rw [cum_cnt_zero]
  | i + 1, c => by
    rw [cum_cnt_succ]
    have := cum_cnt_le blk i c
    split <;> omega

/-- The sum of all counts is the number of bytes. -/
theorem cum_cnt_255 (blk : Nat → BitVec 8) : ∀ i, cum (cnt blk i) 255 = i
  | 0 => cum_cnt_zero blk 255
  | i + 1 => by
    rw [cum_cnt_succ, cum_cnt_255 blk i]
    have := (blk i).isLt
    simp only [show (blk i).toNat ≤ 255 by omega, ↓reduceIte]

theorem cum_mono (g : Nat → Nat) {a b : Nat} (h : a ≤ b) : cum g a ≤ cum g b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have := ih (by omega); simp only [cum]; omega
    · obtain rfl : a = b + 1 := by omega
      exact le_refl _

/-- **`for (i = 1; i < 257; i++) ftab[i] += ftab[i-1];`** (`blocksort.c:233`): from `bb63` with
`ftab[0 .. i - 1]` the running sums of `g` and `ftab[i .. 256]` still `g`, `2 * (257 - i) + 1`
blocks reach `bb77` with `ftab` the running sums. The sums stay below `2 ^ 31` (`hg`). -/
theorem loop_cum (g : Nat → Nat) (hg : ∀ c < 257, cum g c < 2 ^ 31) (C : Nat → Option Nat) :
    ∀ (n i : Nat) (F : Nat → Option Nat), 257 - i = n → 1 ≤ i → i ≤ 257 →
      (∀ c < i, F c = some (cum g c)) → (∀ c, i ≤ c → c < 257 → F c = some (g c)) →
      ∀ fuel, (Step.run (step E) (fuel + (2 * n + 1))
          (.bb63 (BitVec.ofNat 32 i) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m F C) =
        (Step.run (step E) fuel
          (.bb77 (BitVec.ofNat 32 0) fp ep hp nb v (.mem m.size 0) (.mem (m.size + 1) 0) ep)).run
          (fs E m (fun c => some (cum g c)) C) := by
  intro n
  induction n with
  | zero =>
    intro i F hn hi1 hi hF hF' fuel
    obtain rfl : i = 257 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 257) (257 : BitVec 32) = false := by decide
    rw [arr_congr_fs F _ C (fun j hj => hF j hj)]
    simp only [Nat.mul_zero, Nat.zero_add, run_step_succ, step, bb63, run_bind, bits_simp,
      Bits.run_branch, c, Bool.false_eq_true, ↓reduceIte, run_pure, zero32]
  | succ n ih =>
    intro i F hn hi1 hi hF hF' fuel
    have hi' : i < 257 := by omega
    have c : BitVec.slt (BitVec.ofNat 32 i) (257 : BitVec 32) = true := by
      rw [show (257 : BitVec 32) = BitVec.ofNat 32 257 from rfl,
        slt_ofNat32 i 257 (by omega) (by omega)]
      simp [hi']
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    have hcum : cum g (p + 1) = cum g p + g (p + 1) := rfl
    have hp := hg p (by omega)
    have hp1 := hg (p + 1) hi'
    have s1 := run_sub_one32 (p + 1) (fs E m F C) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, one32] at s1
    have ix0 := toInt_signExtend_ofNat32 p (by omega)
    have ix := toInt_signExtend_ofNat32 (p + 1) (by omega)
    have g1 := run_gep_arr (fs_F E m F C) ((p : Int) * 4) (by omega) (by omega)
    have l1 := run_load_arr (fs_F E m F C) p (by omega) _ (hF p (by omega))
    have g2 := run_gep_arr (fs_F E m F C) (((p + 1 : Nat) : Int) * 4) (by omega) (by omega)
    have l2 := run_load_arr (fs_F E m F C) (p + 1) hi' _ (hF' (p + 1) le_rfl hi')
    have a1 := run_add_ofNat32 (g (p + 1)) (cum g p) (fs E m F C) (by omega)
    have st := run_store_arr (fs_F E m F C) (p + 1) hi' (BitVec.ofNat 32 (g (p + 1) + cum g p))
    rw [fs_set_F] at st
    have a2 := run_add_ofNat32 (p + 1) 1 (fs E m (upd F (p + 1)
      (BitVec.ofNat 32 (g (p + 1) + cum g p)).toNat) C) (by omega)
    rw [show fuel + (2 * (n + 1) + 1) = fuel + (2 * n + 1) + 1 + 1 by omega]
    simp only [run_step_succ, step, bb63, bb65, run_bind, bits_simp, Bits.run_branch, c,
      ↓reduceIte, run_pure, one32, s1, Bits.run_index, ix0, ix, g1, l1, g2, l2, a1, st, a2]
    refine ih (p + 1 + 1) _ (by omega) (by omega) (by omega) (fun d hd => ?_) (fun d hd hd' => ?_)
      fuel
    · simp only [upd]
      by_cases e : d = p + 1
      · subst e
        simp only [↓reduceIte, fallbackQSort3.toNat_ofNat32 _ (show g (p + 1) + cum g p < 2 ^ 32
          by omega), hcum, Nat.add_comm]
      · simp only [e, ↓reduceIte]; exact hF d (by omega)
    · simp only [upd, show d ≠ p + 1 by omega, ↓reduceIte]; exact hF' d (by omega) hd'

end

end Bzip2.Bridge.Fn.fallbackSort
