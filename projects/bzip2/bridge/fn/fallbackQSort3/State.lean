import fn.fallbackQSort3.Proof

/-!
# `fallbackQSort3`: the memory during a run, `Int32` facts, and the swaps

The memory during a run of `fallbackQSort3 (fmap, eclass, loSt, hiSt)` (`blocksort.c:92-180`) is
`fm (stk E m L H) bf of bs`: the caller's memory `m`, the two stack arrays `stackLo` and `stackHi`
pushed after it holding the words `L` and `H` (`stk`, `Mem.lean`), and `fmap`'s object `of`
(number `bf`, an object of `m`) with its bytes replaced by `bs` (`fallbackSimpleSort.fm`). The
stores into `fmap` (the swaps of `blocksort.c:140`, `:151`, `:159`, `:72`) change `bs`; the stores
of `fpush` (`blocksort.c:107`, `:172-178`) change `L` and `H`; a call of `fallbackSimpleSort`
(`blocksort.c:115`) changes `bs` as that function's `Spec` says.

This file proves:
* the accesses to the stack arrays in such a memory (`fm_lo`, `fm_hi`, `fm_set_lo`, `fm_set_hi`);
* that the callee's `Hyps` and `StackRoom E _ 0` hold in it (`fm_hyps`, `fm_room`), and that the
  memory the callee leaves is again of this form (`fm_fm`);
* the `Int32` facts of the loop indices (`slt_ofInt32`, `run_add_ofInt` ...);
* `EC bs j c`: word `j` of `bs` is an index into `eclass` whose word is `c`; and what the
  swap of two words of the window does (`swp`, `swp_win`, `swp_read`).

`writeBytes_get!`-style facts used here come from `fn/fallbackSimpleSort/Words.lean`.
-/

namespace Bzip2.Bridge.Fn.fallbackQSort3

open Bzip2.Bridge
open fallbackSimpleSort (fm Win Out Hyps)

/-! ## `Int32` facts about `BitVec.ofInt 32` -/

theorem toInt_ofInt (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := fallbackSimpleSort.toInt_ofInt32 x h0 h1

theorem slt_ofInt32 (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) : BitVec.slt (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = decide (x < y) := by
  rw [BitVec.slt, toInt_ofInt x hx0 hx1, toInt_ofInt y hy0 hy1]

theorem ofInt_zero32 : (0 : BitVec 32) = BitVec.ofInt 32 0 := rfl

theorem ofInt_one32 : (1 : BitVec 32) = BitVec.ofInt 32 1 := rfl

theorem ofInt_ten32 : (10 : BitVec 32) = BitVec.ofInt 32 10 := rfl

theorem ofInt_99 : (99 : BitVec 32) = BitVec.ofInt 32 99 := rfl

theorem ofNat_ofInt32 (n : Nat) : BitVec.ofNat 32 n = BitVec.ofInt 32 (n : Int) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]

/-- `x + c`, an `add nsw` that does not overflow. -/
theorem run_add_ofInt (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x + c) (h1 : x + c < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x + c)), M) :=
  fallbackSimpleSort.run_add_ofInt32 x c M hx0 hx1 hc0 hc1 h0 h1

/-- `x - c`, a `sub nsw` that does not overflow. -/
theorem run_sub_ofInt (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x - c) (h1 : x - c < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - c)), M) :=
  fallbackSimpleSort.run_sub_ofInt32 x c M hx0 hx1 hc0 hc1 h0 h1

theorem toInt_sext (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    ((BitVec.ofInt 32 x).signExtend 64).toInt = x :=
  fallbackSimpleSort.toInt_signExtend_ofInt32 x h0 h1

/-- `(lo + hi) >> 1` (`blocksort.c:129`), an `ashr` of a non-negative sum. -/
theorem sshiftRight_ofInt (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).sshiftRight 1 = BitVec.ofInt 32 (x / 2) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, toInt_ofInt x (by omega) h1, toInt_ofInt (x / 2) (by omega)
    (by omega)]
  simp [Int.shiftRight_eq_div_pow]

/-- An `eclass` word `c` against the pivot `med`, both below `2 ^ 31`: `sub nsw` does not
overflow (`blocksort.c:138`, `:149`). -/
theorem ssubOverflow_lt (c d : BitVec 32) (hc : c.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    BitVec.ssubOverflow c d = false := by
  have ec : c.toInt = c.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have ed : d.toInt = d.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  rw [BitVec.ssubOverflow, ec, ed]
  simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
  omega

theorem toInt_sub_lt (c d : BitVec 32) (hc : c.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    (c - d).toInt = (c.toNat : Int) - d.toNat := by
  have ec : c.toInt = c.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have ed : d.toInt = d.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have := ssubOverflow_lt c d hc hd
  rw [BitVec.ssubOverflow, ec, ed] at this
  simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff] at this
  rw [BitVec.toInt_sub, ec, ed]
  apply Int.bmod_eq_of_le <;> omega

theorem sub_eq_zero_lt (c d : BitVec 32) :
    (c - d == (0 : BitVec 32)) = decide (c = d) := by
  by_cases h : c = d
  · subst h; simp
  · have : ¬ (c - d = 0#32) := by bv_omega
    simp [h]; exact this

theorem slt_zero_sub (c d : BitVec 32) (hc : c.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    BitVec.slt (0 : BitVec 32) (c - d) = decide (d.toNat < c.toNat) := by
  rw [BitVec.slt, toInt_sub_lt c d hc hd]
  rw [show (0 : BitVec 32).toInt = 0 from rfl]
  simp only [decide_eq_decide]
  omega

theorem slt_sub_zero (c d : BitVec 32) (hc : c.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    BitVec.slt (c - d) (0 : BitVec 32) = decide (c.toNat < d.toNat) := by
  rw [BitVec.slt, toInt_sub_lt c d hc hd]
  rw [show (0 : BitVec 32).toInt = 0 from rfl]
  simp only [decide_eq_decide]
  omega

/-! ## The memory during a run -/

section
variable {E : Env} {m : Mem} {bf be : Nat} {of oe : Obj} {hiSt : Int} {N : Nat}

theorem set!_comm {α : Type} (a : Array α) (i j : Nat) (x y : α) (h : i ≠ j) :
    (a.set! i x).set! j y = (a.set! j y).set! i x := by
  apply Array.ext_getElem?
  intro k
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all

theorem fm_lo (hb : bf < m.size) (L H : Nat → Option Nat) (bs : Array Byte) :
    (fm (stk E m L H) bf of bs)[m.size]? = some (arr (aLo E m) 100 L) := by
  rw [fallbackSimpleSort.fm_ne _ _ (by omega), stk_lo]

theorem fm_hi (hb : bf < m.size) (L H : Nat → Option Nat) (bs : Array Byte) :
    (fm (stk E m L H) bf of bs)[m.size + 1]? = some (arr (aHi E m) 100 H) := by
  rw [fallbackSimpleSort.fm_ne _ _ (by omega), stk_hi]

theorem fm_set_lo (hb : bf < m.size) (L L' H : Nat → Option Nat) (bs : Array Byte) :
    (fm (stk E m L H) bf of bs).set! m.size (arr (aLo E m) 100 L') = fm (stk E m L' H) bf of bs := by
  unfold fm
  rw [set!_comm _ _ _ _ _ (by omega), stk_set_lo]

theorem fm_set_hi (hb : bf < m.size) (L H H' : Nat → Option Nat) (bs : Array Byte) :
    (fm (stk E m L H) bf of bs).set! (m.size + 1) (arr (aHi E m) 100 H') =
      fm (stk E m L H') bf of bs := by
  unfold fm
  rw [set!_comm _ _ _ _ _ (by omega), stk_set_hi]

/-- The memory a call of `fallbackSimpleSort` leaves is of the same form. -/
theorem fm_fm (M : Mem) (bs bs' : Array Byte) :
    fm (fm M bf of bs) bf { of with bytes := bs } bs' = fm M bf of bs' := by
  unfold fm
  rw [fallbackSimpleSort.set!_set!_same]

theorem fm_stackSize (M : Mem) (hM : M[bf]? = some of) (bs : Array Byte)
    (hs : bs.size = of.bytes.size) (b : Nat) :
    Mem.stackSize (fm M bf of bs) b = Mem.stackSize M b := by
  unfold Mem.stackSize
  by_cases hb : b = bf
  · subst hb
    have hlt := fallbackSimpleSort.lt_size_of_get? hM
    rw [hM]
    simp [fm, Array.set!, hlt, hs]
  · rw [fallbackSimpleSort.fm_ne _ _ hb]

theorem fm_room (h : Hyps m bf be of oe hiSt N) (hsr : StackRoom E m 832) (L H : Nat → Option Nat)
    (bs : Array Byte) (hs : bs.size = of.bytes.size) : StackRoom E (fm (stk E m L H) bf of bs) 0 := by
  have := stk_room E m L H hsr
  unfold StackRoom at this ⊢
  rw [Mem.stackUse_congr (fm_stackSize _ (stk_hyps h E L H).f_obj bs hs)]
  exact this

/-- The callee's `Hyps`, for a range ending at `hi ≤ hiSt`, in the memory of a run. -/
theorem fm_hyps (h : Hyps m bf be of oe hiSt N) (L H : Nat → Option Nat) (bs : Array Byte)
    (hs : bs.size = of.bytes.size) (hi : Int) (hhi : hi ≤ hiSt) :
    Hyps (fm (stk E m L H) bf of bs) bf be { of with bytes := bs } oe hi N where
  f_obj := fallbackSimpleSort.fm_f (stk_hyps h E L H) bs
  f_live := h.f_live
  f_writable := h.f_writable
  f_size := by have := h.f_size; simp only [hs]; omega
  e_obj := fallbackSimpleSort.fm_e (stk_hyps h E L H) bs
  e_live := h.e_live
  e_ne := h.e_ne
  e_size := h.e_size
  e_words := h.e_words
  N_le := h.N_le

end

/-! ## Words, `eclass` words, and swaps -/

/-- Word `j` of `fmap` (bytes `bs`) is `v`. -/
def FW (bs : Array Byte) (j : Int) (v : BitVec 32) : Prop :=
  readBytes bs (4 * j.toNat) 4 = encode 32 v

/-- Word `j` of `fmap` is an index into `eclass` (bytes `eb`) whose word is `c`. -/
def EC (eb bs : Array Byte) (j : Int) (c : BitVec 32) : Prop :=
  ∃ v : BitVec 32, FW bs j v ∧ readBytes eb (4 * v.toNat) 4 = encode 32 c

theorem encode32_inj {v w : BitVec 32} (h : encode 32 v = encode 32 w) : v = w := by
  have h1 := fallbackSimpleSort.decode_encode32 v
  rw [h, fallbackSimpleSort.decode_encode32 w] at h1
  exact (Option.some.inj h1).symm

theorem EC_unique {eb bs : Array Byte} {j : Int} {c d : BitVec 32} (h1 : EC eb bs j c)
    (h2 : EC eb bs j d) : c = d := by
  obtain ⟨v, hv, hc⟩ := h1
  obtain ⟨w, hw, hd⟩ := h2
  unfold FW at hv hw
  rw [hv] at hw
  have := encode32_inj hw
  subst this
  rw [hc] at hd
  exact encode32_inj hd

/-- `fmap[i]` and `fmap[j]` swapped: the two loads come first, then `fmap[i] = vj` and
`fmap[j] = vi` (the order of every swap in the lifted code). -/
def swp (bs : Array Byte) (i j : Int) (vi vj : BitVec 32) : Array Byte :=
  writeBytes (writeBytes bs (4 * i.toNat) (encode 32 vj)) (4 * j.toNat) (encode 32 vi)

theorem swp_size (bs : Array Byte) (i j : Int) (vi vj : BitVec 32) :
    (swp bs i j vi vj).size = bs.size := by
  simp [swp, fallbackSimpleSort.writeBytes_size]

/-- A word other than the two swapped ones reads as before. -/
theorem swp_read_ne {bs : Array Byte} {i j k : Int} (vi vj : BitVec 32) (h0 : 0 ≤ i) (h1 : 0 ≤ j)
    (h2 : 0 ≤ k) (hi : 4 * i + 4 ≤ (bs.size : Int)) (hk : 4 * k + 4 ≤ (bs.size : Int))
    (eki : k ≠ i) (ekj : k ≠ j) :
    readBytes (swp bs i j vi vj) (4 * k.toNat) 4 = readBytes bs (4 * k.toNat) 4 := by
  unfold swp
  rw [fallbackSimpleSort.readBytes_four_ne _ _ _ _
    (by rw [fallbackSimpleSort.writeBytes_size]; omega) (by omega),
    fallbackSimpleSort.readBytes_four_ne _ _ _ _ (by omega) (by omega)]

theorem EC_swp {eb bs : Array Byte} {i j k : Int} {c : BitVec 32} (vi vj : BitVec 32) (h0 : 0 ≤ i)
    (h1 : 0 ≤ j) (h2 : 0 ≤ k) (hi : 4 * i + 4 ≤ (bs.size : Int)) (hk : 4 * k + 4 ≤ (bs.size : Int))
    (eki : k ≠ i) (ekj : k ≠ j) (h : EC eb bs k c) : EC eb (swp bs i j vi vj) k c := by
  obtain ⟨v, hv, hc⟩ := h
  exact ⟨v, by unfold FW; rw [swp_read_ne vi vj h0 h1 h2 hi hk eki ekj]; exact hv, hc⟩

/-- A swap of two words of the window keeps `Win` and `Out`. -/
theorem swp_win {bs0 bs : Array Byte} {lo hi : Int} {N : Nat} (hs : bs.size = bs0.size)
    (hsz : 4 * (hi + 1) ≤ (bs.size : Int)) (hw : Win bs lo hi N) (ho : Out bs0 bs lo hi)
    (h0 : 0 ≤ lo) (i j : Int) (hi0 : lo ≤ i) (hi1 : i ≤ hi) (hj0 : lo ≤ j) (hj1 : j ≤ hi)
    (vi vj : BitVec 32) (hvi : vi.toNat < N) (hvj : vj.toNat < N) :
    (swp bs i j vi vj).size = bs0.size ∧ Win (swp bs i j vi vj) lo hi N ∧
      Out bs0 (swp bs i j vi vj) lo hi := by
  obtain ⟨hw1, ho1⟩ := fallbackSimpleSort.win_store hs hsz hw ho i h0 hi0 hi1 vj hvj
  have hs1 : (writeBytes bs (4 * i.toNat) (encode 32 vj)).size = bs0.size := by
    rw [fallbackSimpleSort.writeBytes_size]; exact hs
  obtain ⟨hw2, ho2⟩ := fallbackSimpleSort.win_store hs1
    (by rw [fallbackSimpleSort.writeBytes_size]; exact hsz) hw1 ho1 j h0 hj0 hj1 vi hvi
  exact ⟨by rw [swp_size]; exact hs, hw2, ho2⟩

end Bzip2.Bridge.Fn.fallbackQSort3
