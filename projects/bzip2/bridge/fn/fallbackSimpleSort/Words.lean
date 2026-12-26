import fn.fallbackSimpleSort.Lifted
import Bzip2.Bridge.Proofs.Ops

/-!
# `fallbackSimpleSort`: `Int32` facts and the two word arrays

`fallbackSimpleSort (fmap, eclass, lo, hi)` (`blocksort.c:30-59`) reads and writes the words
`fmap[lo..hi]` and reads the words `eclass[fmap[j]]`. Both pointers are the start of their
objects: `BZ2_blockSort` passes `s->arr1` and `s->arr2` (`blocksort.c:1045`, `:1079`; allocated
at `bzlib.c:177-178`) to `fallbackSort`, which passes them on to `fallbackQSort3`
(`blocksort.c:297`), which passes them on here (`blocksort.c:115`).

The memory during a run is `fm m bf of bs`: the caller's memory `m` with the
bytes of `fmap`'s object `of` (number `bf`) replaced by `bs`. Every store of the run goes there.

`Win bs lo hi N` says that each word `lo .. hi` of `bs` holds a defined value below `N`
(`nblock`: an index into `eclass`). The stores of the insertion passes only move such words and
store back a word read from the window, so `Win` is the loop invariant that makes every
`eclass[fmap[j]]` load safe.

Some lemmas here are general and belong in the shared library (`Bzip2/Bridge/Proofs/`), a
follow-up: `toInt_ofInt32`, `writeBytes_size`, `writeBytes_get!` and `decode_encode32` are
copies of the ones in `fn/mainGtU/Mem.lean`; `readBytes_writeBytes_four`, `readBytes_four_ne`
and `set!_set!_same` are new.
-/

namespace Bzip2.Bridge.Fn.fallbackSimpleSort

open Bzip2.Bridge

/-! ## `Int32` facts -/

theorem toInt_ofInt32 (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le h0 h1

theorem toInt_signExtend_ofInt32 (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    ((BitVec.ofInt 32 x).signExtend 64).toInt = x := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofInt32 x h0 h1]

/-- A word below `2 ^ 31`, sign-extended (`sext`, `blocksort.c:44`, `:53`). -/
theorem toInt_signExtend_lt (v : BitVec 32) (h : v.toNat < 2 ^ 31) :
    (v.signExtend 64).toInt = v.toNat := by
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- A word, zero-extended (`zext`, `blocksort.c:45`, `:54`). -/
theorem toInt_setWidth_lt (v : BitVec 32) :
    (v.setWidth 64).toInt = v.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth]
  have := v.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem sle_ofInt32 (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) : BitVec.sle (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = decide (x ≤ y) := by
  rw [BitVec.sle, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1]

theorem beq_ofInt32 (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) : (BitVec.ofInt 32 x == BitVec.ofInt 32 y) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · have : BitVec.ofInt 32 x ≠ BitVec.ofInt 32 y := by
      intro e
      have := congrArg BitVec.toInt e
      rw [toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1] at this
      exact h this
    simp [h, this]

theorem slt_three_ofInt32 (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.slt (3 : BitVec 32) (BitVec.ofInt 32 x) = decide (3 < x) := by
  rw [BitVec.slt, toInt_ofInt32 x h0 h1]
  rfl

/-- `x + c`, an `add nsw` that does not overflow. -/
theorem run_add_ofInt32 (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x + c) (h1 : x + c < 2 ^ 31) :
    (add true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x + c)), M) := by
  have ho : BitVec.saddOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 c) = false := by
    rw [BitVec.saddOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 c hc0 hc1]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_add_nsw (by rw [ho]; simp), ← BitVec.ofInt_add]

/-- `x - c`, a `sub nsw` that does not overflow. -/
theorem run_sub_ofInt32 (x c : Int) (M : Mem) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31)
    (hc0 : -2 ^ 31 ≤ c) (hc1 : c < 2 ^ 31) (h0 : -2 ^ 31 ≤ x - c) (h1 : x - c < 2 ^ 31) :
    (sub true false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 c))).run
        M = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - c)), M) := by
  have ho : BitVec.ssubOverflow (BitVec.ofInt 32 x) (BitVec.ofInt 32 c) = false := by
    rw [BitVec.ssubOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 c hc0 hc1]
    simp only [decide_eq_false_iff_not, Bool.or_eq_false_iff]
    omega
  rw [run_sub_nsw (by rw [ho]; simp)]
  congr 3
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

theorem one32 : (1 : BitVec 32) = BitVec.ofInt 32 1 := rfl

theorem four32 : (4 : BitVec 32) = BitVec.ofInt 32 4 := rfl

/-! ## Bytes -/

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

theorem writeBytes_get! (a : Array Byte) (o : Nat) (bs : List Byte) (i : Nat) (hi : i < a.size) :
    (writeBytes a o bs)[i]! = if o ≤ i ∧ i < o + bs.length then bs[i - o]! else a[i]! := by
  induction bs generalizing a o with
  | nil => simp [writeBytes]
  | cons b bs ih =>
    simp only [writeBytes]
    rw [ih _ _ (by simpa using hi), get!_set! _ _ _ _ hi]
    simp only [List.length_cons]
    by_cases h1 : o + 1 ≤ i ∧ i < o + 1 + bs.length
    · rw [ite_pos h1, ite_pos (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, i - o = d + 1 := ⟨i - o - 1, by omega⟩
      rw [hd, List.getElem!_cons_succ, show i - (o + 1) = d by omega]
    · rw [ite_neg h1]
      by_cases h2 : o = i
      · subst h2; simp
      · rw [ite_neg h2, ite_neg (by omega)]

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

/-- A word just written reads back. -/
theorem readBytes_writeBytes_four (a : Array Byte) (o : Nat) (v : BitVec 32)
    (h : o + 4 ≤ a.size) : readBytes (writeBytes a o (encode 32 v)) o 4 = encode 32 v := by
  rw [readBytes_four _ _ (by rw [writeBytes_size]; exact h)]
  have g := fun i hi => writeBytes_get! a o (encode 32 v) i hi
  rw [g o (by omega), g (o + 1) (by omega), g (o + 2) (by omega), g (o + 3) (by omega),
    encode32_length]
  simp [encode32]

/-- A word the write does not overlap reads as before. -/
theorem readBytes_four_ne (a : Array Byte) (o p : Nat) (v : BitVec 32)
    (h : p + 4 ≤ a.size) (hne : o + 4 ≤ p ∨ p + 4 ≤ o) :
    readBytes (writeBytes a o (encode 32 v)) p 4 = readBytes a p 4 := by
  rw [readBytes_four _ _ (by rw [writeBytes_size]; exact h), readBytes_four _ _ h]
  have g := fun i hi => writeBytes_get! a o (encode 32 v) i hi
  rw [g p (by omega), g (p + 1) (by omega), g (p + 2) (by omega), g (p + 3) (by omega),
    encode32_length, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
    ite_neg (by omega)]

theorem set!_set!_same {α : Type} (a : Array α) (i : Nat) (x y : α) :
    (a.set! i x).set! i y = a.set! i y := by
  simp [Array.set!]

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The memory during a run -/

/-- The caller's memory `m` with the bytes of `fmap`'s object `of` (number `bf`) replaced by
`bs`. -/
def fm (m : Mem) (bf : Nat) (of : Obj) (bs : Array Byte) : Mem :=
  m.set! bf { of with bytes := bs }

/-- Words `lo .. hi` of `bs` each hold a defined value below `N`. -/
def Win (bs : Array Byte) (lo hi : Int) (N : Nat) : Prop :=
  ∀ j : Int, lo ≤ j → j ≤ hi →
    ∃ v : BitVec 32, readBytes bs (4 * j.toNat) 4 = encode 32 v ∧ v.toNat < N

/-- `bs` is `bs0` but for the bytes of words `lo .. hi`. -/
def Out (bs0 bs : Array Byte) (lo hi : Int) : Prop :=
  bs.size = bs0.size ∧
    ∀ i : Nat, ((i : Int) < 4 * lo ∨ 4 * (hi + 1) ≤ (i : Int)) → bs[i]! = bs0[i]!

/-- What the run needs of the caller's memory: `fmap` is the start of a live, writable object
`of` with room for words `0 .. hi`, `eclass` the start of another live object `oe` whose words
`0 .. N - 1` are defined, and `N ≤ 2 ^ 31`. -/
structure Hyps (m : Mem) (bf be : Nat) (of oe : Obj) (hi : Int) (N : Nat) : Prop where
  f_obj : m[bf]? = some of
  f_live : of.live = true
  f_writable : of.writable = true
  f_size : 4 * (hi + 1) ≤ (of.bytes.size : Int)
  e_obj : m[be]? = some oe
  e_live : oe.live = true
  e_ne : be ≠ bf
  e_size : 4 * N ≤ oe.bytes.size
  e_words : ∀ x < N, ∃ v : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 v
  N_le : N ≤ 2 ^ 31

section
variable {m : Mem} {bf be : Nat} {of oe : Obj} {hi : Int} {N : Nat}

theorem fm_f (h : Hyps m bf be of oe hi N) (bs : Array Byte) :
    (fm m bf of bs)[bf]? = some { of with bytes := bs } := by
  simp [fm, Array.set!, lt_size_of_get? h.f_obj]

theorem fm_e (h : Hyps m bf be of oe hi N) (bs : Array Byte) :
    (fm m bf of bs)[be]? = some oe := by
  simp only [fm, Array.set!]
  rw [Array.getElem?_setIfInBounds_ne (Ne.symm h.e_ne)]
  exact h.e_obj

theorem fm_ne (bs : Array Byte) (b : Nat) (hb : b ≠ bf) : (fm m bf of bs)[b]? = m[b]? := by
  simp only [fm, Array.set!]
  rw [Array.getElem?_setIfInBounds_ne (Ne.symm hb)]

theorem fm_self (h : Hyps m bf be of oe hi N) : fm m bf of of.bytes = m := by
  have hlt := lt_size_of_get? h.f_obj
  have hm : m[bf] = of := by simpa [hlt] using h.f_obj
  apply Array.ext
  · simp [fm]
  · intro i h1 h2
    simp only [fm, Array.set!]
    by_cases hi : bf = i
    · subst hi; simp [hm]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-- `&fmap[j]`. -/
theorem gep_f (h : Hyps m bf be of oe hi N) (bs : Array Byte) (hs : bs.size = of.bytes.size)
    (j : Int) (h0 : 0 ≤ j) (h1 : j ≤ hi) :
    (gep (.mem bf 0) [j * 4]).run (fm m bf of bs) = .ok (.mem bf (j * 4), fm m bf of bs) := by
  have := h.f_size
  rw [run_gep (fm_f h bs) h.f_live (by simp [inbounds, hs]; omega)]
  simp

/-- `fmap[j]`, a word of the window. -/
theorem load_f (h : Hyps m bf be of oe hi N) (bs : Array Byte) (hs : bs.size = of.bytes.size)
    (j : Int) (h0 : 0 ≤ j) (h1 : j ≤ hi) (v : BitVec 32)
    (hv : readBytes bs (4 * j.toNat) 4 = encode 32 v) :
    (load 32 (.mem bf (j * 4)) 4).run (fm m bf of bs) = .ok (Bits.ofBitVec v, fm m bf of bs) := by
  have := h.f_size
  apply run_load (fm_f h bs) h.f_live (by omega) (by simp [hs]; omega) (by omega)
  rw [show (j * 4).toNat = 4 * j.toNat by omega, show 32 / 8 = 4 by rfl, hv, decode_encode32]

/-- `fmap[j] = v`. -/
theorem store_f (h : Hyps m bf be of oe hi N) (bs : Array Byte) (hs : bs.size = of.bytes.size)
    (j : Int) (h0 : 0 ≤ j) (h1 : j ≤ hi) (v : BitVec 32) :
    (store (Bits.ofBitVec v) (.mem bf (j * 4)) 4).run (fm m bf of bs) =
      .ok ((), fm m bf of (writeBytes bs (4 * j.toNat) (encode 32 v))) := by
  have := h.f_size
  rw [run_store (fm_f h bs) h.f_live h.f_writable (by omega) (by simp [hs]; omega) (by omega)]
  simp only [fm, set!_set!_same]
  rw [show (j * 4).toNat = 4 * j.toNat by omega]

/-- `&eclass[x]`. -/
theorem gep_e (h : Hyps m bf be of oe hi N) (bs : Array Byte) (x : Nat) (hx : x < N) :
    (gep (.mem be 0) [(x : Int) * 4]).run (fm m bf of bs) =
      .ok (.mem be ((x : Int) * 4), fm m bf of bs) := by
  have := h.e_size
  rw [run_gep (fm_e h bs) h.e_live (by simp [inbounds]; omega)]
  simp

/-- `eclass[x]`, for `x < N`. -/
theorem load_e (h : Hyps m bf be of oe hi N) (bs : Array Byte) (x : Nat) (hx : x < N) :
    ∃ v : BitVec 32, readBytes oe.bytes (4 * x) 4 = encode 32 v ∧
      (load 32 (.mem be ((x : Int) * 4)) 4).run (fm m bf of bs) =
      .ok (Bits.ofBitVec v, fm m bf of bs) := by
  have := h.e_size
  obtain ⟨v, hv⟩ := h.e_words x hx
  refine ⟨v, hv, ?_⟩
  apply run_load (fm_e h bs) h.e_live (by omega) (by simp; omega) (by omega)
  rw [show ((x : Int) * 4).toNat = 4 * x by omega, show 32 / 8 = 4 by rfl, hv, decode_encode32]

/-- A store of a value below `N` into the window keeps `Win`, and `Out`. -/
theorem win_store {bs0 bs : Array Byte} {lo : Int} (hs : bs.size = bs0.size)
    (hsz : 4 * (hi + 1) ≤ (bs.size : Int))
    (hw : Win bs lo hi N) (ho : Out bs0 bs lo hi) (j : Int) (h0 : 0 ≤ lo) (hj0 : lo ≤ j)
    (hj1 : j ≤ hi) (v : BitVec 32) (hv : v.toNat < N) :
    Win (writeBytes bs (4 * j.toNat) (encode 32 v)) lo hi N ∧
      Out bs0 (writeBytes bs (4 * j.toNat) (encode 32 v)) lo hi := by
  refine ⟨fun k hk0 hk1 => ?_, ?_, fun i hi' => ?_⟩
  · by_cases hk : k = j
    · subst hk
      exact ⟨v, readBytes_writeBytes_four _ _ _ (by omega), hv⟩
    · obtain ⟨u, hu, hu'⟩ := hw k hk0 hk1
      refine ⟨u, ?_, hu'⟩
      rw [readBytes_four_ne _ _ _ _ (by omega) (by omega), hu]
  · rw [writeBytes_size]; exact ho.1
  · have hlt : i < bs.size ∨ bs.size ≤ i := Nat.lt_or_ge i bs.size
    rcases hlt with hlt | hlt
    · rw [writeBytes_get! _ _ _ _ hlt, encode32_length, ite_neg (by omega)]
      exact ho.2 i hi'
    · have h1 : (writeBytes bs (4 * j.toNat) (encode 32 v)).size ≤ i := by
        rw [writeBytes_size]; exact hlt
      rw [getElem!_neg _ _ (by omega), getElem!_neg _ _ (by omega)]

end

end Bzip2.Bridge.Fn.fallbackSimpleSort
