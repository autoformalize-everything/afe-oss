import fn.mainGtU.Lifted
import fn.mainGtU.Spec
import Bzip2.Bridge.Proofs.Ops

/-!
# `mainGtU`: values and memory, as the proof rewrites them

The `BitVec` facts the blocks need, as `Nat` and `Int` facts, and the memory during a call:
`withBudget m kd od obd B`, the memory `m` with the budget's four bytes holding `B`
(`Spec.lean`). `block` and `quadrant` are in other objects than the budget (`Hyps`), so they
read the same in every such memory; the budget reads `B`, and a store of `B'` gives
`withBudget m kd od obd B'`. The operations of the blocks are specialised to these memories
(`gep_blk`, `load_blk`, `gep_quad`, `load_quad`, `load_bud`, `store_bud`), so that the loop
proofs rewrite with facts that carry no side conditions.

Several lemmas here are general and belong in the shared library (`Bzip2/Bridge/Proofs/`):
`writeBytes_size`, `writeBytes_get!`, `writeBytes_writeBytes`, `readBytes_writeBytes`,
`writeBytes_of_readBytes`, `decode_encode16`, `decode_encode32`, `decode8_val`,
`set!_set!_same`, `toInt_ofInt32`, `run_sub_nsw`.
-/

namespace Bzip2.Bridge.Fn.mainGtU

open Bzip2.Bridge

/-! ## `BitVec` facts -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem toInt_ofInt32 (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le h0 h1

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- A place, zero-extended to 64 bits, as the offset `getelementptr` adds. -/
theorem toInt_setWidth64 (a : Nat) (h : a < 2 ^ 32) :
    ((BitVec.ofNat 32 a).setWidth 64).toInt = a := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- Two bytes compared as zero-extended `Int32`s (`c1 != c2`). -/
theorem bne_byte (x y : UInt8) :
    (x.toBitVec.setWidth 32 != y.toBitVec.setWidth 32) = (x.toNat != y.toNat) := by
  by_cases h : x.toNat = y.toNat
  · have : x.toBitVec.setWidth 32 = y.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; simpa using h
    rw [this, h]; simp
  · have : x.toBitVec.setWidth 32 ≠ y.toBitVec.setWidth 32 := by
      intro e; apply h; have := congrArg BitVec.toNat e; simpa using this
    rw [bne_iff_ne.mpr this, bne_iff_ne.mpr h]

/-- `c1 > c2` on bytes zero-extended to `Int32`s, a signed comparison in the IR. -/
theorem slt_byte (x y : BitVec 8) :
    BitVec.slt (y.setWidth 32) (x.setWidth 32) = decide (x.toNat > y.toNat) := by
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.slt, toInt_setWidth8 x, toInt_setWidth8 y]
  simp
where
  toInt_setWidth8 (x : BitVec 8) : (x.setWidth 32).toInt = x.toNat := by
    have hx := x.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- Two quadrant values compared as zero-extended `Int32`s (`s1 != s2`). -/
theorem bne_quad (p q : Nat) (hp : p < 2 ^ 16) (hq : q < 2 ^ 16) :
    ((BitVec.ofNat 16 p).setWidth 32 != (BitVec.ofNat 16 q).setWidth 32) = (p != q) := by
  by_cases h : p = q
  · subst h; simp
  · have : (BitVec.ofNat 16 p).setWidth 32 ≠ (BitVec.ofNat 16 q).setWidth 32 := by
      intro e; apply h; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    rw [bne_iff_ne.mpr this, bne_iff_ne.mpr h]

/-- `s1 > s2` on quadrant values zero-extended to `Int32`s, a signed comparison in the IR. -/
theorem slt_quad (p q : Nat) (hp : p < 2 ^ 16) (hq : q < 2 ^ 16) :
    BitVec.slt ((BitVec.ofNat 16 q).setWidth 32) ((BitVec.ofNat 16 p).setWidth 32) =
      decide (p > q) := by
  have e : ∀ x, x < 2 ^ 16 → ((BitVec.ofNat 16 x).setWidth 32).toInt = x := by
    intro x hx
    rw [BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  rw [BitVec.slt, e p hp, e q hq]
  simp

/-- The answer, an `i1` widened to `Int32` and truncated to the `i8` returned. -/
theorem ret_of_bool (c : Bool) : (if c = true then (1 : BitVec 32) else 0).setWidth 8 = ret8 c := by
  cases c <;> rfl

/-- `k = nblock + 8` (`blocksort.c:408`), an add without flags in the IR. -/
theorem ofNat_add_eight32 (n : Nat) :
    BitVec.ofNat 32 n + 8 = BitVec.ofInt 32 ((n : Int) + 8) := by
  rw [show ((n : Int) + 8) = ((n + 8 : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ssubOverflow_eight (k : Int) (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) :
    BitVec.ssubOverflow (BitVec.ofInt 32 k) 8 = false := by
  have h8 : (8 : BitVec 32).toInt = 8 := rfl
  rw [BitVec.ssubOverflow, toInt_ofInt32 k (by omega) h1, h8]
  simp
  omega

theorem ofInt_sub_eight32 (k : Int) : BitVec.ofInt 32 k - 8 = BitVec.ofInt 32 (k - 8) := by
  rw [show (8 : BitVec 32) = BitVec.ofInt 32 8 from rfl]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_sub, BitVec.toInt_ofInt]

/-- `k >= 0` (`blocksort.c:466`), a signed comparison. -/
theorem sle_zero_ofInt (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    BitVec.sle (0 : BitVec 32) (BitVec.ofInt 32 x) = decide (0 ≤ x) := by
  have h : (0 : BitVec 32).toInt = 0 := rfl
  rw [BitVec.sle, h, toInt_ofInt32 x h0 h1]

/-- `(*budget)--`: an add `nsw` of `-1` in the IR. -/
theorem saddOverflow_minus_one (B : Int) (h0 : -2 ^ 31 ≤ B - 1) (h1 : B < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofInt 32 B) (BitVec.ofInt 32 (-1)) = false := by
  have hm : (BitVec.ofInt 32 (-1)).toInt = -1 := rfl
  rw [BitVec.saddOverflow, toInt_ofInt32 B (by omega) h1, hm]
  simp
  omega

theorem ofInt_add_minus_one32 (B : Int) :
    BitVec.ofInt 32 B + BitVec.ofInt 32 (-1) = BitVec.ofInt 32 (B - 1) := by
  rw [← BitVec.ofInt_add]; rfl

/-- `i1 >= nblock` (`blocksort.c:460`), an unsigned comparison. -/
theorem ule_ofNat32 (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ule (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≤ b) := by
  rw [BitVec.ule]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_sub32 (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 32 by omega)]
  omega

theorem run_sub_nsw {w : Nat} {a b : BitVec w} {m : Mem} (h : ¬ BitVec.ssubOverflow a b) :
    (sub true false a b).run m = .ok (a - b, m) := by
  simp [sub, h]
  rfl

theorem run_add_plain {w : Nat} {a b : BitVec w} {m : Mem} :
    (add false false a b).run m = .ok (a + b, m) := by
  simp [add]
  rfl

theorem run_sub_plain {w : Nat} {a b : BitVec w} {m : Mem} :
    (sub false false a b).run m = .ok (a - b, m) := by
  simp [sub]
  rfl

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

/-- Writing over bytes just written, as many of them: only the second write remains. -/
theorem writeBytes_writeBytes (a : Array Byte) (o : Nat) (xs ys : List Byte)
    (h : xs.length = ys.length) : writeBytes (writeBytes a o xs) o ys = writeBytes a o ys := by
  apply ext!
  · simp [writeBytes_size]
  · intro i hi
    have hi' : i < a.size := by simpa [writeBytes_size] using hi
    rw [writeBytes_get! _ _ _ _ (by simpa [writeBytes_size] using hi'),
      writeBytes_get! _ _ _ _ hi', writeBytes_get! _ _ _ _ hi', h]
    split_ifs <;> rfl

theorem readBytes_writeBytes (a : Array Byte) (o : Nat) (bs : List Byte)
    (h : o + bs.length ≤ a.size) : readBytes (writeBytes a o bs) o bs.length = bs := by
  apply List.ext_getElem
  · simp [readBytes, writeBytes_size]; omega
  · intro i h1 h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList]
    have hlt : o + i < (writeBytes a o bs).size := by rw [writeBytes_size]; omega
    rw [← getElem!_pos (writeBytes a o bs) (o + i) hlt,
      writeBytes_get! _ _ _ _ (by rw [writeBytes_size] at hlt; exact hlt),
      ite_pos ⟨by omega, by omega⟩, show o + i - o = i by omega, getElem!_pos bs i h2]

/-- Writing the bytes an object already holds changes nothing. -/
theorem writeBytes_of_readBytes (a : Array Byte) (o : Nat) (bs : List Byte)
    (h : o + bs.length ≤ a.size) (hr : readBytes a o bs.length = bs) :
    writeBytes a o bs = a := by
  apply ext!
  · simp [writeBytes_size]
  · intro i hi
    have hi' : i < a.size := by simpa [writeBytes_size] using hi
    rw [writeBytes_get! _ _ _ _ hi']
    split_ifs with hio
    · rw [← hr]
      have hlt : i - o < (readBytes a o bs.length).length := by
        simp [readBytes]; omega
      rw [getElem!_pos (readBytes a o bs.length) (i - o) hlt]
      simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
        List.getElem_drop, Array.getElem_toList]
      rw [getElem!_pos a i hi']
      simp only [show o + (i - o) = i by omega]
    · rfl

theorem encode16 (v : BitVec 16) :
    encode 16 v = [.val (v.extractLsb' 0 8), .val (v.extractLsb' 8 8)] := by
  simp [encode, List.range_succ]

theorem decode_encode16 (v : BitVec 16) : decode 16 (encode 16 v) = some v := by
  rw [encode16]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem decode8_val (b : BitVec 8) : decode 8 [.val b] = some b := by
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp

theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

theorem set!_set!_same {α : Type} (a : Array α) (i : Nat) (x y : α) :
    (a.set! i x).set! i y = a.set! i y := by
  simp [Array.set!]

theorem lt_size_of_get? {α : Type} {a : Array α} {i : Nat} {x : α} (h : a[i]? = some x) :
    i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · simp [Array.getElem?_eq_none h'] at h

/-! ## The memory during a call -/

section
variable {m : Mem} {kb ob kq oq kd od : Nat} {obk obq obd : Obj} {block : ByteArray}
  {quadrant : Array Nat} {n i1 i2 : Nat} {budget : Int}

/-- The budget's object, holding `B`. -/
theorem withBudget_kd (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) :
    (withBudget m kd od obd B)[kd]? =
      some { obd with bytes := writeBytes obd.bytes od (encode 32 (BitVec.ofInt 32 B)) } := by
  simp [withBudget, Array.set!, lt_size_of_get? h.bud_obj]

/-- Every other object is as in `m`. -/
theorem withBudget_ne {b : Nat} (hne : b ≠ kd) (B : Int) :
    (withBudget m kd od obd B)[b]? = m[b]? := by
  simp [withBudget, Array.set!, Ne.symm hne]

/-- A store of `B'` into the budget of `withBudget m kd od obd B`. -/
theorem withBudget_set (B : Int) (v : BitVec 32) :
    (withBudget m kd od obd B).set! kd
        { { obd with bytes := writeBytes obd.bytes od (encode 32 (BitVec.ofInt 32 B)) } with
          bytes := writeBytes (writeBytes obd.bytes od (encode 32 (BitVec.ofInt 32 B))) od
            (encode 32 v) } =
      m.set! kd { obd with bytes := writeBytes obd.bytes od (encode 32 v) } := by
  rw [writeBytes_writeBytes _ _ _ _ (by rw [encode32_length, encode32_length])]
  simp only [withBudget, set!_set!_same]

/-- The memory before the call is `withBudget m kd od obd budget`: the budget already holds
`budget`. -/
theorem withBudget_self (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget) :
    withBudget m kd od obd budget = m := by
  have hlt := lt_size_of_get? h.bud_obj
  have hm : m[kd] = obd := by simpa [hlt] using h.bud_obj
  have hw : writeBytes obd.bytes od (encode 32 (BitVec.ofInt 32 budget)) = obd.bytes :=
    writeBytes_of_readBytes _ _ _ (by rw [encode32_length]; exact h.bud_size)
      (by rw [encode32_length]; exact h.bud_bytes)
  rw [withBudget, hw]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    by_cases hi : kd = i
    · subst hi; simp [hm]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-! ## The operations, specialised -/

theorem gep_blk (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) (a : Nat) (ha : a ≤ n + 34) :
    (gep (.mem kb ob) [((BitVec.ofNat 32 a).setWidth 64).toInt]).run (withBudget m kd od obd B) =
      .ok (.mem kb ((ob + a : Nat) : Int), withBudget m kd od obd B) := by
  have hn := h.n_lt
  have hs := h.blk_size
  have hb : (withBudget m kd od obd B)[kb]? = some obk := by
    rw [withBudget_ne (Ne.symm h.bud_ne_blk)]; exact h.blk_obj
  rw [run_gep hb h.blk_live (by simp [inbounds, toInt_setWidth64 a (by omega)]; omega)]
  simp [toInt_setWidth64 a (by omega)]

theorem load_blk (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) (a : Nat) (ha : a < n + 34) :
    (load 8 (.mem kb ((ob + a : Nat) : Int)) 1).run (withBudget m kd od obd B) =
      .ok ((block.get! a).toBitVec, withBudget m kd od obd B) := by
  have hs := h.blk_size
  have hb : (withBudget m kd od obd B)[kb]? = some obk := by
    rw [withBudget_ne (Ne.symm h.bud_ne_blk)]; exact h.blk_obj
  apply run_load hb h.blk_live (by omega) (by simp; omega) (by simp)
  rw [show ((ob + a : Nat) : Int).toNat = ob + a by omega, readBytes_one _ _ (by omega),
    h.blk_bytes a ha, decode8_val]

theorem gep_quad (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) (a : Nat) (ha : a ≤ n + 34) :
    (gep (.mem kq oq) [((BitVec.ofNat 32 a).setWidth 64).toInt * 2]).run
        (withBudget m kd od obd B) =
      .ok (.mem kq ((oq + 2 * a : Nat) : Int), withBudget m kd od obd B) := by
  have hn := h.n_lt
  have hs := h.quad_size
  have hb : (withBudget m kd od obd B)[kq]? = some obq := by
    rw [withBudget_ne (Ne.symm h.bud_ne_quad)]; exact h.quad_obj
  rw [run_gep hb h.quad_live (by simp [inbounds, toInt_setWidth64 a (by omega)]; omega)]
  simp [toInt_setWidth64 a (by omega)]
  omega

theorem load_quad (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) (a : Nat) (ha : a < n + 34) :
    (load 16 (.mem kq ((oq + 2 * a : Nat) : Int)) 2).run (withBudget m kd od obd B) =
      .ok (BitVec.ofNat 16 quadrant[a]!, withBudget m kd od obd B) := by
  have hs := h.quad_size
  have hal := h.quad_align
  have hb : (withBudget m kd od obd B)[kq]? = some obq := by
    rw [withBudget_ne (Ne.symm h.bud_ne_quad)]; exact h.quad_obj
  apply run_load hb h.quad_live (by omega) (by simp; omega) (by omega)
  rw [show ((oq + 2 * a : Nat) : Int).toNat = oq + 2 * a by omega, show 16 / 8 = 2 by rfl,
    h.quad_bytes a ha, decode_encode16]

theorem load_bud (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B : Int) :
    (load 32 (.mem kd od) 4).run (withBudget m kd od obd B) =
      .ok (BitVec.ofInt 32 B, withBudget m kd od obd B) := by
  have hs := h.bud_size
  have hal := h.bud_align
  apply run_load (withBudget_kd h B) h.bud_live (by omega) (by simp [writeBytes_size]; omega)
    (by omega)
  rw [show ((od : Nat) : Int).toNat = od by omega, show 32 / 8 = (encode 32 (BitVec.ofInt 32 B)).length
    by rw [encode32_length], readBytes_writeBytes _ _ _ (by rw [encode32_length]; omega),
    decode_encode32]

theorem store_bud (h : Hyps m kb ob kq oq kd od obk obq obd block quadrant n i1 i2 budget)
    (B B' : Int) :
    (store (BitVec.ofInt 32 B') (.mem kd od) 4).run (withBudget m kd od obd B) =
      .ok ((), withBudget m kd od obd B') := by
  have hs := h.bud_size
  have hal := h.bud_align
  rw [run_store (withBudget_kd h B) h.bud_live h.bud_writable (by omega)
    (by simp [writeBytes_size]; omega) (by omega)]
  rw [show ((od : Nat) : Int).toNat = od by omega, withBudget_set]
  rfl

end

end Bzip2.Bridge.Fn.mainGtU
