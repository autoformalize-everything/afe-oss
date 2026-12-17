import Bzip2.Bridge.Proofs.Ops

/-!
# `unRLE_obuf_to_output_FAST`: general facts about bytes, fields, operations and `Int32`s

What the proof needs beyond `Bzip2.Bridge.Proofs.Ops`, none of it about this function:

* bytes: `writeBytes_size`, `writeBytes_get!`, `writeBytes_append`, `readBytes_eq`,
  `readBytes_congr`, the encodings' lengths and loads (`decode_encode32`, `decodePtr_encodePtr`);
* fields: `put bs base fs`, the bytes `bs` with the fields `fs` (each a byte offset from `base`
  and the bytes it holds) written over them, with what a load reads from it
  (`readBytes_put_field`, `readBytes_put_out`) and what a store makes of it (`writeBytes_put`);
* operations: `run_loadPtr`, `run_lshr`, `run_add`, `run_sub`, `run_mul`, next to `Ops.lean`'s
  `run_load`, `run_shl`, `run_add_nsw`;
* `Int32` facts as `Nat` facts.

They belong in the shared library (`bridge/Bzip2/Bridge/Proofs/`), which a function task may not
change; the results record lists them under follow-ups. Several of them are also in
`fn/add_pair_to_block/Mem.lean` and `fn/BZ2_hbCreateDecodeTables/Mem.lean`, which this function
may not import (they are not its callees).
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST

open Bzip2.Bridge

/-! ## Bytes -/

theorem writeBytes_size (a : Array Byte) (o : Nat) (bs : List Byte) :
    (writeBytes a o bs).size = a.size := by
  induction bs generalizing a o with
  | nil => rfl
  | cons b bs ih => simp [writeBytes, ih]

/-- A store, byte by byte: the bytes from `o` are `bs`, the others as they were. -/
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

theorem writeBytes_append (a : Array Byte) (o : Nat) (xs ys : List Byte) :
    writeBytes a o (xs ++ ys) = writeBytes (writeBytes a o xs) (o + xs.length) ys := by
  induction xs generalizing a o with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, writeBytes, ih, List.length_cons]
    congr 1; omega

/-- A load reads the bytes it covers, one by one. -/
theorem readBytes_eq (a : Array Byte) (o n : Nat) (h : o + n ≤ a.size) :
    readBytes a o n = (List.range n).map fun i => a[o + i]! := by
  apply List.ext_getElem
  · simp [readBytes]; omega
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    simp only [readBytes, Array.toList_extract, List.extract, List.getElem_take,
      List.getElem_drop, Array.getElem_toList, List.getElem_map, List.getElem_range]
    rw [getElem!_pos a (o + i) (by omega)]

/-- Two arrays that agree on the bytes `[o, o + n)` read the same there. -/
theorem readBytes_congr (a b : Array Byte) (o n : Nat) (ha : o + n ≤ a.size)
    (hb : o + n ≤ b.size) (h : ∀ i < n, a[o + i]! = b[o + i]!) :
    readBytes a o n = readBytes b o n := by
  rw [readBytes_eq a o n ha, readBytes_eq b o n hb]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

/-- The bytes a load reads, when they are those of a list. -/
theorem readBytes_of_get! (a : Array Byte) (o : Nat) (v : List Byte) (h : o + v.length ≤ a.size)
    (hv : ∀ k < v.length, a[o + k]! = v[k]!) : readBytes a o v.length = v := by
  rw [readBytes_eq a o _ h]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [hv i h2, getElem!_pos v i h2]

theorem encode8 (v : BitVec 8) : encode 8 v = [.val v] := by
  simp [encode]

@[simp] theorem encode32_length (v : BitVec 32) : (encode 32 v).length = 4 := by
  simp [encode]

@[simp] theorem encodePtr_length (p : Ptr) : (encodePtr p).length = 8 := by
  simp [encodePtr]

theorem decode_encode32 (v : BitVec 32) : decode 32 (encode 32 v) = some v := by
  rw [encode32]
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem decode8_val (b : BitVec 8) : decode 8 [.val b] = some b := by
  simp [decode, decodeNat]

theorem decodePtr_encodePtr (p : Ptr) : decodePtr (encodePtr p) = some p := by
  simp [encodePtr, decodePtr, List.range_succ]

/-! ## Fields written over an object's bytes -/

/-- The byte the fields `fs` put at the relative position `q`: the first field `(o, v)` with
`o ≤ q < o + v.length` gives `v[q - o]`, and none gives `none`. -/
def fieldAt : List (Nat × List Byte) → Nat → Option Byte
  | [], _ => none
  | (o, v) :: fs, q => if o ≤ q ∧ q < o + v.length then v[q - o]? else fieldAt fs q

/-- The bytes `bs` with the fields `fs` written over them, their offsets counted from `base`. -/
def put (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte)) : Array Byte :=
  bs.mapIdx fun p b => if base ≤ p then (fieldAt fs (p - base)).getD b else b

/-- No two fields overlap. -/
def Disj (fs : List (Nat × List Byte)) : Prop :=
  fs.Pairwise fun a b => a.1 + a.2.length ≤ b.1 ∨ b.1 + b.2.length ≤ a.1

/-- The fields with the one at offset `o` now holding `w`. -/
def setField (fs : List (Nat × List Byte)) (o : Nat) (w : List Byte) : List (Nat × List Byte) :=
  fs.map fun f => if f.1 = o then (o, w) else f

theorem fieldAt_none (fs : List (Nat × List Byte)) (q : Nat)
    (h : ∀ f ∈ fs, ¬ (f.1 ≤ q ∧ q < f.1 + f.2.length)) : fieldAt fs q = none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨o, v⟩ := f
    simp only [fieldAt]
    rw [ite_neg (h (o, v) (by simp)), ih (fun f hf => h f (by simp [hf]))]

theorem fieldAt_of_mem (fs : List (Nat × List Byte)) (hd : Disj fs) (o : Nat) (v : List Byte)
    (hm : (o, v) ∈ fs) (k : Nat) (hk : k < v.length) : fieldAt fs (o + k) = v[k]? := by
  induction fs with
  | nil => simp at hm
  | cons f fs ih =>
    obtain ⟨o', v'⟩ := f
    simp only [Disj, List.pairwise_cons] at hd
    simp only [fieldAt]
    rcases List.mem_cons.mp hm with he | hm'
    · cases he
      rw [ite_pos (by omega), show o + k - o = k by omega]
    · have := hd.1 (o, v) hm'
      simp only at this
      rw [ite_neg (by omega)]
      exact ih hd.2 hm'

theorem fieldAt_setField_out (fs : List (Nat × List Byte)) (o : Nat) (w : List Byte)
    (hl : ∀ f ∈ fs, f.1 = o → f.2.length = w.length) (q : Nat)
    (hq : ¬ (o ≤ q ∧ q < o + w.length)) : fieldAt (setField fs o w) q = fieldAt fs q := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨o', v'⟩ := f
    simp only [setField, List.map_cons] at ih ⊢
    have ih' := ih (fun f hf => hl f (by simp [hf]))
    by_cases ho : o' = o
    · subst ho
      have := hl (o', v') (by simp) rfl
      simp only at this
      simp only [ite_true, fieldAt]
      rw [ite_neg hq, ite_neg (by omega), ih']
    · simp only [ho, ite_false, fieldAt]
      split_ifs
      · rfl
      · exact ih'

theorem fieldAt_setField_in (fs : List (Nat × List Byte)) (hd : Disj fs) (o : Nat)
    (v w : List Byte) (hm : (o, v) ∈ fs) (hl : v.length = w.length) (q : Nat)
    (hq : o ≤ q ∧ q < o + w.length) : fieldAt (setField fs o w) q = w[q - o]? := by
  induction fs with
  | nil => simp at hm
  | cons f fs ih =>
    obtain ⟨o', v'⟩ := f
    simp only [Disj, List.pairwise_cons] at hd
    simp only [setField, List.map_cons] at ih ⊢
    rcases List.mem_cons.mp hm with he | hm'
    · cases he
      simp only [ite_true, fieldAt]
      rw [ite_pos hq]
    · have := hd.1 (o, v) hm'
      simp only at this
      by_cases ho : o' = o
      · subst ho
        simp only [ite_true, fieldAt]
        rw [ite_pos hq]
      · simp only [ho, ite_false, fieldAt]
        rw [ite_neg (by omega)]
        exact ih hd.2 hm'

@[simp] theorem put_size (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte)) :
    (put bs base fs).size = bs.size := by
  simp [put]

theorem put_get! (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte)) (p : Nat)
    (hp : p < bs.size) :
    (put bs base fs)[p]! = if base ≤ p then (fieldAt fs (p - base)).getD bs[p]! else bs[p]! := by
  rw [getElem!_pos _ p (by simpa using hp), getElem!_pos bs p hp]
  simp [put, Array.getElem_mapIdx]

/-- No fields: the bytes as they were. -/
@[simp] theorem put_nil (bs : Array Byte) (base : Nat) : put bs base [] = bs := by
  apply ext!
  · simp
  · intro p hp
    rw [put_get! _ _ _ _ (by simpa using hp)]
    simp [fieldAt]

/-- A load of a field reads its bytes. -/
theorem readBytes_put_field (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte))
    (hd : Disj fs) (o : Nat) (v : List Byte) (hm : (o, v) ∈ fs)
    (hs : base + o + v.length ≤ bs.size) :
    readBytes (put bs base fs) (base + o) v.length = v := by
  apply readBytes_of_get! _ _ _ (by simp; omega)
  intro k hk
  rw [put_get! _ _ _ _ (by omega), ite_pos (by omega),
    show base + o + k - base = o + k by omega, fieldAt_of_mem fs hd o v hm k hk,
    List.getElem?_eq_getElem hk, Option.getD_some, getElem!_pos v k hk]

/-- A load of bytes no field covers reads them as they were. -/
theorem readBytes_put_out (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte)) (c n : Nat)
    (h : ∀ f ∈ fs, f.1 + f.2.length ≤ c ∨ c + n ≤ f.1) (hs : base + c + n ≤ bs.size) :
    readBytes (put bs base fs) (base + c) n = readBytes bs (base + c) n := by
  apply readBytes_congr _ _ _ _ (by simp; omega) hs
  intro k hk
  rw [put_get! _ _ _ _ (by omega), ite_pos (by omega),
    fieldAt_none fs _ (fun f hf => by have := h f hf; omega)]
  rfl

/-- A store of a field's width at its offset: the field now holds what is stored. -/
theorem writeBytes_put (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte))
    (hd : Disj fs) (o : Nat) (v w : List Byte) (hm : (o, v) ∈ fs) (hl : v.length = w.length)
    (hall : ∀ f ∈ fs, f.1 = o → f.2.length = w.length) :
    writeBytes (put bs base fs) (base + o) w = put bs base (setField fs o w) := by
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < bs.size := by simpa [writeBytes_size] using hp
    rw [writeBytes_get! _ _ _ _ (by simpa using hp'), put_get! _ _ _ _ hp',
      put_get! _ _ _ _ hp']
    by_cases h1 : base + o ≤ p ∧ p < base + o + w.length
    · rw [ite_pos h1, ite_pos (by omega),
        fieldAt_setField_in fs hd o v w hm hl (p - base) (by omega),
        show p - base - o = p - (base + o) by omega,
        List.getElem?_eq_getElem (by omega), Option.getD_some,
        getElem!_pos w _ (by omega)]
    · rw [ite_neg h1]
      by_cases h2 : base ≤ p
      · rw [ite_pos h2, ite_pos h2, fieldAt_setField_out fs o w hall (p - base) (by omega)]
      · rw [ite_neg h2, ite_neg h2]

/-- Fields that hold what the bytes already hold change nothing. -/
theorem put_self (bs : Array Byte) (base : Nat) (fs : List (Nat × List Byte)) (hd : Disj fs)
    (h : ∀ f ∈ fs, base + f.1 + f.2.length ≤ bs.size ∧
      readBytes bs (base + f.1) f.2.length = f.2) : put bs base fs = bs := by
  apply ext!
  · simp
  · intro p hp
    have hp' : p < bs.size := by simpa using hp
    rw [put_get! _ _ _ _ hp']
    split_ifs with hb
    · cases hfa : fieldAt fs (p - base) with
      | none => rfl
      | some x =>
        simp only [Option.getD_some]
        -- the field that covers `p`
        have : ∃ f ∈ fs, f.1 ≤ p - base ∧ p - base < f.1 + f.2.length := by
          by_contra hn
          push Not at hn
          rw [fieldAt_none fs _ (fun f hf hc => by have := hn f hf hc.1; omega)] at hfa
          cases hfa
        obtain ⟨⟨o, v⟩, hf, ho1, ho2⟩ := this
        simp only at ho1 ho2
        have hk := fieldAt_of_mem fs hd o v hf (p - base - o) (by omega)
        rw [show o + (p - base - o) = p - base by omega, hfa] at hk
        obtain ⟨hs, hr⟩ := h (o, v) hf
        simp only at hs hr
        have := congrArg (fun l => l[p - base - o]?) hr
        rw [readBytes_eq _ _ _ hs, List.getElem?_map, List.getElem?_range (by omega),
          Option.map_some] at this
        rw [← hk, show base + o + (p - base - o) = p by omega] at this
        exact (Option.some.inj this).symm
    · rfl

/-! ## Operations -/

theorem run_loadPtr {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj} {p : Ptr}
    (h : m[b]? = some obj) (hl : obj.live = true) (h0 : 0 ≤ o) (hn : o + 8 ≤ obj.bytes.size)
    (ha : o % align = 0) (hv : decodePtr (readBytes obj.bytes o.toNat 8) = some p) :
    (loadPtr (.mem b o) align).run m = .ok (p, m) := by
  unfold loadPtr
  rw [run_bind, run_access h hl h0 (by exact_mod_cast hn) ha]
  simp only [hv]
  rfl

theorem run_storePtr {q : Ptr} {b : Nat} {o : Int} {align : Nat} {m : Mem} {obj : Obj}
    (h : m[b]? = some obj) (hl : obj.live = true) (hw : obj.writable = true) (h0 : 0 ≤ o)
    (hn : o + 8 ≤ obj.bytes.size) (ha : o % align = 0) :
    (storePtr q (.mem b o) align).run m =
      .ok ((), m.set! b { obj with bytes := writeBytes obj.bytes o.toNat (encodePtr q) }) := by
  unfold storePtr
  exact run_storeBytes h hl hw h0 (by rw [encodePtr_length]; exact_mod_cast hn) ha

theorem run_lshr {w : Nat} {a b : BitVec w} {m : Mem} (h : b.toNat < w) :
    (lshr a b).run m = .ok (a >>> b.toNat, m) := by
  simp [lshr, show ¬ w ≤ b.toNat by omega]
  rfl

theorem run_add {w : Nat} {a b : BitVec w} {m : Mem} :
    (add false false a b).run m = .ok (a + b, m) := by
  simp [add]
  rfl

theorem run_sub {w : Nat} {a b : BitVec w} {m : Mem} :
    (sub false false a b).run m = .ok (a - b, m) := by
  simp [sub]
  rfl

theorem run_mul {w : Nat} {a b : BitVec w} {m : Mem} :
    (mul false false a b).run m = .ok (a * b, m) := by
  simp [mul]
  rfl

/-! ## `Int32` facts as `Nat` facts -/

theorem toInt_ofNat32 (j : Nat) (h : j < 2 ^ 31) : (BitVec.ofNat 32 j).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem slt_ofNat32 (j a : Nat) (hj : j < 2 ^ 31) (ha : a < 2 ^ 31) :
    BitVec.slt (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  rw [BitVec.slt, toInt_ofNat32 j hj, toInt_ofNat32 a ha]
  simp

theorem ule_ofNat32 (j a : Nat) (hj : j < 2 ^ 32) (ha : a < 2 ^ 32) :
    BitVec.ule (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j ≤ a) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ha]

theorem ult_ofNat32 (j a : Nat) (hj : j < 2 ^ 32) (ha : a < 2 ^ 32) :
    BitVec.ult (BitVec.ofNat 32 j) (BitVec.ofNat 32 a) = decide (j < a) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ha]

theorem toInt_signExtend_ofNat32 (j : Nat) (h : j < 2 ^ 31) :
    ((BitVec.ofNat 32 j).signExtend 64).toInt = j := by
  rw [BitVec.toInt_signExtend_of_le (by omega), toInt_ofNat32 j h]

theorem toInt_setWidth64_ofNat32 (j : Nat) (h : j < 2 ^ 32) :
    ((BitVec.ofNat 32 j).setWidth 64).toInt = j := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

theorem saddOverflow_ofNat32 (v c : Nat) (h : v + c < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) (BitVec.ofNat 32 c) = false := by
  rw [BitVec.saddOverflow, toInt_ofNat32 v (by omega), toInt_ofNat32 c (by omega)]
  simp
  omega

theorem saddOverflow_minus_one (v : Nat) (h1 : 1 ≤ v) (h : v < 2 ^ 31) :
    BitVec.saddOverflow (BitVec.ofNat 32 v) (BitVec.ofInt 32 (-1)) = false := by
  have hm : (BitVec.ofInt 32 (-1)).toInt = -1 := by decide
  rw [BitVec.saddOverflow, toInt_ofNat32 v h, hm]
  simp
  omega

theorem ofNat_add32 (v c : Nat) :
    BitVec.ofNat 32 v + BitVec.ofNat 32 c = BitVec.ofNat 32 (v + c) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem ofNat_add_one32 (v : Nat) : BitVec.ofNat 32 v + 1 = BitVec.ofNat 32 (v + 1) :=
  ofNat_add32 v 1

theorem ofNat_sub_one32 (v : Nat) (h : 1 ≤ v) :
    BitVec.ofNat 32 v + BitVec.ofInt 32 (-1) = BitVec.ofNat 32 (v - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← ofNat_add32 u 1]
  have : BitVec.ofNat 32 1 + BitVec.ofInt 32 (-1) = 0 := by decide
  rw [BitVec.add_assoc, this]
  simp

theorem ofNat32_beq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = decide (a = b) := by
  by_cases e : a = b
  · subst e; simp
  · have : BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
      intro h'
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact e this
    simp [this, e]

theorem ofNat32_bne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a != BitVec.ofNat 32 b) = !decide (a = b) := by
  rw [bne, ofNat32_beq a b ha hb]

theorem setWidth8_ofNat32 (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = BitVec.ofNat 8 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem one32 : (1 : BitVec 32) = BitVec.ofNat 32 1 := rfl

/-- A byte, widened to 32 bits (`zext i8 to i32`). -/
theorem setWidth32_byte (x : UInt8) : x.toBitVec.setWidth 32 = BitVec.ofNat 32 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]

/-- A byte held in 32 bits, narrowed back (`trunc i32 to i8`). -/
theorem setWidth8_byte (x : UInt8) : (BitVec.ofNat 32 x.toNat).setWidth 8 = x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
  have := x.toNat_lt
  omega

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_FAST
