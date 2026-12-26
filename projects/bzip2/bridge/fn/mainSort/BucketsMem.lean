import fn.mainSort.Buckets

/-!
# The main bucket loop: operations on its memory

During a trip of the main loop (`blocksort.c:868-1005`) memory is `MM E m A X dead`: the call's
memory `mem E m A X`, then the dead stack objects of the calls that have returned. This module has
the reads and writes of the loop on that memory, and says which state `Holds` after each write.
`copyEnd` is signed (`blocksort.c:920`): the word that holds the `Int32` `x` is `u32 x`.
-/

namespace Bzip2.Bridge.Fn.mainSort

open Bzip2.Bridge
open Bzip2.Proofs.Compress.MainSort

/-! ## The memory -/

/-- The memory during a trip of the main loop. -/
def MM (E : Env) (m : Mem) (A : Args) (X : Bytes) (dead : Mem) : Mem := mem E m A X ++ dead

theorem has_dead {mm dead : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B) :
    Has (mm ++ dead) b B := by
  obtain ⟨o, ho, hl, hw, hbytes⟩ := h
  have hb := lt_size_of_get? ho
  exact ⟨o, by rw [Array.getElem?_append_left hb]; exact ho, hl, hw, hbytes⟩

theorem has_lt {mm : Mem} {b : Nat} {B : Array Byte} (h : Has mm b B) : b < mm.size := by
  obtain ⟨o, ho, -⟩ := h
  exact lt_size_of_get? ho

theorem upd_append {mm dead : Mem} {b : Nat} (B : Array Byte) (h : b < mm.size) :
    upd (mm ++ dead) b B = upd mm b B ++ dead := by
  apply Array.ext_getElem?
  intro c
  rw [upd_getElem?, Array.getElem?_append, Array.getElem?_append, upd_size, upd_getElem?]
  by_cases hc : b = c
  · subst hc
    rw [ite_eq_left rfl, ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
  · rw [ite_eq_right hc, ite_eq_right hc]

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}

/-- The eight written objects are in `MM` with the bytes `X`. -/
theorem hasMM (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) :
    Has (MM E m A X dead) A.pb X.P ∧ Has (MM E m A X dead) A.bb X.K ∧
    Has (MM E m A X dead) A.fb X.F ∧ Has (MM E m A X dead) A.kb X.B ∧
    Has (MM E m A X dead) (m.size + 1) X.J ∧ Has (MM E m A X dead) (m.size + 2) X.C ∧
    Has (MM E m A X dead) (m.size + 3) X.D :=
  have H := has_all h X
  ⟨has_dead H.P, has_dead H.K, has_dead H.F, has_dead H.B, has_dead H.J, has_dead H.C,
    has_dead H.D⟩

theorem mem_C (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) (m.size + 2) B = mem E m A { X with C := B } := by
  unfold mem
  dsimp only
  rw [upd_comm (show m.size + 2 ≠ m.size + 3 by omega), upd_upd]

theorem mem_D (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) (m.size + 3) B = mem E m A { X with D := B } := by
  unfold mem
  dsimp only
  rw [upd_upd]

theorem mem_B (h : Hyps E m A O w wf) (X : Bytes) (B : Array Byte) :
    upd (mem E m A X) A.kb B = mem E m A { X with B := B } := by
  have d := h.distinct
  have := d.kb_lt
  unfold mem
  dsimp only
  rw [upd_comm (show A.kb ≠ m.size + 3 by omega), upd_comm (show A.kb ≠ m.size + 2 by omega),
    upd_comm (show A.kb ≠ m.size + 1 by omega), upd_comm (show A.kb ≠ m.size by omega), upd_upd]

theorem MM_P (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) A.pb B = MM E m A { X with P := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).P), mem_P h]

theorem MM_K (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) A.bb B = MM E m A { X with K := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).K), mem_K h]

theorem MM_F (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) A.fb B = MM E m A { X with F := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).F), mem_F h]

theorem MM_B (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) A.kb B = MM E m A { X with B := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).B), mem_B h]

theorem MM_J (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) (m.size + 1) B = MM E m A { X with J := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).J), mem_J]

theorem MM_C (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) (m.size + 2) B = MM E m A { X with C := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).C), mem_C]

theorem MM_D (h : Hyps E m A O w wf) (X : Bytes) (dead : Mem) (B : Array Byte) :
    upd (MM E m A X dead) (m.size + 3) B = MM E m A { X with D := B } dead := by
  unfold MM
  rw [upd_append B (has_lt (has_all h X).D), mem_D]

end

/-! ## Reads and writes through `Has` -/

section

variable {mm : Mem} {b : Nat} {B : Array Byte}

theorem gep4 (h : Has mm b B) (j : Nat) (hj : 4 * j ≤ B.size) :
    (gep (.mem b 0) [(j : Int) * 4]).run mm = .ok (.mem b ((4 * j : Nat) : Int), mm) := by
  rw [run_gep_has h (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem gep1 (h : Has mm b B) (j : Nat) (hj : j ≤ B.size) :
    (gep (.mem b 0) [(j : Int)]).run mm = .ok (.mem b (j : Int), mm) := by
  rw [run_gep_has h (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem gep2 (h : Has mm b B) (o j : Nat) (hj : o + 2 * j ≤ B.size) :
    (gep (.mem b (o : Int)) [(j : Int) * 2]).run mm =
      .ok (.mem b ((o + 2 * j : Nat) : Int), mm) := by
  rw [run_gep_has h (by omega) (by omega) (by omega) (by omega)]
  congr 3
  omega

theorem load4 (h : Has mm b B) {j v : Nat} (hc : Cell 32 B 0 j v) (hj : 4 * j + 4 ≤ B.size) :
    (load 32 (.mem b ((4 * j : Nat) : Int)) 4).run mm =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 v), mm) :=
  run_load_cell h hc (by omega) (by omega) (by omega)

theorem load1 (h : Has mm b B) {j v : Nat} (hc : Cell 8 B 0 j v) (hj : j + 1 ≤ B.size) :
    (load 8 (.mem b (j : Int)) 1).run mm = .ok (Bits.ofBitVec (BitVec.ofNat 8 v), mm) :=
  run_load_cell h hc (by omega) (by omega) (by omega)

theorem store4 (h : Has mm b B) (j v : Nat) (hj : 4 * j + 4 ≤ B.size) :
    (store (Bits.ofBitVec (BitVec.ofNat 32 v)) (.mem b ((4 * j : Nat) : Int)) 4).run mm =
      .ok ((), upd mm b (wr 32 B 0 j v)) :=
  run_store_cell h (by omega) (by omega) (by omega)

theorem store1 (h : Has mm b B) (j v : Nat) (hj : j + 1 ≤ B.size) :
    (store (Bits.ofBitVec (BitVec.ofNat 8 v)) (.mem b (j : Int)) 1).run mm =
      .ok ((), upd mm b (wr 8 B 0 j v)) :=
  run_store_cell h (by omega) (by omega) (by omega)

theorem store2 (h : Has mm b B) (o j v : Nat) (ho : o % 2 = 0) (hj : o + 2 * j + 2 ≤ B.size) :
    (store (Bits.ofBitVec (BitVec.ofNat 16 v)) (.mem b ((o + 2 * j : Nat) : Int)) 2).run mm =
      .ok ((), upd mm b (wr 16 B o j v)) :=
  run_store_cell h (by omega) (by omega) (by omega)

end

/-- A byte, zero-extended to an index. -/
theorem run_index_byte (j : Nat) (hj : j < 256) (mm : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 8 j)).setWidth 64)).run mm = .ok ((j : Int), mm) := by
  rw [Bits.setWidth_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 8 by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_left (by omega)]

/-! ## `Int32` values -/

/-- The word that holds the `Int32` `x`. -/
def u32 (x : Int) : Nat := (BitVec.ofInt 32 x).toNat

theorem ofNat_u32 (x : Int) : BitVec.ofNat 32 (u32 x) = BitVec.ofInt 32 x := by
  unfold u32
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem toInt_ofInt32 (x : Int) (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  norm_num
  split_ifs <;> omega

theorem ofInt_toNat {x : Int} (h : 0 ≤ x) : BitVec.ofInt 32 x = BitVec.ofNat 32 x.toNat := by
  conv_lhs => rw [← Int.toNat_of_nonneg h]
  rw [BitVec.ofInt_natCast]

theorem slt_ofInt32 (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) :
    BitVec.slt (BitVec.ofInt 32 x) (BitVec.ofInt 32 y) = decide (x < y) := by
  rw [BitVec.slt, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1]

theorem ofInt32_inj {x y : Int} (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) (h : BitVec.ofInt 32 x = BitVec.ofInt 32 y) : x = y := by
  rw [← toInt_ofInt32 x hx0 hx1, h, toInt_ofInt32 y hy0 hy1]

theorem run_addI (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) (h0 : -2 ^ 31 ≤ x + y) (h1 : x + y < 2 ^ 31) (nsw : Bool) (mm : Mem) :
    (add nsw false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 y))).run
        mm = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x + y)), mm) := by
  rw [run_add _ (by simp), BitVec.ofInt_add]
  intro _
  rw [BitVec.saddOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1]
  simp
  omega

theorem ofInt32_sub (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) : BitVec.ofInt 32 x - BitVec.ofInt 32 y = BitVec.ofInt 32 (x - y) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1, BitVec.toInt_ofInt]

theorem run_subI (x y : Int) (hx0 : -2 ^ 31 ≤ x) (hx1 : x < 2 ^ 31) (hy0 : -2 ^ 31 ≤ y)
    (hy1 : y < 2 ^ 31) (h0 : -2 ^ 31 ≤ x - y) (h1 : x - y < 2 ^ 31) (nsw : Bool) (mm : Mem) :
    (sub nsw false (Bits.ofBitVec (BitVec.ofInt 32 x)) (Bits.ofBitVec (BitVec.ofInt 32 y))).run
        mm = .ok (Bits.ofBitVec (BitVec.ofInt 32 (x - y)), mm) := by
  rw [run_sub _ (by simp), ofInt32_sub x y hx0 hx1 hy0 hy1]
  intro _
  rw [BitVec.ssubOverflow, toInt_ofInt32 x hx0 hx1, toInt_ofInt32 y hy0 hy1]
  simp
  omega

/-! ## `ftab` words: the count and the mark (`blocksort.c:747-748`) -/

/-- `ftab[sb] & CLEARMASK` is the count. -/
theorem clear_mark (c : Nat) (hc : c < 2097152) (flag : Bool) :
    BitVec.ofNat 32 (c + if flag then 2097152 else 0) &&& BitVec.ofInt 32 (-2097153) =
      BitVec.ofNat 32 c := by
  have e : BitVec.ofInt 32 (-2097153) = ~~~ (BitVec.twoPow 32 21) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, e, BitVec.getLsbD_not, BitVec.getLsbD_twoPow, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h21 : 21 = i
  · subst h21
    simp [Nat.testBit_lt_two_pow (show c < 2 ^ 21 by omega)]
  · cases flag with
    | false => simp [h21]
    | true =>
      have : (c + 2097152).testBit i = c.testBit i := by
        rw [show c + 2097152 = 2 ^ 21 * 1 + c by omega,
          Nat.testBit_two_pow_mul_add 1 (show c < 2 ^ 21 by omega) i]
        split_ifs with h
        · rfl
        · rw [Nat.testBit_lt_two_pow (show c < 2 ^ i from
            Nat.lt_of_lt_of_le (show c < 2 ^ 21 by omega) (Nat.pow_le_pow_right (by omega)
              (by omega)))]
          rw [show i - 21 = (i - 22) + 1 by omega]
          simp [Nat.testBit_succ]
      simp [h21, this]

/-- `ftab[sb] |= SETMASK` sets the mark. -/
theorem set_mark (c : Nat) (hc : c < 2097152) (flag : Bool) :
    BitVec.ofNat 32 (c + if flag then 2097152 else 0) ||| (2097152 : BitVec 32) =
      BitVec.ofNat 32 (c + 2097152) := by
  have e : (2097152 : BitVec 32) = BitVec.ofNat 32 (2 ^ 21) := rfl
  rw [e, ← BitVec.ofNat_or]
  congr 1
  have h2 : c + 2097152 = 2 ^ 21 ||| c := by
    have := Nat.two_pow_add_eq_or_of_lt (show c < 2 ^ 21 by omega) 1
    rw [Nat.mul_one] at this
    omega
  cases flag with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    rw [h2, Nat.or_comm]
  | true =>
    simp only [↓reduceIte]
    rw [h2, Nat.or_comm, ← Nat.or_assoc, Nat.or_self]

/-! ## What `Holds` after a write -/

section

variable {E : Env} {m : Mem} {A : Args} {O : Objs} {w : ByteArray} {wf : Nat}
  {x : Option (Option (Array Nat))} {q p : Array Nat} {bd sd : Array Bool} {bu : Int} {X : Bytes}

theorem Holds.setP (H : Holds O w A (x, q, p, bd, sd, bu) X) (hp : p.size = w.size) {j : Nat}
    (hj : j < w.size) (v : Nat) :
    Holds O w A (x, q, p.set! j v, bd, sd, bu) { X with P := wr 32 X.P 0 j v } :=
  { H with
    p := words_wr H.p (by show j < p.size; omega)
    p_outside := outside_wr H.p_outside (by omega) (by omega) }

theorem Holds.setC (H : Holds O w A (x, q, p, bd, sd, bu) X) {C : Array Byte}
    (hC : C.size = 1024) : Holds O w A (x, q, p, bd, sd, bu) { X with C := C } :=
  { H with copyStart_size := hC }

theorem Holds.setD (H : Holds O w A (x, q, p, bd, sd, bu) X) {D : Array Byte}
    (hD : D.size = 1024) : Holds O w A (x, q, p, bd, sd, bu) { X with D := D } :=
  { H with copyEnd_size := hD }

theorem ftabWords_size (c : Array Nat) (sd : Array Bool) : (ftabWords c sd).size = 65537 := by
  unfold ftabWords
  exact Array.size_ofFn

theorem ofFn_get! {n : Nat} (f : Fin n → Nat) (k : Nat) (hk : k < n) :
    (Array.ofFn f)[k]! = f ⟨k, hk⟩ := by
  simp [hk]

theorem ftabWords_get (c : Array Nat) (sd : Array Bool) {k : Nat} (hk : k < 65537) :
    (ftabWords c sd)[k]! = c[k]! + if sd[k]! then 2097152 else 0 := by
  unfold ftabWords
  exact ofFn_get! _ k hk

/-- The word `k` of `ftab`. -/
theorem Holds.cellF (H : Holds O w A (x, q, p, bd, sd, bu) X) {k : Nat} (hk : k < 65537) :
    Cell 32 X.F 0 k ((Model.counts w)[k]! + if sd[k]! then 2097152 else 0) := by
  have := H.ftab.2 k (by rw [ftabWords_size]; exact hk)
  rwa [ftabWords_get _ _ hk] at this

theorem Holds.sizeF (H : Holds O w A (x, q, p, bd, sd, bu) X) : 4 * 65537 ≤ X.F.size := by
  have := H.ftab.1
  rw [ftabWords_size] at this
  omega

/-- `ftab[k] |= SETMASK` marks the small bucket `k`. -/
theorem Holds.setF (H : Holds O w A (x, q, p, bd, sd, bu) X) (hsd : sd.size = 65536) {k : Nat}
    (hk : k < 65536) :
    Holds O w A (x, q, p, bd, sd.set! k true, bu)
      { X with F := wr 32 X.F 0 k ((Model.counts w)[k]! + 2097152) } := by
  have hs := H.sizeF
  refine { H with
    ftab := ⟨by rw [ftabWords_size, wr_size]; omega, fun j hj => ?_⟩
    ftab_outside := outside_wr H.ftab_outside (by omega) (by omega) }
  have hj' : j < 65537 := by rwa [ftabWords_size] at hj
  show Cell 32 (wr 32 X.F 0 k _) 0 j _
  rw [ftabWords_get _ _ hj', Bzip2.Proofs.Huffman.Loops.getElem!_set!]
  by_cases hjk : k = j
  · subst hjk
    rw [ite_eq_left (show k = k ∧ k < sd.size from ⟨rfl, by omega⟩), ite_eq_left rfl]
    exact cell_wr_same (by omega)
  · rw [ite_eq_right (show ¬ (k = j ∧ k < sd.size) from fun h => hjk h.1),
      cell_wr_ne (Ne.symm hjk)]
    exact H.cellF hj'

/-- `quadrant[k] = v` (`blocksort.c:999`, `blocksort.c:1001`). -/
theorem Holds.setK (h : Hyps E m A O w wf) (H : Holds O w A (x, q, p, bd, sd, bu) X)
    (hq : q.size = w.size + 34) {k : Nat} (hk : k < w.size + 34) (v : Nat) :
    Holds O w A (x, q.set! k v, p, bd, sd, bu) { X with K := wr 16 X.K A.qo k v } := by
  have h1 := h.quad_after
  refine { H with
    block := words_wr_disjoint H.block (Or.inl (by simp; omega))
    quad := words_wr H.quad (by show k < q.size; omega)
    block_outside := ⟨by simpa using H.block_outside.1, fun j hj1 hj2 => ?_⟩ }
  show (wr 16 X.K A.qo k v)[j]! = _
  unfold wr
  rw [writeBytes_get!_outside _ _ _ _ (by rw [encode_length]; omega)]
  exact H.block_outside.2 j hj1 hj2

/-- `bigDone[k] = True` (`blocksort.c:985`). -/
theorem Holds.setJ (H : Holds O w A (x, q, p, bd, sd, bu) X) {k : Nat} (hk : k < bd.size) :
    Holds O w A (x, q, p, bd.set! k true, sd, bu) { X with J := wr 8 X.J 0 k 1 } := by
  have e : (bd.set! k true).map Bool.toNat = (bd.map Bool.toNat).set! k 1 := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.set!, Array.getElem_map]
      rw [Array.getElem_setIfInBounds (by simpa using h1),
        Array.getElem_setIfInBounds (by simpa using h1)]
      split_ifs <;> simp
  exact { H with
    bigDone := by
      show Words 8 (wr 8 X.J 0 k 1) 0 ((bd.set! k true).map Bool.toNat)
      rw [e]
      exact words_wr H.bigDone (by simpa using hk)
    bigDone_size := by simpa using H.bigDone_size }

/-- The byte `bigDone[k]`. -/
theorem Holds.cellJ (H : Holds O w A (x, q, p, bd, sd, bu) X) (hbd : bd.size = 256) {k : Nat}
    (hk : k < 256) : Cell 8 X.J 0 k (if bd[k]! then 1 else 0) := by
  have hs : k < (bd.map Bool.toNat).size := by simpa [hbd] using hk
  have := H.bigDone.2 k hs
  rw [getElem!_pos _ k hs] at this
  simp only [Array.getElem_map] at this
  rw [getElem!_pos bd k (by omega)]
  cases hb : bd[k] <;> simpa [hb] using this

/-- The byte `block[k]`. -/
theorem Holds.cellK (H : Holds O w A (x, q, p, bd, sd, bu) X) {k : Nat} (hk : k < w.size + 34) :
    Cell 8 X.K 0 k (w.get! (k % w.size)).toNat := by
  have hs : k < (Array.ofFn (n := w.size + 34)
    fun i => (w.get! (i.1 % w.size)).toNat).size := by simpa using hk
  have := H.block.2 k hs
  rw [getElem!_pos _ k hs] at this
  simpa using this

end

end Bzip2.Bridge.Fn.mainSort
