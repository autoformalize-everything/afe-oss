import Bzip2.Bridge.Proofs.Stack

/-!
# Stream and state memory for decompressor initialization

The stream and new state may be at nonzero offsets, including in a common arena object.
Field writes preserve every other byte and the metadata of both regions.
-/

namespace Bzip2.Bridge.Fn.BZ2_bzDecompressInit

open Bzip2.Bridge
open Bzip2.Bridge.StackNeutral (writeBytes_size)

/-- An address within a memory object. -/
structure Address where
  block : Nat
  offset : Nat

/-- The pointer at an address. -/
def Address.ptr (a : Address) : Ptr := .mem a.block a.offset

/-- A live, writable 8-aligned region with room for `n` bytes. -/
def Region (m : Mem) (a : Address) (n : Nat) : Prop :=
  a.offset % 8 = 0 ∧
    ∃ obj, m[a.block]? = some obj ∧ obj.live = true ∧ obj.writable = true ∧
      a.offset + n ≤ obj.bytes.size

/-- The decoded pointer at a field offset. -/
def readPtr (m : Mem) (a : Address) (field : Nat) : Option Ptr :=
  m[a.block]?.bind fun obj => decodePtr (readBytes obj.bytes (a.offset + field) 8)

/-- The exact memory update for a field store. -/
def write (m : Mem) (a : Address) (field : Nat) (bytes : List Byte) : Mem :=
  m.modify a.block fun obj => { obj with bytes := writeBytes obj.bytes (a.offset + field) bytes }

theorem Region.usable {m a n} (h : Region m a n) : Usable m a.ptr := by
  obtain ⟨_, obj, ho, hl, _, _⟩ := h
  exact usable_mem ho hl

theorem Region.after_write {m a n} (h : Region m a n) (dst : Address) (field : Nat)
    (bytes : List Byte) : Region (write m dst field bytes) a n := by
  obtain ⟨halign, obj, ho, hl, hw, hsize⟩ := h
  refine ⟨halign, ?_⟩
  by_cases hb : dst.block = a.block
  · let updated := { obj with bytes := writeBytes obj.bytes (dst.offset + field) bytes }
    refine ⟨updated, ?_, hl, hw, ?_⟩
    · simp [updated, write, Array.getElem?_modify, hb, ho]
    · simpa [updated, writeBytes_size] using hsize
  · exact ⟨obj, by simp [write, Array.getElem?_modify, hb, ho], hl, hw, hsize⟩

theorem usable_write {m p} (h : Usable m p) (a : Address) (i : Nat) (bs : List Byte) :
    Usable (write m a i bs) p := by
  cases p with
  | mem b off =>
    obtain ⟨obj, ho, hl⟩ := h
    by_cases hb : a.block = b
    · exact ⟨{ obj with bytes := writeBytes obj.bytes (a.offset + i) bs },
        by simp [write, Array.getElem?_modify, hb, ho], hl⟩
    · exact ⟨obj, by simp [write, Array.getElem?_modify, hb, ho], hl⟩
  | null | fn => trivial
  | noprov | invalid => exact h

theorem stackRoom_write {E m} (h : StackRoom E m 0) (a : Address) (i : Nat) (bs : List Byte) :
    StackRoom E (write m a i bs) 0 := by
  apply h.of_same
  refine ⟨by simp [write], fun b => ?_⟩
  exact Mem.stackSize_modify m a.block
    (fun obj => { obj with bytes := writeBytes obj.bytes (a.offset + i) bs })
    (fun obj => ⟨rfl, rfl, writeBytes_size _ _ _⟩) b

private theorem run_gep_field_nat {m a n} (h : Region m a n) {i : Nat} (hi : i ≤ n) :
    (gep a.ptr [i]).run m = .ok (.mem a.block (a.offset + (i : Int)), m) := by
  obtain ⟨_, obj, ho, hl, _, hs⟩ := h
  apply run_gep ho hl
  simp [inbounds]
  omega

theorem run_gep_base {m a n} (h : Region m a n) :
    (gep a.ptr []).run m = .ok (a.ptr, m) := by
  obtain ⟨_, obj, ho, hl, _, hs⟩ := h
  simpa [Address.ptr] using
    (run_gep (o := (a.offset : Int)) (ds := []) ho hl (by simp [inbounds]; omega))

private theorem run_load_field_nat {m a n} (h : Region m a n) {i : Nat} (hi : i + 8 ≤ n)
    (ha : i % 8 = 0) {p : Ptr} (hp : readPtr m a i = some p) :
    (loadPtr (.mem a.block (a.offset + (i : Int))) 8).run m = .ok (p, m) := by
  obtain ⟨halign, obj, ho, hl, _, hs⟩ := h
  apply run_loadPtr ho hl (by omega) (by omega) (by omega)
  rw [← Int.natCast_add, Int.toNat_natCast]
  simpa [readPtr, ho] using hp

theorem run_store_field {m a n} (h : Region m a n) {i align : Nat} {bytes : List Byte}
    (hi : i + bytes.length ≤ n) (ha : (a.offset + i) % align = 0) :
    (storeBytes bytes (.mem a.block (a.offset + (i : Int))) align).run m =
      .ok ((), write m a i bytes) := by
  obtain ⟨_, obj, ho, hl, hw, hs⟩ := h
  rw [run_storeBytes ho hl hw (by omega) (by omega) (by exact_mod_cast ha)]
  congr 2
  simp only [write, ← Int.natCast_add, Int.toNat_natCast]
  apply Array.ext
  · simp
  · intro j hj hj'
    simp only [Array.getElem_modify, Array.set!, Array.getElem_setIfInBounds (by simpa using hj)]
    split
    · next he =>
        subst j
        have hobj : m[a.block]'(by simpa using hj) = obj := by
          simpa [Array.getElem?_eq_getElem (by simpa using hj : a.block < m.size)] using ho
        rw [hobj]
    · rfl

private theorem run_store_ptr_field_nat {m a n} (h : Region m a n) {i : Nat}
    (hi : i + 8 ≤ n) (ha : i % 8 = 0) (p : Ptr) :
    (storePtr p (.mem a.block (a.offset + (i : Int))) 8).run m =
      .ok ((), write m a i (encodePtr p)) :=
  run_store_field h (by simpa [encodePtr] using hi) (by have := h.1; omega)

private theorem run_store_int_field_nat {m a n} (h : Region m a n) {i : Nat} {w align : Nat}
    (hi : i + w / 8 ≤ n) (ha : (a.offset + i) % align = 0) (v : BitVec w) :
    (store (Bits.ofBitVec v) (.mem a.block (a.offset + (i : Int))) align).run m =
      .ok ((), write m a i (encode w v)) := by
  simpa only [store, bytes_ofBitVec] using run_store_field h (by simpa [encode] using hi) ha

theorem run_gep_field {m a n} (h : Region m a n) {i : Int}
    (hi : 0 ≤ i ∧ i.toNat ≤ n) :
    (gep a.ptr [i]).run m = .ok (.mem a.block (a.offset + i), m) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  exact run_gep_field_nat h hi.2

theorem run_load_field {m a n} (h : Region m a n) {i : Int}
    (hi : 0 ≤ i ∧ i.toNat + 8 ≤ n) (ha : i.toNat % 8 = 0) {p : Ptr}
    (hp : readPtr m a i.toNat = some p) :
    (loadPtr (.mem a.block (a.offset + i)) 8).run m = .ok (p, m) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  exact run_load_field_nat h hi.2 ha hp

theorem run_store_ptr_field {m a n} (h : Region m a n) {i : Int}
    (hi : 0 ≤ i ∧ i.toNat + 8 ≤ n) (ha : i.toNat % 8 = 0) (p : Ptr) :
    (storePtr p (.mem a.block (a.offset + i)) 8).run m =
      .ok ((), write m a i.toNat (encodePtr p)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  exact run_store_ptr_field_nat h hi.2 ha p

theorem run_store_int_field {m a n} (h : Region m a n) {i : Int} {w align : Nat}
    (hi : 0 ≤ i ∧ i.toNat + w / 8 ≤ n) (ha : (a.offset + i.toNat) % align = 0)
    (v : BitVec w) :
    (store (Bits.ofBitVec v) (.mem a.block (a.offset + i)) align).run m =
      .ok ((), write m a i.toNat (encode w v)) := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  exact run_store_int_field_nat h hi.2 ha v

private theorem writeBytes_byte (bs : List Byte) (a : Array Byte) (i j : Nat) (hj : j < a.size) :
    (writeBytes a i bs)[j]! =
      if i ≤ j ∧ j < i + bs.length then bs[j - i]! else a[j]! := by
  induction bs generalizing a i with
  | nil => simp [writeBytes]
  | cons b bs ih =>
    simp only [writeBytes]
    rw [ih _ _ (by simpa using hj), get!_set! _ _ _ _ hj]
    simp only [List.length_cons]
    by_cases h1 : i + 1 ≤ j ∧ j < i + 1 + bs.length
    · rw [ite_pos h1, ite_pos (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, j - i = d + 1 := ⟨j - i - 1, by omega⟩
      rw [hd, List.getElem!_cons_succ, show j - (i + 1) = d by omega]
    · rw [ite_neg h1]
      by_cases h2 : i = j
      · subst h2; simp
      · rw [ite_neg h2, ite_neg (by omega)]

private theorem readBytes_other (a : Array Byte) (i j n : Nat) (bs : List Byte)
    (h : j + n ≤ a.size) (hd : i + bs.length ≤ j ∨ j + n ≤ i) :
    readBytes (writeBytes a i bs) j n = readBytes a j n := by
  apply List.ext_getElem
  · rw [readBytes_length _ _ _ (by simpa [writeBytes_size] using h), readBytes_length _ _ _ h]
  · intro k h1 h2
    have hk : k < n := by simpa [readBytes_length _ _ _ h] using h2
    have hsize : j + k < a.size := by omega
    simp only [readBytes, Array.getElem_toList, Array.getElem_extract]
    rw [← getElem!_pos _ _ (by simpa [writeBytes_size] using hsize),
      writeBytes_byte _ _ _ _ hsize, ite_neg (by omega), getElem!_pos]

private theorem readBytes_same (a : Array Byte) (i : Nat) (bs : List Byte)
    (h : i + bs.length ≤ a.size) : readBytes (writeBytes a i bs) i bs.length = bs := by
  apply List.ext_getElem
  · exact readBytes_length _ _ _ (by simpa [writeBytes_size] using h)
  · intro k _ hk
    have hsize : i + k < a.size := by omega
    simp only [readBytes, Array.getElem_toList, Array.getElem_extract]
    rw [← getElem!_pos _ _ (by simpa [writeBytes_size] using hsize),
      writeBytes_byte _ _ _ _ hsize, ite_pos (by omega)]
    rw [Nat.add_sub_cancel_left, getElem!_pos bs k hk]

theorem readPtr_write_other {m a n} (h : Region m a n) {i j : Nat} {bytes : List Byte}
    (hi : i + 8 ≤ n) (hd : j + bytes.length ≤ i ∨ i + 8 ≤ j) :
    readPtr (write m a j bytes) a i = readPtr m a i := by
  obtain ⟨_, obj, ho, _, _, hs⟩ := h
  have hr := readBytes_other obj.bytes (a.offset + j) (a.offset + i) 8 bytes
    (by omega) (by omega)
  simp [readPtr, write, Array.getElem?_modify, ho, hr]

private theorem decodePtr_encode (p : Ptr) : decodePtr (encodePtr p) = some p := by
  simp [encodePtr, decodePtr, List.range_succ]

private theorem readPtr_write_same {m a n} (h : Region m a n) {i : Nat}
    (hi : i + 8 ≤ n) {bytes : List Byte} (hlen : bytes.length = 8) :
    readPtr (write m a i bytes) a i = decodePtr bytes := by
  obtain ⟨_, obj, ho, _, _, hs⟩ := h
  have hr := readBytes_same obj.bytes (a.offset + i) bytes (by omega)
  rw [hlen] at hr
  rw [readPtr, write, Array.getElem?_modify, ite_pos rfl, ho]
  change decodePtr (readBytes (writeBytes obj.bytes (a.offset + i) bytes)
    (a.offset + i) 8) = decodePtr bytes
  rw [hr]

theorem readPtr_write_ptr {m a n} (h : Region m a n) {i : Nat} (hi : i + 8 ≤ n) (p : Ptr) :
    readPtr (write m a i (encodePtr p)) a i = some p :=
  (readPtr_write_same h hi (by simp [encodePtr])).trans (decodePtr_encode p)

end Bzip2.Bridge.Fn.BZ2_bzDecompressInit
