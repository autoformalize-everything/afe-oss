import Bzip2.Bridge.Proofs.Ops

/-!
# Byte writes, pointwise

Generic facts about `writeBytes` and `readBytes` that the proof of `makeMaps_e` uses: a write
keeps the size of the array, and a byte of the result is the written one inside the written range
and the old one outside it. They belong in the shared library (`Bzip2/Bridge/Proofs/Ops.lean`).
They are `fn/makeMaps_d/Mem.lean`'s, which this function may not import (it is not a callee).
-/

namespace Bzip2.Bridge.Fn.makeMaps_e

open Bzip2.Bridge

theorem writeBytes_size : ∀ (bs : List Byte) (a : Array Byte) (o : Nat),
    (writeBytes a o bs).size = a.size
  | [], _, _ => rfl
  | b :: bs, a, o => by
    rw [writeBytes, writeBytes_size bs]
    simp

/-- A byte of `writeBytes a o bs`: `bs`'s inside `[o, o + bs.length)`, `a`'s outside. -/
theorem writeBytes_get : ∀ (bs : List Byte) (a : Array Byte) (o p : Nat), p < a.size →
    (writeBytes a o bs)[p]! = if o ≤ p ∧ p < o + bs.length then bs.getD (p - o) default else a[p]!
  | [], a, o, p, _ => by simp [writeBytes]
  | b :: bs, a, o, p, hp => by
    rw [writeBytes, writeBytes_get bs _ (o + 1) p (by simpa using hp), get!_set! _ _ _ _ hp]
    by_cases h1 : o = p
    · subst h1
      simp
    · by_cases h2 : o + 1 ≤ p ∧ p < o + 1 + bs.length
      · rw [ite_pos h2, ite_pos (by simp; omega)]
        obtain ⟨k, rfl⟩ : ∃ k, p = o + 1 + k := ⟨p - (o + 1), by omega⟩
        rw [show o + 1 + k - o = k + 1 by omega, show o + 1 + k - (o + 1) = k by omega]
        simp
      · rw [ite_neg h2, ite_neg h1, ite_neg (by simp; omega)]

/-- The four bytes of a 32-bit value, little-endian, decode to it. -/
theorem decode_encode32 (v : BitVec 32) :
    decode 32 [.val (v.extractLsb' 0 8), .val (v.extractLsb' 8 8), .val (v.extractLsb' 16 8),
      .val (v.extractLsb' 24 8)] = some v := by
  simp only [decode, decodeNat, Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

end Bzip2.Bridge.Fn.makeMaps_e
