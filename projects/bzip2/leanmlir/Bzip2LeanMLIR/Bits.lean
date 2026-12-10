/-!
# SLLVM memory as bits

An SLLVM memory block is one bit vector (`LiveBlock.bytes : BitVec (8 * length)`). A `load` of `w`
bits at byte offset `o` is `bytes.extractLsb' (8 * o) w`; the patched `store` (patch `0001`) is
`storeBits`. These lemmas say a store changes exactly its own bits.

`oldStoreBits` is upstream's `store` before the patch; the two `example`s are counterexamples to
reading back what was stored.
-/

namespace Bzip2LeanMLIR

/-- The bits of a block after storing `x` at bit offset `off` (patched SLLVM `store`). -/
def storeBits (B : BitVec n) (off : Nat) (x : BitVec w) : BitVec n :=
  (B &&& ~~~((BitVec.allOnes w).zeroExtend n <<< off)) ||| (x.zeroExtend n <<< off)

/-- Upstream's `store` at commit `b8c4a7713`, before patch `0001`. -/
def oldStoreBits (B : BitVec n) (off : Nat) (x : BitVec w) : BitVec n :=
  B ||| (x.zeroExtend n >>> off)

/-- Upstream: storing 5 at byte 4 of a zeroed 8-byte block, then loading byte 4, gives 0. -/
example : (oldStoreBits (0#64) 32 (5#32)).extractLsb' 32 32 = 0#32 := by decide
/-- Upstream: storing 5 then 2 at byte 0, then loading, gives 7. -/
example : ((oldStoreBits (0#64) 0 (5#32)) |> (oldStoreBits · 0 (2#32))).extractLsb' 0 32 = 7#32 := by
  decide
/-- Patched: the same store and load gives 5. -/
example : (storeBits (0#64) 32 (5#32)).extractLsb' 32 32 = 5#32 := by decide

theorem getLsbD_storeBits (B : BitVec n) (off : Nat) (x : BitVec w) (j : Nat) (hj : j < n) :
    (storeBits B off x).getLsbD j =
      if off ≤ j ∧ j < off + w then x.getLsbD (j - off) else B.getLsbD j := by
  simp only [storeBits, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj]
  by_cases h1 : off ≤ j
  · have a1 : ¬ j < off := by omega
    have a2 : j - off < n := by omega
    by_cases h2 : j < off + w
    · have a3 : j - off < w := by omega
      simp [a1, a2, a3, h1, h2]
    · have a3 : ¬ j - off < w := by omega
      have a4 : x.getLsbD (j - off) = false := BitVec.getLsbD_of_ge x _ (by omega)
      simp [a1, a2, a3, a4, h2]
  · have a1 : j < off := by omega
    simp [a1, h1]

/-- A load of the field just stored returns the stored value. -/
theorem extract_storeBits_same (B : BitVec n) (off : Nat) (x : BitVec w) (h : off + w ≤ n) :
    (storeBits B off x).extractLsb' off w = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', getLsbD_storeBits _ _ _ _ (by omega)]
  simp [hi]

/-- A load of a field disjoint from the one stored is unchanged. -/
theorem extract_storeBits_other (B : BitVec n) (off off' : Nat) (x : BitVec w)
    (h : off + w ≤ off' ∨ off' + w' ≤ off) :
    (storeBits B off x).extractLsb' off' w' = B.extractLsb' off' w' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  by_cases hn : off' + i < n
  · rw [getLsbD_storeBits _ _ _ _ hn]
    have : ¬ (off ≤ off' + i ∧ off' + i < off + w) := by omega
    simp [this]
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hn)]

/-- Bits above a store are unchanged. -/
theorem getLsbD_storeBits_of_ge (B : BitVec n) (off : Nat) (x : BitVec w) (j : Nat)
    (h : off + w ≤ j) : (storeBits B off x).getLsbD j = B.getLsbD j := by
  by_cases hn : j < n
  · rw [getLsbD_storeBits _ _ _ _ hn]; simp; omega
  · simp [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt hn)]

end Bzip2LeanMLIR
