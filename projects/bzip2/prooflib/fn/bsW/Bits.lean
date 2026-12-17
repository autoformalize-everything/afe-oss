module

public import fn.bsW.Model

/-!
# What `bsW` does to the bits of the C bit writer

`bsW_cBits`: when the bit writer is well formed (`bsBuffOk`: `bsLive ≤ 32`, the bits of `bsBuff`
below the live ones zero), `bsLive % 8 + n ≤ 32` and `v < 2 ^ n`, the state `bsW` leaves (that of
`Machine.bsW_model`: `live / 8` bytes moved to `zbits`, `bsBuff` shifted by as many bytes and `v`
or-ed in, `bsLive = live % 8 + n`) holds the bits it held before followed by the low `n` bits of
`v`, most significant first, and is well formed again (`bsW_bsBuffOk`). Nothing here is about
the machine: these are facts about numbers and lists, used by `Writer.lean`.

The proofs go bit by bit: `written n x = written n y` when `x` and `y` agree on their low `n`
bits (`written_congr`), and `written (a + b) x` splits into the high `a` and the low `b` bits
(`written_add`, as `Bzip2.Proofs.Compress.Writer.written_add`,
`proofs/Bzip2/Proofs/Compress/Writer.lean:59`).
-/

public section

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

/-! ## `written` -/

theorem written_length (n x : Nat) : (written n x).length = n := by
  simp [written]

theorem written_congr {n x y : Nat} (h : ∀ j, j < n → x.testBit j = y.testBit j) :
    written n x = written n y := by
  unfold written
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.1 (List.mem_reverse.1 hj))

/-- The low `a + b` bits of `x`: first the `a` bits above its low `b` (those of `x / 2 ^ b`),
then its low `b` bits. -/
theorem written_add (a b x : Nat) : written (a + b) x = written a (x / 2 ^ b) ++ written b x := by
  unfold written
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append,
    ← List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, Nat.testBit_div_two_pow, Nat.add_comm]

/-- Only the low `n` bits of `x` are written. -/
theorem written_mod (n x : Nat) : written n (x % 2 ^ n) = written n x :=
  written_congr fun j hj => by simp [Nat.testBit_mod_two_pow, hj]

/-! ## The bytes of `zbits` -/

@[simp] theorem zBits_nil : zBits [] = [] := rfl

theorem zBits_append (Z W : List (BitVec 8)) : zBits (Z ++ W) = zBits Z ++ zBits W := by
  simp [zBits, List.flatMap_append]

theorem zBits_singleton (b : BitVec 8) : zBits [b] = written 8 b.toNat := by
  simp [zBits]

theorem needwBytes_length (b : BitVec 32) (k : Nat) : (needwBytes b k).length = k := by
  simp [needwBytes]

@[simp] theorem needwBytes_zero (b : BitVec 32) : needwBytes b 0 = [] := rfl

theorem needwBytes_succ (b : BitVec 32) (k : Nat) :
    needwBytes b (k + 1) = needwBytes b k ++ [((b <<< (8 * k)) >>> 24).setWidth 8] := by
  simp [needwBytes, List.range_succ]

/-- The `k ≤ 4` bytes `bsNEEDW` moves out of `bsBuff` are its top `8 k` bits. -/
theorem zBits_needwBytes (b : BitVec 32) :
    ∀ k, k ≤ 4 → zBits (needwBytes b k) = written (8 * k) (b.toNat / 2 ^ (32 - 8 * k)) := by
  intro k
  induction k with
  | zero => intro _; simp [written]
  | succ k ih =>
    intro hk
    rw [needwBytes_succ, zBits_append, ih (by omega), show 8 * (k + 1) = 8 * k + 8 by omega,
      written_add, zBits_singleton]
    congr 1
    · congr 1
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      congr 2
      omega
    · apply written_congr
      intro j hj
      rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
      have h1 : j < 8 := hj
      have h2 : 24 + j < 32 := by omega
      have h3 : ¬ (24 + j < 8 * k) := by omega
      have h4 : 24 + j - 8 * k = j + (32 - (8 * k + 8)) := by omega
      simp [h1, h2, h3, h4]

/-! ## `bsW` -/

/-- The invariant bit by bit: the bits of `bsBuff` below the live ones are zero. -/
theorem bsBuffOk_bit {buff : BitVec 32} {live : Nat} (h : bsBuffOk buff live) (p : Nat)
    (hp : p < 32 - live) : buff.getLsbD p = false := by
  have h2 := congrArg (fun x => x.testBit p) h.2
  simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit, hp, decide_true, Bool.true_and,
    BitVec.testBit_toNat] at h2
  exact h2

/-- The bits of the new `bsBuff`: those of `bsBuff` shifted by `8 k`, and `v` shifted to sit
just below the `r` bits that stay live. -/
theorem newBuff_bit (buff v : BitVec 32) (k r n p : Nat) (hrn : 1 ≤ r + n) (hp : p < 32) :
    ((buff <<< (8 * k)) ||| (v <<< ((32 - (r + n)) % 32))).getLsbD p =
      ((decide (8 * k ≤ p) && buff.getLsbD (p - 8 * k)) ||
        (decide (32 - (r + n) ≤ p) && v.getLsbD (p - (32 - (r + n))))) := by
  have hs : (32 - (r + n)) % 32 = 32 - (r + n) := by omega
  rw [hs]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h1 : p < 8 * k <;> by_cases h2 : p < 32 - (r + n) <;>
    simp [h1, h2, hp, Nat.not_lt.1, Nat.le_of_lt] <;> omega

/-- `bsW_cBits` with `live = 8 k + r`, `r < 8`. -/
theorem bsW_cBits_kr (Z : List (BitVec 8)) (buff v : BitVec 32) (k r n : Nat)
    (hr : r < 8) (hok : bsBuffOk buff (8 * k + r)) (hn : r + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    cBits (Z ++ needwBytes buff k)
        ((buff <<< (8 * k)) ||| (v <<< ((32 - (r + n)) % 32))) (r + n) =
      cBits Z buff (8 * k + r) ++ written n v.toNat := by
  have hlive := hok.1
  have hv' : ∀ j, n ≤ j → v.getLsbD j = false := by
    intro j hj
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hj))
  unfold cBits
  rw [zBits_append, zBits_needwBytes buff k (by omega), written_add r n, written_add (8 * k) r]
  simp only [List.append_assoc]
  congr 2
  · congr 1
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 2
    omega
  · congr 1
    · -- the `r` bits that stay live
      apply written_congr
      intro j hj
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        BitVec.testBit_toNat, BitVec.testBit_toNat,
        newBuff_bit buff v k r n _ (by omega) (by omega)]
      have e1 : j + n + (32 - (r + n)) - 8 * k = j + (32 - (8 * k + r)) := by omega
      have e2 : j + n + (32 - (r + n)) - (32 - (r + n)) = j + n := by omega
      rw [e1, e2, hv' (j + n) (by omega)]
      have e3 : 8 * k ≤ j + n + (32 - (r + n)) := by omega
      simp [e3]
    · -- the `n` bits of `v`
      apply written_congr
      intro j hj
      rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat,
        newBuff_bit buff v k r n _ (by omega) (by omega)]
      have e2 : j + (32 - (r + n)) - (32 - (r + n)) = j := by omega
      rw [e2]
      by_cases h8 : 8 * k ≤ j + (32 - (r + n))
      · rw [bsBuffOk_bit hok _ (by omega)]
        simp
      · simp [h8]

/-- **What `bsW` does to the bits** (`compress.c:58-77`): with the writer well formed, the
`live % 8` bits `bsNEEDW` leaves and the `n` new ones fitting in 32, and `v < 2 ^ n`, the state it
leaves holds the bits of the state before, then the low `n` bits of `v`, most significant
first. -/
theorem bsW_cBits (Z : List (BitVec 8)) (buff v : BitVec 32) (live n : Nat)
    (hok : bsBuffOk buff live) (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    cBits (Z ++ needwBytes buff (live / 8))
        ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32))) (live % 8 + n) =
      cBits Z buff live ++ written n v.toNat := by
  have h := bsW_cBits_kr Z buff v (live / 8) (live % 8) n (Nat.mod_lt _ (by omega))
    (by rw [Nat.div_add_mod]; exact hok) hn hv
  rwa [Nat.div_add_mod] at h

/-- `bsW` leaves the writer well formed (`live % 8 + n ≤ 32`, `v < 2 ^ n`). -/
theorem bsW_bsBuffOk (buff v : BitVec 32) (live n : Nat) (hok : bsBuffOk buff live)
    (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    bsBuffOk ((buff <<< (8 * (live / 8))) ||| (v <<< ((32 - (live % 8 + n)) % 32)))
      (live % 8 + n) := by
  have hlive := hok.1
  refine ⟨by omega, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro p
  simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit, Bool.and_eq_false_imp, decide_eq_true_eq]
  intro hp
  rw [BitVec.testBit_toNat]
  by_cases h0 : live % 8 + n = 0
  · have hn0 : n = 0 := by omega
    have hv0 : v = 0#32 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      rw [hn0] at hv
      omega
    rw [hv0, h0]
    simp only [BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.getLsbD_shiftLeft]
    by_cases h1 : p < 8 * (live / 8)
    · simp [h1]
    · rw [bsBuffOk_bit hok _ (by omega)]
      simp
  · rw [newBuff_bit buff v (live / 8) (live % 8) n p (by omega) (by omega)]
    have h2 : ¬ (32 - (live % 8 + n) ≤ p) := by omega
    by_cases h1 : 8 * (live / 8) ≤ p
    · rw [bsBuffOk_bit hok _ (by omega)]
      simp [h2]
    · simp [h1, h2]

end Bzip2ProofLib.Fn.bsW
