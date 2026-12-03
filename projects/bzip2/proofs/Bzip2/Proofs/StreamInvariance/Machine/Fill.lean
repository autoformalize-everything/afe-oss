import Bzip2.Oracle.Stream.Decompress.Machine
import Bzip2.Proofs.Huffman.Bits

/-!
# Stream invariance: `GET_BITS` on the bits of a reader

`getBits` (`GET_BITS`, `decompress.c:43-65`) shifts whole bytes of the window into the `UInt32`
buffer `bsBuff` while fewer than `n` bits are live, then takes the top `n` live bits. This module
says what that does to the bits: `fill_spec` is the loop (the live bits stay the bits of the
input that end at the window position, and only `bsBuff`, `bsLive` and `pos` move), `take_top`
the extraction, and `readBits_val` the reader's `BitReader.readBits` on the same bits (with
`n = 0` allowed, unlike `Bzip2.Proofs.Huffman.Bits.readBits_ok`). `getBits_run` is the monadic
`getBits` as a plain function of the state. With `n ≤ 24` and fewer than 8 bits live before the
loop, at most 31 bits are ever live, so the buffer never overflows.
-/

namespace Bzip2.Proofs.StreamInvariance.Machine.Fill

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Decompress
  Bzip2.Oracle.Stream.Decompress.Machine Bzip2.Proofs.Huffman.Bits

/-- A run of `x >>= f` is the run of `x`, then, if it did not throw, the run of `f`. -/
theorem run_bind {α β : Type} (x : M α) (f : α → M β) (m : State) :
    (x >>= f).run.run m = (match x.run.run m with
      | (.ok a, m1) => (f a).run.run m1
      | (.error e, m1) => (.error e, m1)) := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run m with ⟨_ | _, _⟩ <;> rfl

/-- `modifyGet f` returns the value `f` gives and leaves the state it gives. -/
theorem run_modifyGet {α : Type} (f : State → α × State) (m : State) :
    (modifyGet f : M α).run.run m = (.ok (f m).1, (f m).2) := rfl

/-- `getBits` as a function of the state: the loop `fill`, then the top `n` live bits or, if
fewer are live, `Ret.needInput`. -/
theorem getBits_run (l : Pc) (n : Nat) (m : State) :
    (getBits l n).run.run m =
       if (fill { m with pc := l } n).bsLive ≥ n then
        (.ok (((fill { m with pc := l } n).bsBuff >>>
          ((fill { m with pc := l } n).bsLive - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)),
          { fill { m with pc := l } n with bsLive := (fill { m with pc := l } n).bsLive - n })
       else (.error .needInput, fill { m with pc := l } n) := by
  unfold getBits
  rw [run_bind, run_modifyGet]
  by_cases h : (fill { m with pc := l } n).bsLive ≥ n
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]
    rfl

/-- Shifting a byte into the buffer appends its 8 bits to the low `L` bits, if `L + 8 ≤ 32`. -/
theorem shift_byte (b : UInt32) (byte : UInt8) (L : Nat) (hL : L + 8 ≤ 32) :
    ((b <<< 8) ||| byte.toUInt32).toNat % 2 ^ (L + 8) = (b.toNat % 2 ^ L) * 256 + byte.toNat := by
  have hbyte : byte.toNat < 256 := byte.toNat_lt
  have h1 : (b <<< 8).toNat = (b.toNat % 2 ^ 24) * 256 := by
    rw [UInt32.toNat_shiftLeft]
    show (b.toNat <<< 8) % 2 ^ 32 = _
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 32 = 2 ^ 24 * 2 ^ 8 by norm_num, Nat.mul_mod_mul_right]
  have h2 : ((b <<< 8) ||| byte.toUInt32).toNat = (b.toNat % 2 ^ 24) * 256 + byte.toNat := by
    rw [UInt32.toNat_or, h1, UInt8.toNat_toUInt32]
    have := Nat.shiftLeft_add_eq_or_of_lt (show byte.toNat < 2 ^ 8 by simpa using hbyte)
      (b.toNat % 2 ^ 24)
    rw [Nat.shiftLeft_eq] at this
    exact this.symm
  rw [h2]
  have hP : 0 < 2 ^ L := Nat.two_pow_pos L
  have hY : b.toNat % 2 ^ 24 % 2 ^ L = b.toNat % 2 ^ L :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  have hd := Nat.div_add_mod (b.toNat % 2 ^ 24) (2 ^ L)
  rw [hY] at hd
  have hs : b.toNat % 2 ^ L < 2 ^ L := Nat.mod_lt _ hP
  generalize b.toNat % 2 ^ 24 / 2 ^ L = q at hd
  generalize b.toNat % 2 ^ L = s at hd hs ⊢
  generalize b.toNat % 2 ^ 24 = Y at hd ⊢
  subst hd
  rw [pow_add]
  generalize 2 ^ L = P at hs ⊢
  have e1 : (P * q + s) * 256 + byte.toNat = (P * 2 ^ 8) * q + (s * 256 + byte.toNat) := by ring
  have hlt : s * 256 + byte.toNat < P * 2 ^ 8 := by
    have : (s + 1) * 256 ≤ P * 256 := Nat.mul_le_mul_right _ hs
    simp only [Nat.reducePow]
    omega
  rw [e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The 8 bits of byte `p` spell the byte. -/
theorem valAt_byte8 (data : ByteArray) (p : Nat) :
    valAt data (8 * p) 8 = (data.get! p).toNat := by
  rw [valAt_byte data (8 * p) 8 (by omega)]
  have h1 : 8 * p / 8 = p := by omega
  have h2 : 8 - 8 * p % 8 - 8 = 0 := by omega
  rw [h1, h2, Nat.shiftRight_zero]
  exact Nat.mod_eq_of_lt (data.get! p).toNat_lt

/-- What the loop of `GET_BITS` keeps, reading `data` and needing `n` bits: the window is all of
`data`, fewer than `n + 8` bits are live, and they are the bits of `data` just before the
window position. -/
def FillInv (data : ByteArray) (n : Nat) (m : State) : Prop :=
  m.inp = data ∧ m.inEnd = data.size ∧ m.pos ≤ data.size ∧ m.bsLive < n + 8 ∧
    m.bsLive ≤ 8 * m.pos ∧
    m.bsBuff.toNat % 2 ^ m.bsLive = valAt data (8 * m.pos - m.bsLive) m.bsLive

/-- The loop of `GET_BITS`: it keeps `FillInv`, moves only `bsBuff`, `bsLive` and `pos`, does not
move the bit position `8 * pos - bsLive`, and stops with `n` bits live or the window used up. -/
theorem fill_spec (data : ByteArray) (n : Nat) (hn : n ≤ 24) (m : State) :
    FillInv data n m → FillInv data n (fill m n) ∧
    fill m n =
      { m with bsBuff := (fill m n).bsBuff, bsLive := (fill m n).bsLive, pos := (fill m n).pos } ∧
    8 * (fill m n).pos - (fill m n).bsLive = 8 * m.pos - m.bsLive ∧
    (n ≤ (fill m n).bsLive ∨ (fill m n).pos = data.size) := by
  induction m using fill.induct n with
  | case1 m hstop =>
    intro h
    have e : fill m n = m := by rw [fill]; simp only [hstop, ↓reduceIte]
    rw [e]
    obtain ⟨-, he, hp, -⟩ := id h
    refine ⟨h, rfl, rfl, ?_⟩
    omega
  | case2 m hgo byte ih =>
    intro h
    rw [fill]
    simp only [hgo, ↓reduceIte]
    obtain ⟨hi, he, hp, hl, hl8, hb⟩ := h
    have hlt : m.bsLive < n := by omega
    have hpos : m.pos < data.size := by omega
    have hb' : ((m.bsBuff <<< 8) ||| byte).toNat % 2 ^ (m.bsLive + 8) =
        valAt data (8 * (m.pos + 1) - (m.bsLive + 8)) (m.bsLive + 8) := by
      rw [shift_byte _ _ _ (by omega), hb]
      have e : 8 * (m.pos + 1) - (m.bsLive + 8) = 8 * m.pos - m.bsLive := by omega
      rw [e, valAt_add, show 8 * m.pos - m.bsLive + m.bsLive = 8 * m.pos by omega, valAt_byte8,
        hi]
      simp
    obtain ⟨h1, h2, h3, h4⟩ :=
      ih ⟨hi, he, by simp only; omega, by simp only; omega, by simp only; omega, hb'⟩
    refine ⟨h1, ?_, ?_, h4⟩
    · rw [h2]
    · rw [h3]; simp only; omega

/-- `readBits` takes the `n ≤ 32` bits from the reader's position, when there are that many. -/
theorem readBits_val (r : BitReader) (n : Nat) (hn : n ≤ 32)
    (hrem : r.pos + n ≤ r.data.size * 8) :
    ∃ v : UInt32, r.readBits n = .ok (v, { r with pos := r.pos + n }) ∧
      v.toNat = valAt r.data r.pos n := by
  have hr : n ≤ r.remaining := by rw [BitReader.remaining]; omega
  rw [readBits_eq_loop r n (by omega) (Nat.not_lt.mpr hr)]
  obtain ⟨h1, h2⟩ := readBitsBody_spec r.data n hn ((0, r.pos, n) : UInt64 × Nat × Nat)
    ⟨Nat.le_refl n, by simpa using hrem, by simp⟩
  have h0 : (0 : UInt64).toNat = 0 := rfl
  simp only [h0, Nat.zero_mul, Nat.zero_add] at h2
  have hlt : valAt r.data r.pos n < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (valAt_lt r.data r.pos n) (Nat.pow_le_pow_right (by omega) hn)
  refine ⟨(forIn Lean.Loop.mk ((0, r.pos, n) : UInt64 × Nat × Nat)
    (readBitsBody r.data)).1.toUInt32, ?_, ?_⟩
  · dsimp only
    rw [h1]
  · rw [UInt64.toNat_toUInt32, h2, Nat.mod_eq_of_lt (by simpa using hlt)]

/-- The value `GET_BITS` takes: the top `n` of the `L` live bits. -/
theorem take_top (b : UInt32) (L n : Nat) (hL : L < 32) (hn : n ≤ 24) (hnL : n ≤ L) :
    ((b >>> (L - n).toUInt32) &&& ((1 <<< n.toUInt32) - 1)).toNat =
      b.toNat % 2 ^ L / 2 ^ (L - n) := by
  have h32 : ∀ k, k < 32 → k.toUInt32.toNat = k := fun k hk => by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hp : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : (1 <<< n.toUInt32 : UInt32).toNat = 2 ^ n := by
    rw [UInt32.toNat_shiftLeft, h32 n (by omega), Nat.mod_eq_of_lt (by omega : n < 32)]
    show (1 <<< n) % 2 ^ 32 = 2 ^ n
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp
  have h2 : ((1 <<< n.toUInt32) - 1 : UInt32).toNat = 2 ^ n - 1 := by
    have hle : (1 : UInt32) ≤ (1 <<< n.toUInt32) := by
      rw [UInt32.le_iff_toNat_le, h1]
      exact Nat.two_pow_pos n
    rw [UInt32.toNat_sub_of_le _ _ hle, h1]; rfl
  rw [UInt32.toNat_and, h2, UInt32.toNat_shiftRight, h32 _ (by omega),
    Nat.mod_eq_of_lt (by omega : L - n < 32), Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add,
    show L - n + n = L by omega]

end Bzip2.Proofs.StreamInvariance.Machine.Fill
