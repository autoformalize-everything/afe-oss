import Bzip2.Proofs.Compress.Writer

/-!
# `bsW`: the C's bit writer as the Oracle's `BitWriter`

The C keeps the bits it has written in `zbits[0..numZ)` and in the top `bsLive` bits of
`bsBuff` (`bzlib_private.h:219`, `232`, `241-242`). `bsW` (`compress.c:71-78`) first moves the
whole bytes of `bsBuff` to `zbits` (`bsNEEDW`, `compress.c:58-67`), then or-s `v` in just below
the live bits (`compress.c:76`) and counts them (`compress.c:77`). The Oracle's `BitWriter`
(`oracle/Bzip2/Oracle/BitIO.lean:83-90`) keeps whole bytes in `buf` and at most 7 pending bits
in `acc`, and `writeBits` (`BitIO.lean:109-114`) or-s the value in first and then pushes the
whole bytes out (its private `flush`, `BitIO.lean:101-106`). `trial/oracle-map.tsv` gives the
abstraction between the two: the bits `zbits[0..numZ)` followed by the top `bsLive` bits of
`bsBuff`.

* `writer Z buff live` is the Oracle's writer that the C's state holds, with `Z` the bytes
  `zbits[0..numZ)`, `buff` the bits of `bsBuff` and `live` the value of `bsLive`: `buf` is `Z`
  followed by the `live / 8` whole bytes at the top of `bsBuff`, in the order `bsNEEDW` moves
  them (`topBytes`), and `acc` holds the `live % 8` bits below those (`nbits = live % 8`).
* `cbits Z buff live` is the list of bits the C's state holds, in the Spec's bit order
  (`Bzip2.Spec.Format.bits`: each byte most significant bit first), then the top `live` bits of
  `bsBuff`. For `live ≤ 32` it is the Oracle's `view` of `writer Z buff live` (`view_writer`).
* `writer_bsW`: the state `bsW` leaves is `writeBits n v` of the state it starts from, when
  `live ≤ 32`, the bits of `bsBuff` below the live ones are zero, `live % 8 + n ≤ 32` and
  `v < 2 ^ n`. It compares `view`s: the loop moves bytes without changing the bits
  (`cbits_loop`), `compress.c:76-77` append the `n` bits of `v` (`cbits_or`), the project's
  `Bzip2.Proofs.Compress.Writer.writeBits_spec` says that the Oracle's `writeBits` appends the
  same bits to its `view`, and a well-formed writer is determined by its `view` (`view_inj`).

Nothing here is about the lifted code: it is the abstraction `trial/oracle-map.tsv` gives, and
facts about the Oracle's writer and the Spec's bit order. The leanmlir track proves the same
facts for its `bsW` (`leanmlir/fn/bsW/Writer.lean`, which this track cannot import); this file
follows it, with `topByte` written as the lifted code computes the byte (`lshr` by 24, then
`trunc` to 8 bits). The results record names the move to a shared module as a follow-up.
-/

namespace Bzip2.Bridge.Fn.bsW

open Bzip2.Oracle.BitIO Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Huffman.Tables

/-- `(UChar)(bsBuff >> 24)`, the top byte of `bsBuff` (`compress.c:62`), as the lifted code
computes it: `lshr` by 24, then `trunc` to 8 bits. -/
def topByte (buff : BitVec 32) : UInt8 := UInt8.ofBitVec ((buff >>> 24).setWidth 8)

/-- The first `k` bytes `bsNEEDW` moves from `bsBuff` to `zbits` (`compress.c:60-66`): the top
byte, then `bsBuff <<= 8`, `k` times. -/
def topBytes (buff : BitVec 32) : Nat → List UInt8
  | 0 => []
  | k + 1 => topByte buff :: topBytes (buff <<< (8 : Nat)) k

/-- The Oracle's `BitWriter` that the C's state holds: `zbits[0..numZ)` (`Z`), then the top
`live` (`bsLive`) bits of `buff` (`bsBuff`), of which the `live / 8` whole bytes end `buf`, in
the order `bsNEEDW` moves them, and the `live % 8` bits after those are `acc`. -/
def writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) : BitWriter where
  buf := ⟨(Z ++ topBytes buff (live / 8)).toArray⟩
  acc := UInt64.ofNat (buff.toNat / 2 ^ (32 - live) % 2 ^ (live % 8))
  nbits := live % 8

/-- The bits the C's state holds, in writing order: the bytes `zbits[0..numZ)`, each most
significant bit first (the Spec's `Bzip2.Spec.Format.bits`), then the top `live` bits of `buff`,
most significant first. -/
def cbits (Z : List UInt8) (buff : BitVec 32) (live : Nat) : List Bool :=
  Bzip2.Spec.Format.bits Z ++ written live (buff.toNat / 2 ^ (32 - live))

/-! ### Bits of numbers and of `BitVec 32`s -/

theorem written_congr {n x y : Nat} (h : ∀ i < n, x.testBit i = y.testBit i) :
    written n x = written n y := by
  unfold written
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.1 (List.mem_reverse.1 hk))

theorem length_written (n x : Nat) : (written n x).length = n := by
  simp [written]

theorem testBit_of_written {n x y : Nat} (h : written n x = written n y) :
    ∀ i < n, x.testBit i = y.testBit i := by
  intro i hi
  unfold written at h
  exact List.map_inj_left.1 h i (List.mem_reverse.2 (List.mem_range.2 hi))

/-- Two numbers below `2 ^ n` with the same `n` bits are equal. -/
theorem written_inj {n x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : written n x = written n y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact testBit_of_written h i hi
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem testBit_div (b : BitVec 32) (a i : Nat) :
    (b.toNat / 2 ^ a).testBit i = b.getLsbD (i + a) := by
  rw [Nat.testBit_div_two_pow, BitVec.testBit_toNat]

theorem byteBits_eq (b : UInt8) : Bzip2.Spec.Format.byteBits b = written 8 b.toNat := rfl

theorem bits_cons (b : UInt8) (l : List UInt8) :
    Bzip2.Spec.Format.bits (b :: l) =
      Bzip2.Spec.Format.byteBits b ++ Bzip2.Spec.Format.bits l := by
  simp [Bzip2.Spec.Format.bits]

theorem bits_append (l l' : List UInt8) :
    Bzip2.Spec.Format.bits (l ++ l') =
      Bzip2.Spec.Format.bits l ++ Bzip2.Spec.Format.bits l' := by
  simp [Bzip2.Spec.Format.bits]

theorem length_bits (l : List UInt8) : (Bzip2.Spec.Format.bits l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [bits_cons, List.length_append, ih, byteBits_eq, length_written, List.length_cons]
    omega

/-- The Spec's bits of a byte list determine it. -/
theorem bits_inj : ∀ (l l' : List UInt8),
    Bzip2.Spec.Format.bits l = Bzip2.Spec.Format.bits l' → l = l'
  | [], [], _ => rfl
  | [], b :: l', h => by
    have := congrArg List.length h
    rw [length_bits, length_bits] at this
    simp at this
  | b :: l, [], h => by
    have := congrArg List.length h
    rw [length_bits, length_bits] at this
    simp at this
  | b :: l, b' :: l', h => by
    rw [bits_cons, bits_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [byteBits_eq, byteBits_eq, length_written,
      length_written])
    rw [byteBits_eq, byteBits_eq] at h1
    have e : b.toNat = b'.toNat := written_inj b.toNat_lt b'.toNat_lt h1
    rw [UInt8.toNat_inj.1 e, bits_inj l l' h2]

/-! ### The Oracle's writer is determined by its view -/

/-- A well-formed writer (`WF`: fewer than 8 pending bits, held in the low bits of `acc`) is
determined by the bits it holds. -/
theorem view_inj (w w' : BitWriter) (hw : WF w) (hw' : WF w') (h : view w = view w') :
    w = w' := by
  obtain ⟨h8, hacc⟩ := hw
  obtain ⟨h8', hacc'⟩ := hw'
  unfold view at h
  have hl := congrArg List.length h
  simp only [List.length_append, length_bits, length_written] at hl
  have hsz : w.buf.data.toList.length = w'.buf.data.toList.length := by omega
  have hnb : w.nbits = w'.nbits := by omega
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_bits, length_bits, hsz])
  have hbuf : w.buf = w'.buf := by
    have e := bits_inj _ _ h1
    rcases w with ⟨⟨d⟩, a, nb⟩
    rcases w' with ⟨⟨d'⟩, a', nb'⟩
    simp only at e ⊢
    rw [Array.toList_inj.1 e]
  rw [hnb] at h2 hacc
  have hacc_eq : w.acc = w'.acc := UInt64.toNat_inj.1 (written_inj hacc hacc' h2)
  rcases w with ⟨buf, a, nb⟩
  rcases w' with ⟨buf', a', nb'⟩
  simp only at hbuf hacc_eq hnb
  rw [hbuf, hacc_eq, hnb]

/-! ### The C's state as the Oracle's writer -/

theorem topByte_toNat (buff : BitVec 32) : (topByte buff).toNat = buff.toNat / 2 ^ 24 := by
  have : buff.toNat / 2 ^ 24 < 2 ^ 8 := by
    have := buff.isLt
    omega
  simp only [topByte, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem length_topBytes (buff : BitVec 32) : ∀ k, (topBytes buff k).length = k
  | 0 => rfl
  | k + 1 => by simp [topBytes, length_topBytes _ k]

/-- The whole bytes at the top of the bits: `bsNEEDW` moves the `8 k` top bits of
`buff`'s `8 k + r` live bits to bytes. -/
theorem topBytes_bits (r : Nat) : ∀ (k : Nat) (buff : BitVec 32), 8 * k + r ≤ 32 →
    Bzip2.Spec.Format.bits (topBytes buff k) ++ written r (buff.toNat / 2 ^ (32 - 8 * k - r)) =
      written (8 * k + r) (buff.toNat / 2 ^ (32 - 8 * k - r))
  | 0, buff, _ => by simp [topBytes, Bzip2.Spec.Format.bits]
  | k + 1, buff, h => by
    have ih := topBytes_bits r k (buff <<< (8 : Nat)) (by omega)
    -- the shifted buffer's bits are the buffer's, 8 places lower
    have hsh : ∀ m, m ≤ 8 * k + r →
        written m ((buff <<< (8 : Nat)).toNat / 2 ^ (32 - 8 * k - r)) =
          written m (buff.toNat / 2 ^ (24 - 8 * k - r)) := by
      intro m hm
      apply written_congr
      intro i hi
      rw [testBit_div, testBit_div, BitVec.getLsbD_shiftLeft]
      have e1 : i + (32 - 8 * k - r) < 32 := by omega
      have e2 : ¬ (i + (32 - 8 * k - r) < 8) := by omega
      simp only [e1, decide_true, e2, decide_false, Bool.not_false, Bool.true_and]
      congr 1
      omega
    rw [show 32 - 8 * (k + 1) - r = 24 - 8 * k - r by omega]
    simp only [topBytes, bits_cons, byteBits_eq, topByte_toNat, List.append_assoc]
    rw [← hsh r (by omega), ih, hsh (8 * k + r) le_rfl,
      show 8 * (k + 1) + r = 8 + (8 * k + r) by omega, written_add 8 (8 * k + r)]
    congr 1
    apply written_congr
    intro i hi
    rw [testBit_div, Nat.testBit_div_two_pow, testBit_div]
    congr 1
    omega

@[simp] theorem nbits_writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    (writer Z buff live).nbits = live % 8 := rfl

theorem toList_buf (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    (writer Z buff live).buf.data.toList = Z ++ topBytes buff (live / 8) := by
  simp [writer]

theorem acc_toNat (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    (writer Z buff live).acc.toNat = buff.toNat / 2 ^ (32 - live) % 2 ^ (live % 8) := by
  have h1 : buff.toNat / 2 ^ (32 - live) % 2 ^ (live % 8) < 2 ^ (live % 8) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (live % 8) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [writer, UInt64.toNat_ofNat']
  omega

/-- The writer of a C state is well-formed. -/
theorem wf_writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) :
    WF (writer Z buff live) := by
  refine ⟨by simp only [writer]; omega, ?_⟩
  rw [acc_toNat]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The Oracle's view of the C's writer is the C's bits. -/
theorem view_writer (Z : List UInt8) (buff : BitVec 32) (live : Nat) (h : live ≤ 32) :
    view (writer Z buff live) = cbits Z buff live := by
  have hk := topBytes_bits (live % 8) (live / 8) buff (by omega)
  rw [show 8 * (live / 8) + live % 8 = live by omega,
    show 32 - 8 * (live / 8) - live % 8 = 32 - live by omega] at hk
  unfold view cbits
  rw [toList_buf, acc_toNat, nbits_writer, written_mod, bits_append, List.append_assoc, hk]

/-! ### What the C does to its bits -/

/-- The loop `bsNEEDW` (`compress.c:60-66`) moves `live / 8` bytes from `bsBuff` to `zbits`
and leaves the bits the state holds as they were. -/
theorem cbits_loop (Z : List UInt8) (buff : BitVec 32) (live : Nat) (h : live ≤ 32) :
    cbits (Z ++ topBytes buff (live / 8)) (buff <<< (8 * (live / 8))) (live % 8) =
      cbits Z buff live := by
  have hk := topBytes_bits (live % 8) (live / 8) buff (by omega)
  rw [show 8 * (live / 8) + live % 8 = live by omega,
    show 32 - 8 * (live / 8) - live % 8 = 32 - live by omega] at hk
  unfold cbits
  rw [bits_append, List.append_assoc, ← hk]
  congr 2
  apply written_congr
  intro i hi
  rw [testBit_div, testBit_div, BitVec.getLsbD_shiftLeft]
  have e1 : i + (32 - live % 8) < 32 := by omega
  have e2 : ¬ (i + (32 - live % 8) < 8 * (live / 8)) := by omega
  simp only [e1, decide_true, e2, decide_false, Bool.not_false, Bool.true_and]
  congr 1
  omega

/-- The bits of `bsBuff` below its `r` live ones are zero. -/
theorem low_zero {b : BitVec 32} {r : Nat} (h : b.toNat % 2 ^ (32 - r) = 0) (j : Nat)
    (hj : j < 32 - r) : b.getLsbD j = false := by
  have := Nat.testBit_mod_two_pow b.toNat (32 - r) j
  rw [h, Nat.zero_testBit] at this
  rw [← BitVec.testBit_toNat]
  simp only [hj, decide_true, Bool.true_and] at this
  exact this.symm

/-- `x % 2 ^ k = 0` from its bits. -/
theorem mod_zero_of_bits {b : BitVec 32} {k : Nat} (h : ∀ j < k, b.getLsbD j = false) :
    b.toNat % 2 ^ k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < k
  · simp only [hj, decide_true, Bool.true_and, BitVec.testBit_toNat]
    exact h j hj
  · simp [hj]

/-- After the loop, the bits of `bsBuff` below its `live % 8` live ones are still zero. -/
theorem low_loop (buff : BitVec 32) (live : Nat) (h : live ≤ 32)
    (hlow : buff.toNat % 2 ^ (32 - live) = 0) :
    (buff <<< (8 * (live / 8))).toNat % 2 ^ (32 - live % 8) = 0 := by
  apply mod_zero_of_bits
  intro j hj
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hj8 : j < 8 * (live / 8)
  · simp [hj8]
  · simp only [hj8, decide_false, Bool.not_false, Bool.and_true]
    rw [low_zero hlow (j - 8 * (live / 8)) (by omega), Bool.and_false]

/-- `bsBuff |= v << (32 - bsLive - n); bsLive += n` (`compress.c:76-77`) appends the `n` bits of
`v < 2 ^ n` to the bits the state holds, when the bits below the live ones are zero. -/
theorem cbits_or (Z : List UInt8) (buff v : BitVec 32) (r n : Nat) (hrn : r + n ≤ 32)
    (hlow : buff.toNat % 2 ^ (32 - r) = 0) (hv : v.toNat < 2 ^ n) :
    cbits Z (buff ||| v <<< (32 - r - n)) (r + n) = cbits Z buff r ++ written n v.toNat := by
  unfold cbits
  rw [List.append_assoc, written_add r n]
  have hvb : ∀ j, n ≤ j → v.getLsbD j = false := by
    intro j hj
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hj))
  congr 2
  · apply written_congr
    intro i hi
    simp only [Nat.testBit_div_two_pow, BitVec.testBit_toNat]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have e1 : ¬ (i + n + (32 - (r + n)) < 32 - r - n) := by omega
    simp only [e1, decide_false, Bool.not_false]
    rw [hvb _ (by omega), Bool.and_false, Bool.or_false]
    congr 1
    omega
  · apply written_congr
    intro i hi
    rw [testBit_div, BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      low_zero hlow _ (by omega), Bool.false_or]
    have e1 : i + (32 - (r + n)) < 32 := by omega
    have e2 : ¬ (i + (32 - (r + n)) < 32 - r - n) := by omega
    simp only [e1, decide_true, e2, decide_false, Bool.not_false, Bool.true_and]
    congr 1
    omega

/-- After `compress.c:76-77`, the bits of `bsBuff` below its `r + n` live ones are zero. -/
theorem low_or (buff v : BitVec 32) (r n : Nat) (hrn : r + n ≤ 32)
    (hlow : buff.toNat % 2 ^ (32 - r) = 0) :
    (buff ||| v <<< (32 - r - n)).toNat % 2 ^ (32 - (r + n)) = 0 := by
  apply mod_zero_of_bits
  intro j hj
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, low_zero hlow j (by omega), Bool.false_or]
  have e : j < 32 - r - n := by omega
  simp [e]

/-- **What `bsW` does, on the C's state.** From `zbits[0..numZ) = Z`, `bsBuff = buff` and
`bsLive = live`, `bsNEEDW` leaves `Z ++ topBytes buff (live / 8)`, `buff <<< 8 (live / 8)` and
`live % 8`, and `compress.c:76-77` or `v` in and add `n`: the Oracle's writer of that state is
`writeBits n v` of the Oracle's writer of the state it started from. -/
theorem writer_bsW (Z : List UInt8) (buff : BitVec 32) (live n : Nat) (v : UInt32)
    (hl : live ≤ 32) (hlow : buff.toNat % 2 ^ (32 - live) = 0) (hn : live % 8 + n ≤ 32)
    (hv : v.toNat < 2 ^ n) :
    writer (Z ++ topBytes buff (live / 8))
        (buff <<< (8 * (live / 8)) ||| v.toBitVec <<< (32 - live % 8 - n)) (live % 8 + n) =
      (writer Z buff live).writeBits n v := by
  have hw := writeBits_spec (writer Z buff live) (wf_writer Z buff live) n (by omega) v
  apply view_inj _ _ (wf_writer _ _ _) hw.1
  rw [hw.2, view_writer _ _ _ (by omega), view_writer _ _ _ hl,
    cbits_or _ _ _ _ _ hn (low_loop buff live hl hlow) hv, cbits_loop _ _ _ hl]
  rfl

end Bzip2.Bridge.Fn.bsW
