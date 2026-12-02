import Bzip2.Oracle.Compress.Stream
import Bzip2.Spec.Format
import Bzip2.Proofs.Huffman.Tables
import Bzip2.Proofs.Rle.Private

/-!
# The oracle's bit writer as a list of bits

`Bzip2.Oracle.BitIO.BitWriter` keeps whole bytes and up to 7 pending bits in a `UInt64`. It
follows `bsW` (`compress.c:73-78`), which makes room for `n` more bits by writing out the whole
bytes it holds (`bsNEEDW`, `compress.c:58-67`) and or-s the value in just below the live bits
(`compress.c:76`), and `bsFinishWrite` (`compress.c:46-54`), which writes out the last byte
with zero bits after the live ones; the compressor calls it once, after the stream trailer
(`compress.c:665`). `view w` is the list of bits a writer holds, in writing order: the bits of
its bytes, each byte most significant bit first (`Spec.Format.bits`), then its pending bits.

`Writes f bits` says that the function `f` on writers appends `bits` to the view of every
well-formed writer (`WF`: fewer than 8 pending bits, held in the low bits of `acc`), and keeps
it well-formed. The stream writer's functions are proved to be of that form, one at a time,
and put together with `Writes.comp` and `writes_foldl`. Here are the writer's own:
`writeBits` appends the low `n` bits of the value (`writes_writeBits`), so do `writeBit` and
`writeByte` (`bsPutUChar`, `compress.c:94-97`); `writeBytes` appends the bits of each byte in
turn; `writeUInt32` appends the 32 bits of the number, most significant byte first
(`bsPutUInt32`, `compress.c:83-89`); `finish` adds zero bits up to a whole byte (`bits_finish`).

Edge cases. `writeBits` keeps only the low `n` bits of its value, which `bsW` does not
(`compress.c:76`): the two agree when the value fits in `n` bits, as every value the stream
writer passes does. A width above 32 is clamped to 32 by the oracle; `writes_writeBits` takes
`n ≤ 32`. The pending bits are at most 7, so with the 32 bits of a write at most 39 are
pending before the whole bytes go out, and the loop of `flush`, with fuel for 5 bytes, is
never cut short (`flush_bits`). With no pending bit `finish` adds nothing.
-/

namespace Bzip2.Proofs.Compress.Writer

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Proofs.Huffman.Tables

/-- The bits a writer holds: its whole bytes, each most significant bit first, then its pending
bits. -/
def view (w : BitWriter) : List Bool :=
  Spec.Format.bits w.buf.data.toList ++ written w.nbits w.acc.toNat

/-- A writer as `writeBits` leaves it: fewer than 8 pending bits, in the low bits of `acc`. -/
def WF (w : BitWriter) : Prop := w.nbits < 8 ∧ w.acc.toNat < 2 ^ w.nbits

/-- `f` appends `bits` to the view of every well-formed writer, and keeps it well-formed. -/
def Writes (f : BitWriter → BitWriter) (bits : List Bool) : Prop :=
  ∀ w, WF w → WF (f w) ∧ view (f w) = view w ++ bits

/-- `BitWriter.flush`, the oracle's writing out of whole bytes (private to its module). -/
local macro "oflush" : term => `(oraclePrivate% Bzip2.Oracle.BitIO.BitWriter.flush)

/-! ### The bits of a number

`written n x` lists the low `n` bits of `x`, most significant first. -/

/-- The low `a + b` bits of `x`: first the `a` bits above its low `b` (those of `x / 2 ^ b`),
then its low `b` bits. -/
theorem written_add (a b x : Nat) : written (a + b) x = written a (x / 2 ^ b) ++ written b x := by
  unfold written
  rw [Nat.add_comm a b, List.range_add, List.reverse_append, List.map_append,
    ← List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp [Function.comp, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- Only the low `n` bits of `x` are written. -/
theorem written_mod (n x : Nat) : written n (x % 2 ^ n) = written n x := by
  unfold written
  apply List.map_congr_left
  intro k hk
  have hk' : k < n := List.mem_range.1 (List.mem_reverse.1 hk)
  simp [Nat.testBit_mod_two_pow, hk']

/-- The number `0` is written as zero bits. -/
theorem written_zero (n : Nat) : written n 0 = List.replicate n false := by
  unfold written
  simp [List.map_const']

/-- The low `b` bits of a multiple of `2 ^ b` are zero. -/
theorem written_mul_two_pow (a b : Nat) : written b (a * 2 ^ b) = List.replicate b false := by
  unfold written
  have h : ∀ k ∈ (List.range b).reverse, (a * 2 ^ b).testBit k = false := by
    intro k hk
    have hk' : k < b := List.mem_range.1 (List.mem_reverse.1 hk)
    simp [Nat.testBit_mul_two_pow, Nat.not_le.2 hk']
  rw [List.map_congr_left h]
  simp [List.map_const']

/-! ### `UInt64` arithmetic -/

/-- Masking with `(1 <<< k) - 1` keeps the low `k` bits, for `k < 64`. -/
theorem toNat_mask (x : UInt64) (k : Nat) (hk : k < 64) :
    (x &&& ((1 : UInt64) <<< k.toUInt64 - 1)).toNat = x.toNat % 2 ^ k := by
  have h1 : ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
    rw [UInt64.toNat_shiftLeft]
    have hk64 : k.toUInt64.toNat = k := by simp; omega
    have hone : (1 : UInt64).toNat = 1 := rfl
    rw [hk64, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, hone, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)
  have h2 : ((1 : UInt64) <<< k.toUInt64 - 1).toNat = 2 ^ k - 1 := by
    rw [UInt64.toNat_sub_of_le, h1]
    · rfl
    · rw [UInt64.le_iff_toNat_le, h1]
      exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, h2, Nat.and_two_pow_sub_one_eq_mod]

/-! ### `flush`: whole bytes go out of the top of the pending bits -/

/-- Pushing a byte adds its bits. -/
theorem bits_push (buf : ByteArray) (b : UInt8) :
    Spec.Format.bits (buf.push b).data.toList =
      Spec.Format.bits buf.data.toList ++ written 8 b.toNat := by
  simp [Spec.Format.bits, ByteArray.push, Array.toList_push, List.flatMap_append]
  rfl

/-- `flush` leaves fewer than 8 pending bits and moves bits from the pending ones to the bytes
without changing the list of bits, when the fuel is enough for the bytes to go out and the shift
fits in 64 bits. The bits it goes on with are the low ones of `acc`, whatever is above. -/
theorem flush_bits (fuel : Nat) : ∀ (buf : ByteArray) (acc : UInt64) (nb : Nat),
    nb < 8 * fuel + 8 → nb ≤ 71 →
      (oflush buf acc nb fuel).2 < 8 ∧
      Spec.Format.bits (oflush buf acc nb fuel).1.data.toList ++
          written (oflush buf acc nb fuel).2 acc.toNat =
        Spec.Format.bits buf.data.toList ++ written nb acc.toNat := by
  induction fuel with
  | zero =>
    intro buf acc nb h1 _
    rw [oraclePrivate% Bzip2.Oracle.BitIO.BitWriter.flush.eq_1]
    exact ⟨by omega, rfl⟩
  | succ fuel ih =>
    intro buf acc nb h1 h2
    rw [oraclePrivate% Bzip2.Oracle.BitIO.BitWriter.flush.eq_2]
    by_cases h8 : nb ≥ 8
    · rw [ite_eq_left h8]
      obtain ⟨ha, hb⟩ := ih (buf.push (acc >>> (nb - 8).toUInt64).toUInt8) acc (nb - 8)
        (by omega) (by omega)
      refine ⟨ha, ?_⟩
      rw [hb, bits_push, List.append_assoc]
      congr 1
      have hbyte : (acc >>> (nb - 8).toUInt64).toUInt8.toNat =
          (acc.toNat / 2 ^ (nb - 8)) % 2 ^ 8 := by
        rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
        have hk64 : (nb - 8).toUInt64.toNat = nb - 8 := by simp; omega
        rw [hk64, Nat.mod_eq_of_lt (by omega : nb - 8 < 64)]
      rw [hbyte, written_mod, ← written_add]
      congr 1
      omega
    · rw [ite_eq_right h8]
      exact ⟨by omega, rfl⟩

/-! ### `writeBits` -/

/-- `writeBits` keeps the writer well-formed and appends the low `n ≤ 32` bits of the value. -/
theorem writeBits_spec (w : BitWriter) (hw : WF w) (n : Nat) (hn : n ≤ 32) (v : UInt32) :
    WF (w.writeBits n v) ∧ view (w.writeBits n v) = view w ++ written n v.toNat := by
  obtain ⟨h8, hacc⟩ := hw
  have hn' : ¬ n > 32 := by omega
  have hpow : 2 ^ w.nbits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  -- the value written below the pending bits, as a number
  have hmasked : (v.toUInt64 &&& ((1 : UInt64) <<< n.toUInt64 - 1)).toNat = v.toNat % 2 ^ n := by
    rw [toNat_mask _ n (by omega), UInt32.toNat_toUInt64]
  have hshift : (w.acc <<< n.toUInt64).toNat = w.acc.toNat * 2 ^ n := by
    rw [UInt64.toNat_shiftLeft]
    have hk64 : n.toUInt64.toNat = n := by simp; omega
    rw [hk64, Nat.mod_eq_of_lt (by omega : n < 64), Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    calc w.acc.toNat * 2 ^ n < 2 ^ w.nbits * 2 ^ n :=
          Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos n)
      _ ≤ 2 ^ 7 * 2 ^ 32 := Nat.mul_le_mul hpow (Nat.pow_le_pow_right (by omega) hn)
      _ < 2 ^ 64 := by norm_num
  have hlow : v.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have hor : ((w.acc <<< n.toUInt64) |||
      (v.toUInt64 &&& ((1 : UInt64) <<< n.toUInt64 - 1))).toNat =
      w.acc.toNat * 2 ^ n + v.toNat % 2 ^ n := by
    rw [UInt64.toNat_or, hshift, hmasked, ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt hlow]
  have hdiv : (w.acc.toNat * 2 ^ n + v.toNat % 2 ^ n) / 2 ^ n = w.acc.toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlow,
      Nat.zero_add]
  have hmod : (w.acc.toNat * 2 ^ n + v.toNat % 2 ^ n) % 2 ^ n = v.toNat % 2 ^ n := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow]
  unfold BitWriter.writeBits
  rw [ite_eq_right hn']
  simp only []
  generalize hA : ((w.acc <<< n.toUInt64) |||
    (v.toUInt64 &&& ((1 : UInt64) <<< n.toUInt64 - 1))) = A at hor ⊢
  obtain ⟨hnb, hbits⟩ := flush_bits 5 w.buf A (w.nbits + n) (by omega) (by omega)
  generalize hF : oflush w.buf A (w.nbits + n) 5 = F at hnb hbits ⊢
  obtain ⟨buf', nb'⟩ := F
  simp only at hnb hbits ⊢
  have hacc' : (A &&& ((1 : UInt64) <<< nb'.toUInt64 - 1)).toNat = A.toNat % 2 ^ nb' :=
    toNat_mask A nb' (by omega)
  refine ⟨⟨hnb, ?_⟩, ?_⟩
  · show (A &&& ((1 : UInt64) <<< nb'.toUInt64 - 1)).toNat < 2 ^ nb'
    rw [hacc']
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · unfold view
    show Spec.Format.bits buf'.data.toList ++
      written nb' (A &&& ((1 : UInt64) <<< nb'.toUInt64 - 1)).toNat = _
    rw [hacc', written_mod, hbits, hor, written_add, hdiv, ← written_mod n, hmod, written_mod,
      List.append_assoc]

/-! ### The stream writer's primitives -/

/-- A writer with nothing written is well-formed. -/
theorem wf_empty : WF BitWriter.empty := by
  refine ⟨by decide, ?_⟩
  decide

/-- A writer with nothing written holds no bits. -/
theorem view_empty : view BitWriter.empty = [] := by
  simp [view, BitWriter.empty, Spec.Format.bits, written]

/-- Doing nothing appends nothing. -/
theorem Writes.nil : Writes (fun w => w) [] :=
  fun _ hw => ⟨hw, (List.append_nil _).symm⟩

/-- One writer function after another appends the bits of the first, then those of the
second. -/
theorem Writes.comp {f g : BitWriter → BitWriter} {a b : List Bool} (hf : Writes f a)
    (hg : Writes g b) : Writes (fun w => g (f w)) (a ++ b) := by
  intro w hw
  obtain ⟨hw1, hv1⟩ := hf w hw
  obtain ⟨hw2, hv2⟩ := hg (f w) hw1
  exact ⟨hw2, by rw [hv2, hv1, List.append_assoc]⟩

/-- `writeBits` appends the low `n ≤ 32` bits of the value. -/
theorem writes_writeBits (n : Nat) (hn : n ≤ 32) (v : UInt32) :
    Writes (fun w => w.writeBits n v) (written n v.toNat) :=
  fun w hw => writeBits_spec w hw n hn v

/-- `writeBit` appends the bit. -/
theorem writes_writeBit (b : Bool) : Writes (fun w => w.writeBit b) [b] := by
  intro w hw
  have h := writeBits_spec w hw 1 (by omega) (if b then 1 else 0)
  cases b
  · exact h
  · exact h

/-- `writeByte` appends the 8 bits of the byte. -/
theorem writes_writeByte (b : UInt8) :
    Writes (fun w => w.writeByte b) (written 8 b.toNat) := by
  intro w hw
  have h := writeBits_spec w hw 8 (by omega) b.toUInt32
  rw [UInt8.toNat_toUInt32] at h
  exact h

/-- A fold of writers, one per element of a list, appends the bits of each in turn. -/
theorem writes_foldl {α : Type} (l : List α) (f : α → BitWriter → BitWriter)
    (g : α → List Bool) (h : ∀ x ∈ l, Writes (f x) (g x)) :
    Writes (fun w => l.foldl (fun w x => f x w) w) (l.flatMap g) := by
  induction l with
  | nil => exact Writes.nil
  | cons x l ih =>
    exact (h x (List.mem_cons_self ..)).comp (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- `writeBytes` appends the bits of each byte in turn. -/
theorem writes_writeBytes (bs : Array UInt8) :
    Writes (fun w => Compress.Stream.writeBytes w bs)
      (bs.toList.flatMap fun b => written 8 b.toNat) := by
  have h := writes_foldl bs.toList (fun b w => w.writeByte b) (fun b => written 8 b.toNat)
    (fun b _ => writes_writeByte b)
  intro w hw
  have h' := h w hw
  simp only [Array.foldl_toList] at h'
  exact h'

/-- The byte of `v` that starts at bit `s` is the number's bits `s .. s + 7` from the low end. -/
theorem written_shift_toUInt8 (v : UInt32) (s : UInt32) (hs : s.toNat < 32) :
    written 8 (v >>> s).toUInt8.toNat = written 8 (v.toNat / 2 ^ s.toNat) := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hs,
    Nat.shiftRight_eq_div_pow, written_mod]

/-- `writeUInt32` appends the 32 bits of the number, most significant byte first. -/
theorem writes_writeUInt32 (v : UInt32) :
    Writes (fun w => Compress.Stream.writeUInt32 w v) (written 32 v.toNat) := by
  have h := (((writes_writeByte (v >>> 24).toUInt8).comp
    (writes_writeByte (v >>> 16).toUInt8)).comp (writes_writeByte (v >>> 8).toUInt8)).comp
    (writes_writeByte v.toUInt8)
  have e : written 8 (v >>> 24).toUInt8.toNat ++ written 8 (v >>> 16).toUInt8.toNat ++
      written 8 (v >>> 8).toUInt8.toNat ++ written 8 v.toUInt8.toNat = written 32 v.toNat := by
    rw [written_shift_toUInt8 v 24 (by decide), written_shift_toUInt8 v 16 (by decide),
      written_shift_toUInt8 v 8 (by decide), UInt32.toNat_toUInt8, written_mod]
    have h32 : written (8 + 24) v.toNat = written 8 (v.toNat / 2 ^ 24) ++ written 24 v.toNat :=
      written_add 8 24 v.toNat
    have h24 : written (8 + 16) v.toNat = written 8 (v.toNat / 2 ^ 16) ++ written 16 v.toNat :=
      written_add 8 16 v.toNat
    have h16 : written (8 + 8) v.toNat = written 8 (v.toNat / 2 ^ 8) ++ written 8 v.toNat :=
      written_add 8 8 v.toNat
    simp only [List.append_assoc]
    rw [show (32 : Nat) = 8 + 24 from rfl, h32, show (24 : Nat) = 8 + 16 from rfl, h24,
      show (16 : Nat) = 8 + 8 from rfl, h16]
    rfl
  rw [e] at h
  exact h

/-! ### `finish` -/

/-- `finish` pads the last byte with zero bits: the bits of the result are the view and the
padding. -/
theorem bits_finish (w : BitWriter) (hw : WF w) :
    Spec.Format.bits w.finish.data.toList = view w ++ List.replicate ((8 - w.nbits) % 8) false := by
  obtain ⟨h8, hacc⟩ := hw
  unfold BitWriter.finish
  by_cases h0 : w.nbits = 0
  · rw [ite_eq_left h0]
    simp [view, h0, written]
  · rw [ite_eq_right h0, bits_push]
    have hpow : 2 ^ w.nbits * 2 ^ (8 - w.nbits) = 2 ^ 8 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hlt : w.acc.toNat * 2 ^ (8 - w.nbits) < 2 ^ 8 := by
      calc w.acc.toNat * 2 ^ (8 - w.nbits) < 2 ^ w.nbits * 2 ^ (8 - w.nbits) :=
            Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos _)
        _ = 2 ^ 8 := hpow
    have hbyte : (w.acc <<< (8 - w.nbits).toUInt64).toUInt8.toNat =
        w.acc.toNat * 2 ^ (8 - w.nbits) := by
      rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftLeft]
      have hk64 : (8 - w.nbits).toUInt64.toNat = 8 - w.nbits := by simp; omega
      rw [hk64, Nat.mod_eq_of_lt (by omega : 8 - w.nbits < 64), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega : w.acc.toNat * 2 ^ (8 - w.nbits) < 2 ^ 64),
        Nat.mod_eq_of_lt hlt]
    rw [hbyte]
    have hw8 := written_add w.nbits (8 - w.nbits) (w.acc.toNat * 2 ^ (8 - w.nbits))
    rw [Nat.add_sub_cancel' (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      written_mul_two_pow] at hw8
    rw [hw8, view, List.append_assoc, Nat.mod_eq_of_lt (by omega : 8 - w.nbits < 8)]

end Bzip2.Proofs.Compress.Writer
