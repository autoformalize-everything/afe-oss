import Bzip2.Oracle.BitIO
import fn.bsW.Spec
import fn.bsW.Bits
import Lean.Elab.Term

/-!
# The Oracle's bit writer, and the writer a C state stands for

`writerOf_bsW` is the step the contract needs: the state the C code of `bsW` leaves
(`Machine.bsW_model`) stands for `writeBits` of the writer the state before stood for. It goes
through the bits each writer holds:

* `view w`: the bits an Oracle writer holds, its bytes (each most significant bit first) then its
  pending bits. It is `Bzip2.Proofs.Compress.Writer.view`
  (`proofs/Bzip2/Proofs/Compress/Writer.lean:40`) with `Spec.Format.bits`
  (`spec/Bzip2/Spec/Format.lean:81`) unfolded to `bytesBits`, and `WF` is that file's `WF`
  (`:44`): copies, because `../proofs` and `../spec` are Lean 4.36 + Mathlib and cannot be
  imported here.
* `writeBits_spec`: `writeBits` appends the low `n` bits of its value to the view. It is
  `Bzip2.Proofs.Compress.Writer.writeBits_spec` (`Writer.lean:156`), with its proof and those of
  `toNat_mask`, `bits_push` (here `bytesBits_push`) and `flush_bits` (`:94`, `:112`, `:121`)
  ported (`norm_num` replaced by `decide`).
* `view_writerOf`: the writer a C state stands for holds the state's bits, `Model.cBits`;
  `wf_writerOf`: it is well formed.
* `view_inj`: a well-formed writer is determined by its view.

`writerOf_bsW` puts them together with `Bits.bsW_cBits` (the C state's bits grow by the `n` bits
of `v`). `writeBits` calls the Oracle's `private` `BitWriter.flush`, which the proof of
`flush_bits` unfolds: `oraclePrivate%` names it from here, as `Bzip2.Proofs.Rle.Private`
(`proofs/Bzip2/Proofs/Rle/Private.lean`) does in `../proofs`. No statement mentions it.

This file is not a Lean `module`: it imports the Oracle.
-/

open Lean Elab Term in
/-- `oraclePrivate% n`: the declaration with the full name `n` that an imported module declares
`private` (or the equation lemma `n` of such a declaration). A copy of
`Bzip2.Proofs.Rle.Private`'s (`proofs/Bzip2/Proofs/Rle/Private.lean:23`). -/
elab "oraclePrivate% " n:ident : term => do
  let env ← getEnv
  let id := n.getId.eraseMacroScopes
  for mod in env.header.moduleNames do
    let name := mkPrivateNameCore mod id
    if env.contains name || isReservedName env name then
      executeReservedNameAction name
      return ← mkConstWithLevelParams name
  throwError "no imported module declares a private {id}"

set_option autoImplicit false

namespace Bzip2ProofLib.Fn.bsW

open Bzip2.Oracle.BitIO

/-- The bits of a list of bytes, each most significant bit first (`Spec.Format.bits`). -/
def bytesBits (l : List UInt8) : List Bool := l.flatMap fun b => written 8 b.toNat

/-- The bits a writer holds: its whole bytes, each most significant bit first, then its pending
bits (`Bzip2.Proofs.Compress.Writer.view`). -/
def view (w : BitWriter) : List Bool := bytesBits w.buf.data.toList ++ written w.nbits w.acc.toNat

/-- A writer as `writeBits` leaves it: fewer than 8 pending bits, in the low bits of `acc`
(`Bzip2.Proofs.Compress.Writer.WF`). -/
def WF (w : BitWriter) : Prop := w.nbits < 8 ∧ w.acc.toNat < 2 ^ w.nbits

/-- `BitWriter.flush`, the Oracle's writing out of whole bytes (private to its module). -/
local macro "oflush" : term => `(oraclePrivate% Bzip2.Oracle.BitIO.BitWriter.flush)

/-! ## `writeBits` appends the low `n` bits of its value -/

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

/-- Pushing a byte adds its bits. -/
theorem bytesBits_push (buf : ByteArray) (b : UInt8) :
    bytesBits (buf.push b).data.toList = bytesBits buf.data.toList ++ written 8 b.toNat := by
  simp [bytesBits, ByteArray.push, Array.toList_push, List.flatMap_append]

/-- `flush` leaves fewer than 8 pending bits and moves bits from the pending ones to the bytes
without changing the list of bits, when the fuel is enough for the bytes to go out and the shift
fits in 64 bits. The bits it goes on with are the low ones of `acc`, whatever is above. -/
theorem flush_bits (fuel : Nat) : ∀ (buf : ByteArray) (acc : UInt64) (nb : Nat),
    nb < 8 * fuel + 8 → nb ≤ 71 →
      (oflush buf acc nb fuel).2 < 8 ∧
      bytesBits (oflush buf acc nb fuel).1.data.toList ++
          written (oflush buf acc nb fuel).2 acc.toNat =
        bytesBits buf.data.toList ++ written nb acc.toNat := by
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
      rw [hb, bytesBits_push, List.append_assoc]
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

/-- `writeBits` keeps the writer well formed and appends the low `n ≤ 32` bits of the value
(`Bzip2.Proofs.Compress.Writer.writeBits_spec`). -/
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
      _ < 2 ^ 64 := by decide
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
    show bytesBits buf'.data.toList ++
      written nb' (A &&& ((1 : UInt64) <<< nb'.toUInt64 - 1)).toNat = _
    rw [hacc', written_mod, hbits, hor, written_add, hdiv, ← written_mod n, hmod, written_mod,
      List.append_assoc]

/-! ## The writer a C state stands for -/

theorem bytesBits_byteArrayOf (l : List (BitVec 8)) :
    bytesBits (byteArrayOf l).data.toList = zBits l := by
  simp [bytesBits, byteArrayOf, zBits, List.flatMap_map, UInt8.toNat_ofBitVec]

theorem acc_writerOf (Z : List (BitVec 8)) (buff : BitVec 32) (live : Nat) :
    (writerOf Z buff live).acc.toNat = (buff.toNat / 2 ^ (32 - live)) % 2 ^ (live % 8) := by
  have h1 : (buff.toNat / 2 ^ (32 - live)) % 2 ^ (live % 8) < 2 ^ (live % 8) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ (live % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  simp only [writerOf]
  simp
  omega

/-- The writer a C state stands for is well formed. -/
theorem wf_writerOf (Z : List (BitVec 8)) (buff : BitVec 32) (live : Nat) :
    WF (writerOf Z buff live) := by
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  rw [acc_writerOf]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The writer a C state stands for holds the state's bits: `zbits[0 .. numZ)`, then the top
`bsLive` bits of `bsBuff`. -/
theorem view_writerOf (Z : List (BitVec 8)) (buff : BitVec 32) (live : Nat) (h : live ≤ 32) :
    view (writerOf Z buff live) = cBits Z buff live := by
  unfold view cBits
  rw [acc_writerOf]
  simp only [writerOf]
  rw [written_mod, bytesBits_byteArrayOf, zBits_append,
    zBits_needwBytes buff (live / 8) (by omega), List.append_assoc]
  congr 1
  have e := written_add (8 * (live / 8)) (live % 8) (buff.toNat / 2 ^ (32 - live))
  rw [show 8 * (live / 8) + live % 8 = live by omega] at e
  rw [e, Nat.div_div_eq_div_mul, ← Nat.pow_add,
    show 32 - live + live % 8 = 32 - 8 * (live / 8) by omega]

/-! ## A well-formed writer is determined by its bits -/

theorem written_eq_iff (n x y : Nat) :
    written n x = written n y ↔ ∀ k, k < n → x.testBit k = y.testBit k := by
  unfold written
  rw [List.map_inj_left]
  simp

theorem written_inj {n x y : Nat} (h : written n x = written n y) : x % 2 ^ n = y % 2 ^ n := by
  rw [written_eq_iff] at h
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow]
  by_cases hk : k < n
  · simp [hk, h k hk]
  · simp [hk]

theorem bytesBits_length (l : List UInt8) : (bytesBits l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [bytesBits, List.flatMap_cons, List.length_append, written_length] at ih ⊢
    rw [ih, List.length_cons]
    omega

theorem bytesBits_inj : ∀ {l1 l2 : List UInt8}, bytesBits l1 = bytesBits l2 → l1 = l2
  | [], [], _ => rfl
  | [], b :: l, h => by
    have := congrArg List.length h
    rw [bytesBits_length, bytesBits_length] at this
    simp at this
  | b :: l, [], h => by
    have := congrArg List.length h
    rw [bytesBits_length, bytesBits_length] at this
    simp at this
  | a :: l1, b :: l2, h => by
    simp only [bytesBits, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [written_length])
    have hab := written_inj h1
    rw [Nat.mod_eq_of_lt (UInt8.toNat_lt a), Nat.mod_eq_of_lt (UInt8.toNat_lt b)] at hab
    rw [UInt8.toNat_inj.mp hab, bytesBits_inj h2]

/-- Two well-formed writers holding the same bits are equal. -/
theorem view_inj {w1 w2 : BitWriter} (h1 : WF w1) (h2 : WF w2) (h : view w1 = view w2) :
    w1 = w2 := by
  have hl := congrArg List.length h
  simp only [view, List.length_append, bytesBits_length, written_length] at hl
  have hs : w1.buf.data.toList.length = w2.buf.data.toList.length := by
    have := h1.1; have := h2.1; omega
  have hk : w1.nbits = w2.nbits := by
    have := h1.1; have := h2.1; omega
  unfold view at h
  obtain ⟨hb, ha⟩ := List.append_inj h (by rw [bytesBits_length, bytesBits_length, hs])
  have hbuf : w1.buf = w2.buf := ByteArray.ext (Array.toList_inj.mp (bytesBits_inj hb))
  rw [hk] at ha
  have hacc := written_inj ha
  rw [Nat.mod_eq_of_lt (hk ▸ h1.2), Nat.mod_eq_of_lt h2.2] at hacc
  have hacc' : w1.acc = w2.acc := UInt64.toNat_inj.mp hacc
  cases w1; cases w2
  simp_all

/-! ## `bsW` is `writeBits` -/

/-- **The step**: the state `bsW` leaves (`Machine.bsW_model`: `bsNEEDW` moves the `live / 8`
whole bytes of `bsBuff` to `zbits`, then `v` is or-ed in below the `live % 8` bits left, shifted
by `32 - bsLive - n` mod 32) stands for `writeBits n v` of the writer the state before stood for,
when the writer is well formed (`bsBuffOk`), the bits fit (`live % 8 + n ≤ 32`) and `v < 2 ^ n`
(`writeBits` masks `v`, the C does not: `compress.c:76`). -/
theorem writerOf_bsW (Z : List (BitVec 8)) (buff : BitVec 32) (live n : Nat) (v : UInt32)
    (hok : bsBuffOk buff live) (hn : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    writerOf (Z ++ needwBytes buff (live / 8))
        ((buff <<< (8 * (live / 8))) ||| (v.toBitVec <<< ((32 - (live % 8 + n)) % 32)))
        (live % 8 + n) =
      (writerOf Z buff live).writeBits n v := by
  obtain ⟨hwf, hview⟩ :=
    writeBits_spec (writerOf Z buff live) (wf_writerOf Z buff live) n (by omega) v
  apply view_inj (wf_writerOf _ _ _) hwf
  rw [hview, view_writerOf _ _ _ hn, view_writerOf _ _ _ hok.1]
  exact bsW_cBits Z buff v.toBitVec live n hok hn hv

end Bzip2ProofLib.Fn.bsW
