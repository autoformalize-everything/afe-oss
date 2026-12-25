import fn.unRLE_obuf_to_output_SMALL.Lifted
import fn.unRLE_obuf_to_output_SMALL.Fields

/-!
# `unRLE_obuf_to_output_SMALL`: values and steps

* the CRC lemmas `idx_lt`, `idx_eq` and `crc_step`, which follow those in the proof of
  `add_pair_to_block` (`fn/add_pair_to_block/Proof.lean`) and `unRLE_obuf_to_output_FAST`
  (`fn/unRLE_obuf_to_output_FAST/Fast.lean`), which a function's directory may not import;
* the byte and link of an Oracle `tt` entry, and `BitVec` facts about the bound check of
  `BZ_GET_SMALL` (`bzlib_private.h:477`);
* `run_jump`, `run_ret`: one step of the lifted blocks.
-/

namespace Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL

open Bzip2.Bridge Bzip2.Oracle Bzip2.Oracle.Decompress.Block Bzip2.Oracle.Stream.Decompress.Output

/-! ## Values -/

/-- The table index of `BZ_UPDATE_CRC` (`bzlib_private.h:170-171`) is below 256. -/
theorem idx_lt (x : UInt32) (c : UInt8) :
    ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat < 256 := by
  rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  have hx := x.toBitVec.isLt
  have hc := c.toBitVec.isLt
  apply Nat.xor_lt_two_pow (n := 8)
  · rw [Nat.shiftRight_eq_div_pow]; simp at hx ⊢; omega
  · simp at hc ⊢; omega

/-- The Oracle's index (`Crc.updateByte`, masked with `0xff`) is the C's. -/
theorem idx_eq (x : UInt32) (c : UInt8) :
    ((x >>> 24) ^^^ c.toUInt32).toNat &&& 0xff =
      ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat := by
  have hl := idx_lt x c
  rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have : ((x >>> 24) ^^^ c.toUInt32).toNat =
      ((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat := by
    rw [UInt32.toNat, UInt32.toBitVec_xor, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32]
    have h24 : ((24 : UInt32).toBitVec % 32) = 24#32 := by decide
    rw [h24, BitVec.ushiftRight_eq']
    rfl
  rw [this, Nat.mod_eq_of_lt hl]

/-- One `BZ_UPDATE_CRC` as the lifted code computes it is the Oracle's `Crc.updateByte`. -/
theorem crc_step (x : UInt32) (c : UInt8) :
    (x.toBitVec <<< 8) ^^^
        (Crc.table[((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat]!).toBitVec =
      (Crc.updateByte x c).toBitVec := by
  unfold Crc.updateByte
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, idx_eq]
  have h8 : ((8 : UInt32).toBitVec % 32) = 8#32 := by decide
  rw [h8, BitVec.shiftLeft_eq']
  rfl

/-- The byte of a `tt` entry, as the Oracle reads it (`Walk.next`,
`oracle/Bzip2/Oracle/Decompress/Block.lean:105`). -/
theorem byte_of_entry (e : UInt32) :
    (e.toBitVec &&& 255).setWidth 8 = ((e &&& 0xff).toUInt8).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, UInt8.toNat_toBitVec, UInt32.toNat_toUInt8,
    UInt32.toNat_and]
  rfl

/-- The link of a `tt` entry, as the Oracle reads it (`Walk.next`,
`oracle/Bzip2/Oracle/Decompress/Block.lean:106`). -/
theorem link_of_entry (e : UInt32) : e.toBitVec >>> 8 = BitVec.ofNat 32 (e >>> 8).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt32.toNat_shiftRight]
  simp only [UInt32.toNat_toBitVec]
  rw [show UInt32.toNat 8 % 32 = 8 from rfl]
  have h1 : e.toNat >>> 8 < 2 ^ 32 := by
    have := e.toNat_lt
    rw [Nat.shiftRight_eq_div_pow]; omega
  rw [Nat.mod_eq_of_lt h1]

theorem byte_ne (a b : UInt8) :
    (BitVec.ofNat 32 a.toNat != BitVec.ofNat 32 b.toNat) = (a != b) := by
  rw [ofNat32_bne a.toNat b.toNat (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega)]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt8.toNat_inj.mp e)
    simp [h, this]

theorem mul_bs (bs : Nat) :
    (100000 : BitVec 32) * BitVec.ofNat 32 bs = BitVec.ofNat 32 (100000 * bs) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

/-- The bound check of `BZ_GET_SMALL` (`bzlib_private.h:477`) passes. -/
theorem ule_bs (bs t : Nat) (hbs : bs ≤ 9) (ht : t < 100000 * bs) :
    BitVec.ule (100000 * BitVec.ofNat 32 bs) (BitVec.ofNat 32 t) = false := by
  rw [mul_bs, ule_ofNat32 _ _ (by omega) (by omega)]
  simp
  omega

theorem ofNat32_ne (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hab : a ≠ b) :
    BitVec.ofNat 32 a ≠ BitVec.ofNat 32 b := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hab this

theorem bv_beq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a == BitVec.ofNat 32 b) = (a == b) := by
  rw [ofNat32_beq a b ha hb]
  by_cases e : a = b <;> simp [e]

theorem emit_succ (out : ByteArray) (crc : UInt32) (ch : UInt8) (n : Nat) :
    emit out crc ch (n + 1) = emit (out.push ch) (Crc.updateByte crc ch) ch n := rfl

theorem emit_size (out : ByteArray) (crc : UInt32) (ch : UInt8) (n : Nat) :
    (emit out crc ch n).1.size = out.size + n := by
  induction n generalizing out crc with
  | zero => rfl
  | succ n ih => rw [emit_succ, ih, ByteArray.size_push]; omega

theorem write_eq (r : Regs) (n : Nat) :
    r.write n = ⟨r.len - n, r.ch, r.k0, r.walk, (emit r.out r.crc r.ch n).2, r.avail - n,
      (emit r.out r.crc r.ch n).1⟩ := rfl


section steps
variable {E : Env}

theorem run_jump {n : Nat} {l l' : Label} {X X' : Mem}
    (h : (step E l).run X = .ok (.jump l', X')) :
    (Step.run (step E) (n + 1) l).run X = (Step.run (step E) n l').run X' := by
  rw [run_step_succ, h]

theorem run_ret {n : Nat} {l : Label} {X X' : Mem} {v : BitVec 8}
    (h : (step E l).run X = .ok (.ret v, X')) :
    (Step.run (step E) (n + 1) l).run X = .ok (v, X') := by
  rw [run_step_succ, h]

theorem bb870_run (v : BitVec 8) (X : Mem) : (step E (.bb870 v)).run X = .ok (.ret v, X) := rfl

end steps

end Bzip2.Bridge.Fn.unRLE_obuf_to_output_SMALL
