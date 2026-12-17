import fn.add_pair_to_block.Lifted
import fn.add_pair_to_block.Layout
import Bzip2.Proofs.Rle.Split
import Bzip2.Proofs.Crc

namespace Bzip2.Bridge.Fn.add_pair_to_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Compress.Blocks

/-! ## `BZ_UPDATE_CRC` -/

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

/-- One `BZ_UPDATE_CRC (crc, c)` as the lifted code computes it (`bb7`) is the Oracle's
`Crc.updateByte`. -/
theorem crc_step (x : UInt32) (c : UInt8) :
    (x.toBitVec <<< 8) ^^^
        (Crc.table[((x.toBitVec >>> 24) ^^^ c.toBitVec.setWidth 32).toNat]!).toBitVec =
      (Crc.updateByte x c).toBitVec := by
  unfold Crc.updateByte
  rw [UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, idx_eq]
  have h8 : ((8 : UInt32).toBitVec % 32) = 8#32 := by decide
  rw [h8, BitVec.shiftLeft_eq']
  rfl

/-! ## The Oracle's `addPairToBlock`, from `Bzip2.Proofs.Rle.Split` -/

theorem pair_length (c : UInt8) (len : Nat) :
    (Bzip2.Spec.Rle1.pair c len).length = runBytes len := by
  unfold Bzip2.Spec.Rle1.pair runBytes
  split_ifs <;> simp <;> omega

theorem get!_setIfInBounds {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) : (a.setIfInBounds i v)[j]! = if i = j then v else a[j]! :=
  get!_set! a i j v hj

/-- The block grows by `runBytes len` bytes. -/
theorem apb_size (S : State) (c : UInt8) (h : S.ch = some c) :
    (addPairToBlock S).block.size = S.block.size + runBytes S.len := by
  have := congrArg List.length (Bzip2.Proofs.Rle.Split.addPairToBlock_block S c h)
  rw [List.length_append, Bzip2.Proofs.Rle.Split.length_data,
    Bzip2.Proofs.Rle.Split.length_data, pair_length] at this
  exact this

/-- The flags: `c`'s, and `len - 4`'s when `len ≥ 4`, are set. -/
theorem apb_inUse (S : State) (c : UInt8) (h : S.ch = some c) (hs : S.inUse.size = 256) (i : Nat)
    (hi : i < 256) :
    (addPairToBlock S).inUse[i]! =
      (i == c.toNat || (decide (4 ≤ S.len) && i == S.len - 4) || S.inUse[i]!) := by
  rw [(Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c h).2]
  split_ifs with h3
  · rw [get!_setIfInBounds _ _ _ _ (by omega)]
    by_cases e : c.toNat = i
    · subst e; simp
    · rw [ite_neg e]
      have : (i == c.toNat) = false := by simp; omega
      simp [this, show ¬ 4 ≤ S.len by omega]
  · rw [get!_setIfInBounds _ _ _ _ (by simp; omega), get!_setIfInBounds _ _ _ _ (by omega)]
    by_cases e : S.len - 4 = i
    · subst e; simp [show 4 ≤ S.len by omega]
    · rw [ite_neg e]
      by_cases e2 : c.toNat = i
      · subst e2; simp
      · rw [ite_neg e2]
        have h1 : (i == c.toNat) = false := by simp; omega
        have h2 : (i == S.len - 4) = false := by simp; omega
        simp [h1, h2]

/-! ## Small facts -/

theorem ch_byte (c : UInt8) : (BitVec.ofNat 32 c.toNat).setWidth 8 = c.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem count_byte (v : Nat) : (BitVec.ofNat 32 v).setWidth 8 = (UInt8.ofNat v).toBitVec := by
  rw [setWidth8_ofNat32]
  rfl

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem set!_self {m : Mem} {b : Nat} {o : Obj} (h : m[b]? = some o) : m.set! b o = m := by
  have hlt := lt_size_of_get? h
  have : m[b] = o := by simpa [hlt] using h
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.set!]
    by_cases hi : b = i
    · subst hi; simp [this]
    · exact Array.getElem_setIfInBounds_ne _ hi

/-! ## The loop -/

section
variable {m : Mem} {sb so bk bo : Nat} {os ob : Obj} {S : State} {c : UInt8}
variable (E : Env)

/-- The loop `for (i = 0; i < s->state_in_len; i++) BZ_UPDATE_CRC (s->blockCRC, ch)`
(`bzlib.c:220-222`): from its head `bb3` with `i = j` and `blockCRC = x`, the run reaches its
exit `bb23` with `blockCRC` the Oracle's CRC of `r = state_in_len - j` more bytes `c`, having
spent `2 * r + 1` blocks. -/
theorem crc_loop (h : Hyps E.glob m sb so bk bo os ob S c) {tb tof : Nat} {ot : Obj}
    (ht : Table E.glob m sb tb tof ot) (nb : BitVec 32) (u : Nat → Bool) :
    ∀ r j (x : UInt32), j + r = S.len → ∀ fuel,
      (Step.run (step E) (fuel + (2 * r + 1)) (.bb3 (BitVec.ofNat 32 j) (.mem sb so)
          c.toBitVec)).run (cur m sb so os bk ob nb u x.toBitVec ob.bytes) =
        (Step.run (step E) fuel (.bb23 (.mem sb so) c.toBitVec)).run
          (cur m sb so os bk ob nb u ((List.replicate r c).foldl Crc.updateByte x).toBitVec
            ob.bytes) := by
  have hl := h.len_le
  intro r
  induction r with
  | zero =>
    intro j x hj fuel
    rw [Nat.add_zero] at hj
    subst hj
    rw [show fuel + (2 * 0 + 1) = fuel + 1 by rfl, run_step_succ]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, step, bb3, run_bind, gep_s h 96 (by norm_num) (by norm_num), load_len h,
      slt_ofNat32 S.len S.len (by omega) (by omega), lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, run_pure, List.replicate_zero, List.foldl_nil]
  | succ r ih =>
    intro j x hj fuel
    have hjl : j < S.len := by omega
    rw [show fuel + (2 * (r + 1) + 1) = fuel + (2 * r + 1) + 1 + 1 by ring]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, run_step_succ, step, bb3, run_bind, gep_s h 96 (by norm_num) (by norm_num),
      load_len h, slt_ofNat32 j S.len (by omega) (by omega), hjl, decide_true, ↓reduceIte,
      run_pure, bb7, gep_s h 648 (by norm_num) (by norm_num), load_crc h,
      run_shl (show (8 : BitVec 32).toNat < 32 by decide),
      run_lshr (show (24 : BitVec 32).toNat < 32 by decide),
      show (8 : BitVec 32).toNat = 8 from rfl, show (24 : BitVec 32).toNat = 24 from rfl,
      gep_table ht _ (idx_lt x c) _ (cur_tb h ht nb u x.toBitVec),
      load_table ht _ (idx_lt x c) _ (cur_tb h ht nb u x.toBitVec),
      crc_step, store_crc h, run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp),
      ofNat_add_one32]
    rw [ih (j + 1) (Crc.updateByte x c) (by omega) fuel]
    simp [List.replicate_succ]

/-! ## The function -/

/-- `m` itself, as `cur`: the fields hold `S`. -/
theorem cur_start (h : Hyps E.glob m sb so bk bo os ob S c) :
    cur m sb so os bk ob (BitVec.ofNat 32 S.block.size) (fun i => S.inUse[i]!) S.crc.toBitVec
      ob.bytes = m := by
  unfold cur
  rw [est_self h.s_size h.nblock_bytes h.inUse_bytes h.crc_bytes]
  rw [show ({ os with bytes := os.bytes } : Obj) = os from rfl, set!_self h.s_obj,
    show ({ ob with bytes := ob.bytes } : Obj) = ob from rfl, set!_self h.b_obj]

/-- The block's bytes as `blk`, before the call writes any. -/
theorem cur_ob (nb : BitVec 32) (u : Nat → Bool) (crc : BitVec 32) :
    cur m sb so os bk ob nb u crc ob.bytes =
      cur m sb so os bk ob nb u crc (blk ob.bytes bo S.block.size S.block.data.toList) := by
  rw [blk_self (by rw [Bzip2.Proofs.Rle.Split.length_data])]

/-- What each case of the `switch` leaves is the Oracle's state `addPairToBlock S`. -/
theorem cur_final (h : Hyps E.glob m sb so bk bo os ob S c) (n : Nat)
    (hn : n = S.block.size + runBytes S.len) (u : Nat → Bool)
    (hu : ∀ i < 256, u i = (i == c.toNat || (decide (4 ≤ S.len) && i == S.len - 4) || S.inUse[i]!))
    (d : List UInt8) (hd : d = S.block.data.toList ++ Bzip2.Spec.Rle1.pair c S.len) :
    cur m sb so os bk ob (BitVec.ofNat 32 n) u
        ((List.replicate S.len c).foldl Crc.updateByte S.crc).toBitVec
        (blk ob.bytes bo S.block.size d) =
      cur m sb so os bk ob (BitVec.ofNat 32 (addPairToBlock S).block.size)
        (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec
        (blk ob.bytes bo S.block.size (addPairToBlock S).block.data.toList) := by
  rw [apb_size S c h.ch_eq, ← hn, (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c h.ch_eq).1,
    Bzip2.Proofs.Rle.Split.addPairToBlock_block S c h.ch_eq, ← hd]
  unfold cur
  rw [est_congr_u (fun i hi => (hu i hi).trans (apb_inUse S c h.ch_eq h.inUse_size i hi).symm)]

/-- The run, block by block: the entry block, the CRC loop (`crc_loop`), `bb23` (the flag of
`c`, `bzlib.c:223`, and the `switch`, `bzlib.c:224`), the case's block (`bb31`, `bb41`, `bb60`
or `bb88`) and the return block: `2 * state_in_len + 5` blocks. It ends in the Oracle's state. -/
theorem run_eq (h : Hyps E.glob m sb so bk bo os ob S c) (fuel : Nat) :
    (lifted E (fuel + (2 * S.len + 5)) (.mem sb so)).run m =
      .ok ((), cur m sb so os bk ob (BitVec.ofNat 32 (addPairToBlock S).block.size)
        (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec
        (blk ob.bytes bo S.block.size (addPairToBlock S).block.data.toList)) := by
  obtain ⟨tb, tof, ot, ht⟩ := h.table
  have hl1 := h.len_pos
  have hl2 := h.len_le
  have hn := h.nblock_lt
  have hc := c.toNat_lt
  have hloop := crc_loop E h ht (BitVec.ofNat 32 S.block.size) (fun i => S.inUse[i]!) S.len 0
    S.crc (by omega) (fuel + 1 + 1 + 1)
  have hdl := Bzip2.Proofs.Rle.Split.length_data S.block
  unfold lifted
  rw [show fuel + (2 * S.len + 5) = fuel + 1 + 1 + 1 + (2 * S.len + 1) + 1 by ring]
  conv_lhs => rw [← cur_start E h]
  -- `bzlib.c:219`
  rw [run_step_succ]
  simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, step, add_pair_to_block.bb, run_bind, gep_s h 92 (by norm_num) (by norm_num),
    load_ch h, run_pure, ch_byte, zero32]
  -- `bzlib.c:220-222`
  rw [hloop, cur_ob (bo := bo) (S := S)]
  -- `bzlib.c:223`, then the `switch` (`bzlib.c:224`)
  rcases (show S.len = 1 ∨ S.len = 2 ∨ S.len = 3 ∨ 4 ≤ S.len by omega) with hl | hl | hl | hl
  · -- `case 1`, `bzlib.c:225-227`
    have e1 : (BitVec.ofNat 32 S.len == 1) = true := by rw [hl]; decide
    have hr : runBytes S.len = 1 := by simp [runBytes, hl]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, run_step_succ, step, bb23, run_bind, gep_s h 128 (by norm_num) (by norm_num),
      gep_s h 92 (by norm_num) (by norm_num), load_ch h,
      toInt_setWidth64_ofNat32 c.toNat (by omega), gep_u h c.toNat hc, store_u h c.toNat hc,
      gep_s h 96 (by norm_num) (by norm_num), load_len h, e1, ↓reduceIte, run_pure,
      bb31, gep_s h 64 (by norm_num) (by norm_num), loadPtr_block h,
      gep_s h 108 (by norm_num) (by norm_num), load_nb h,
      gep_blk h S.block.size (by omega),
      store_blk h S.block.size S.block.data.toList hdl le_rfl (by omega) c,
      run_add_nsw (by rw [saddOverflow_one S.block.size (by omega)]; simp), ofNat_add_one32,
      store_nb h, bb144]
    rw [cur_final E h _ (by omega) _ (fun i _ => by simp [hl]) _
      (by simp [Bzip2.Spec.Rle1.pair, hl])]
  · -- `case 2`, `bzlib.c:228-231`
    have e1 : (BitVec.ofNat 32 S.len == 1) = false := by rw [hl]; decide
    have e2 : (BitVec.ofNat 32 S.len == 2) = true := by rw [hl]; decide
    have hr : runBytes S.len = 2 := by simp [runBytes, hl]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, run_step_succ, step, bb23, run_bind, gep_s h 128 (by norm_num) (by norm_num),
      gep_s h 92 (by norm_num) (by norm_num), load_ch h,
      toInt_setWidth64_ofNat32 c.toNat (by omega), gep_u h c.toNat hc, store_u h c.toNat hc,
      gep_s h 96 (by norm_num) (by norm_num), load_len h, e1, e2, Bool.false_eq_true,
      ↓reduceIte, run_pure,
      bb41, gep_s h 64 (by norm_num) (by norm_num), loadPtr_block h,
      gep_s h 108 (by norm_num) (by norm_num), load_nb h,
      gep_blk h S.block.size (by omega), gep_blk h (S.block.size + 1) (by omega),
      store_blk h S.block.size S.block.data.toList hdl le_rfl (by omega) c,
      store_blk h (S.block.size + 1) (S.block.data.toList ++ [c]) (by simp [hdl]) (by omega)
        (by omega) c,
      run_add_nsw (by rw [saddOverflow_one S.block.size (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1) (by omega)]; simp),
      ofNat_add_one32, store_nb h, bb144]
    rw [cur_final E h _ (by omega) _ (fun i _ => by simp [hl]) _
      (by simp [Bzip2.Spec.Rle1.pair, hl])]
  · -- `case 3`, `bzlib.c:232-236`
    have e1 : (BitVec.ofNat 32 S.len == 1) = false := by rw [hl]; decide
    have e2 : (BitVec.ofNat 32 S.len == 2) = false := by rw [hl]; decide
    have e3 : (BitVec.ofNat 32 S.len == 3) = true := by rw [hl]; decide
    have hr : runBytes S.len = 3 := by simp [runBytes, hl]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, run_step_succ, step, bb23, run_bind, gep_s h 128 (by norm_num) (by norm_num),
      gep_s h 92 (by norm_num) (by norm_num), load_ch h,
      toInt_setWidth64_ofNat32 c.toNat (by omega), gep_u h c.toNat hc, store_u h c.toNat hc,
      gep_s h 96 (by norm_num) (by norm_num), load_len h, e1, e2, e3, Bool.false_eq_true,
      ↓reduceIte, run_pure,
      bb60, gep_s h 64 (by norm_num) (by norm_num), loadPtr_block h,
      gep_s h 108 (by norm_num) (by norm_num), load_nb h,
      gep_blk h S.block.size (by omega), gep_blk h (S.block.size + 1) (by omega),
      gep_blk h (S.block.size + 1 + 1) (by omega),
      store_blk h S.block.size S.block.data.toList hdl le_rfl (by omega) c,
      store_blk h (S.block.size + 1) (S.block.data.toList ++ [c]) (by simp [hdl]) (by omega)
        (by omega) c,
      store_blk h (S.block.size + 1 + 1) (S.block.data.toList ++ [c] ++ [c]) (by simp [hdl])
        (by omega) (by omega) c,
      run_add_nsw (by rw [saddOverflow_one S.block.size (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1) (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1 + 1) (by omega)]; simp),
      ofNat_add_one32, store_nb h, bb144]
    rw [cur_final E h _ (by omega) _ (fun i _ => by simp [hl]) _
      (by simp [Bzip2.Spec.Rle1.pair, hl])]
  · -- `default`, `bzlib.c:237-245`
    have e1 : (BitVec.ofNat 32 S.len == (1 : BitVec 32)) = false := by
      rw [show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl,
        ofNat32_beq S.len 1 (by omega) (by omega)]
      simp; omega
    have e2 : (BitVec.ofNat 32 S.len == (2 : BitVec 32)) = false := by
      rw [show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
        ofNat32_beq S.len 2 (by omega) (by omega)]
      simp; omega
    have e3 : (BitVec.ofNat 32 S.len == (3 : BitVec 32)) = false := by
      rw [show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl,
        ofNat32_beq S.len 3 (by omega) (by omega)]
      simp; omega
    have hr : runBytes S.len = 5 := by simp [runBytes]; omega
    have hsub : ∀ m' : Mem, (sub true false (Bits.ofBitVec (BitVec.ofNat 32 S.len))
        (Bits.ofBitVec (4 : BitVec 32))).run m' =
        .ok (Bits.ofBitVec (BitVec.ofNat 32 (S.len - 4)), m') := fun m' => by
      rw [run_sub_nsw (by rw [ssubOverflow_four S.len hl (by omega)]; simp),
        ofNat_sub_four32 S.len hl]
    simp only [bits_simp, Bits.run_branch, Bits.run_index, Bits.run_switch, run_step_succ, step, bb23, run_bind, gep_s h 128 (by norm_num) (by norm_num),
      gep_s h 92 (by norm_num) (by norm_num), load_ch h,
      toInt_setWidth64_ofNat32 c.toNat (by omega), gep_u h c.toNat hc, store_u h c.toNat hc,
      gep_s h 96 (by norm_num) (by norm_num), load_len h, e1, e2, e3, Bool.false_eq_true,
      ↓reduceIte, run_pure,
      bb88, hsub, toInt_signExtend_ofNat32 (S.len - 4) (by omega),
      gep_u h (S.len - 4) (by omega), store_u h (S.len - 4) (by omega),
      gep_s h 64 (by norm_num) (by norm_num), loadPtr_block h,
      gep_s h 108 (by norm_num) (by norm_num), load_nb h,
      gep_blk h S.block.size (by omega), gep_blk h (S.block.size + 1) (by omega),
      gep_blk h (S.block.size + 1 + 1) (by omega), gep_blk h (S.block.size + 1 + 1 + 1) (by omega),
      gep_blk h (S.block.size + 1 + 1 + 1 + 1) (by omega),
      store_blk h S.block.size S.block.data.toList hdl le_rfl (by omega) c,
      store_blk h (S.block.size + 1) (S.block.data.toList ++ [c]) (by simp [hdl]) (by omega)
        (by omega) c,
      store_blk h (S.block.size + 1 + 1) (S.block.data.toList ++ [c] ++ [c]) (by simp [hdl])
        (by omega) (by omega) c,
      store_blk h (S.block.size + 1 + 1 + 1) (S.block.data.toList ++ [c] ++ [c] ++ [c])
        (by simp [hdl]) (by omega) (by omega) c,
      count_byte,
      store_blk h (S.block.size + 1 + 1 + 1 + 1)
        (S.block.data.toList ++ [c] ++ [c] ++ [c] ++ [c]) (by simp [hdl]) (by omega) (by omega)
        (UInt8.ofNat (S.len - 4)),
      run_add_nsw (by rw [saddOverflow_one S.block.size (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1) (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1 + 1) (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1 + 1 + 1) (by omega)]; simp),
      run_add_nsw (by rw [saddOverflow_one (S.block.size + 1 + 1 + 1 + 1) (by omega)]; simp),
      ofNat_add_one32, store_nb h, bb144]
    rw [cur_final E h _ (by omega) _ (fun i _ => by
        cases (i == S.len - 4) <;> cases (i == c.toNat) <;> simp [hl]) _
      (by simp [Bzip2.Spec.Rle1.pair, show ¬ S.len < 4 by omega])]

/-- Enough fuel for every call that meets `Hyps`: `2 * 255 + 5` blocks. -/
def fuelBound : Nat := 515

/-- **`add_pair_to_block` refines the Oracle (L2).** In any `Env`, for every call that meets
`Hyps` (`s` at byte `so` of the `EState`'s object `sb`, the block at byte `bo` of object `bk`,
the `EState` holding the Oracle state `S` with the run of `c`, `1 ≤ state_in_len ≤ 255`, pending,
`BZ2_crc32Table` holding the CRC table): with `k ≤ 515` blocks of fuel, or more, the lifted C
returns without undefined behaviour, and the only changes to memory are those of
`Oracle.Compress.Blocks.addPairToBlock S`: in the `EState`, `nblock`, `inUse[0 .. 255]` and
`blockCRC` hold its block's size, its flags and its CRC; in the block, `block[i]` holds its
block's byte `i` for `S.block.size ≤ i < (addPairToBlock S).block.size`. Every other byte of
every object is unchanged (`est` and `blk` keep them). -/
theorem add_pair_to_block_refines (h : Hyps E.glob m sb so bk bo os ob S c) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel, (lifted E (fuel + k) (.mem sb so)).run m =
      .ok ((), (m.set! sb { os with bytes := (est os.bytes so
          (BitVec.ofNat 32 (addPairToBlock S).block.size)
          (fun i => (addPairToBlock S).inUse[i]!) (addPairToBlock S).crc.toBitVec) }).set! bk
        { ob with bytes := blk ob.bytes bo S.block.size (addPairToBlock S).block.data.toList }) :=
  ⟨2 * S.len + 5, by have := h.len_le; unfold fuelBound; omega, run_eq E h⟩

/-- The Oracle's CRC fold is the Spec's (`Proofs.Crc.updateByte_eq_spec`, byte by byte). -/
theorem foldl_updateByte (bytes : List UInt8) (x : UInt32) :
    (bytes.foldl Crc.updateByte x).toBitVec =
      (bytes.map UInt8.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate x.toBitVec := by
  induction bytes generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Bzip2.Proofs.Crc.updateByte_eq_spec]

/-- **`add_pair_to_block` meets the Spec (L4).** With the hypotheses of
`add_pair_to_block_refines`: the call appends to the block (from `block[nblock]`) the bytes
`Spec.Rle1.pair c len`, what the Spec's RLE1 encoder writes for a run of `len` bytes `c`, and
`nblock` grows by their number; `blockCRC` becomes the Spec's bitwise CRC (`Spec.Crc.crcUpdate`)
of `len` more bytes `c`; the flags of `c`, and of `len - 4` when `len ≥ 4`, are set. Every other
byte is unchanged. It chains `add_pair_to_block_refines` with
`Proofs.Rle.Split.addPairToBlock_block`, `Proofs.Rle.Split.addPairToBlock_crc_inUse` and
`Proofs.Crc.updateByte_eq_spec`. -/
theorem add_pair_to_block_spec (h : Hyps E.glob m sb so bk bo os ob S c) :
    ∃ k, k ≤ fuelBound ∧ ∀ fuel, (lifted E (fuel + k) (.mem sb so)).run m =
      .ok ((), (m.set! sb { os with bytes := (est os.bytes so
          (BitVec.ofNat 32 (S.block.size + (Bzip2.Spec.Rle1.pair c S.len).length))
          (fun i => i == c.toNat || (decide (4 ≤ S.len) && i == S.len - 4) || S.inUse[i]!)
          ((List.replicate S.len c.toBitVec).foldl Bzip2.Spec.Crc.crcUpdate S.crc.toBitVec)) }).set!
        bk { ob with bytes := (blk ob.bytes bo S.block.size
          (S.block.data.toList ++ Bzip2.Spec.Rle1.pair c S.len)) }) := by
  obtain ⟨k, hk, hrun⟩ := add_pair_to_block_refines E h
  refine ⟨k, hk, fun fuel => ?_⟩
  rw [hrun fuel, apb_size S c h.ch_eq, pair_length,
    (Bzip2.Proofs.Rle.Split.addPairToBlock_crc_inUse S c h.ch_eq).1, foldl_updateByte,
    List.map_replicate, Bzip2.Proofs.Rle.Split.addPairToBlock_block S c h.ch_eq,
    est_congr_u (fun i hi => apb_inUse S c h.ch_eq h.inUse_size i hi)]

end

end Bzip2.Bridge.Fn.add_pair_to_block
