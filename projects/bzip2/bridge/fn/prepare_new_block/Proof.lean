import fn.prepare_new_block.Lifted
import fn.prepare_new_block.Layout

/-!
# `prepare_new_block` refines the Oracle's `State.prepareNewBlock`

`prepare_new_block (s)` (`bzlib.c:116-126`) runs in `fuelBound = 515` blocks: the entry block
`bb` (the four stores of `bzlib.c:120-123`), the loop head `bb4` and body `bb6` 256 times
(`bzlib.c:124`), the head once more, and `bb12` (`s->blockNo++`, `bzlib.c:125`).

`prepare_new_block_refines`: on a memory that meets `Hyps` for the Oracle state `S`, the run
returns and leaves `after m sb so os S.prepareNewBlock`, the memory `m` with the `EState`'s six
fields holding those of `S.prepareNewBlock` and every other byte as it was.
-/

namespace Bzip2.Bridge.Fn.prepare_new_block

open Bzip2.Bridge
open Bzip2.Oracle Bzip2.Oracle.Stream.Compress

/-- The blocks a run takes: `bb`, then `bb4` and `bb6` 256 times, then `bb4` and `bb12`. -/
def fuelBound : Nat := 515

theorem zero32 : (0 : BitVec 32) = BitVec.ofNat 32 0 := rfl

theorem c256 : (256 : BitVec 32) = BitVec.ofNat 32 256 := rfl

/-- `BZ_INITIALISE_CRC` (`bzlib_private.h:157-160`) stores `0xffffffff`, the Oracle's
`Crc.init`. -/
theorem crc_init : BitVec.ofInt 32 (-1) = Crc.init.toBitVec := by decide

/-- The `EState`'s bytes after the entry block: `nblock`, `numZ` and `state_out_pos` 0,
`blockCRC` `0xffffffff` (`bzlib.c:120-123`). -/
def entryBytes (bs : Array Byte) (so : Nat) : Array Byte :=
  writeBytes (writeBytes (writeBytes (writeBytes bs (so + 108) (encode 32 0)) (so + 116)
    (encode 32 0)) (so + 120) (encode 32 0)) (so + 648) (encode 32 (BitVec.ofInt 32 (-1)))

@[simp] theorem entryBytes_size (bs : Array Byte) (so : Nat) :
    (entryBytes bs so).size = bs.size := by
  simp [entryBytes, writeBytes_size]

/-! ## What `State.prepareNewBlock` sets -/

section oracle
variable (S : State)

@[simp] theorem pnb_nblock : S.prepareNewBlock.rl.block.size = 0 := rfl
@[simp] theorem pnb_numZ : S.prepareNewBlock.zbits.size = 0 := rfl
@[simp] theorem pnb_outPos : S.prepareNewBlock.stateOutPos = 0 := rfl
@[simp] theorem pnb_crc : S.prepareNewBlock.rl.crc = Crc.init := rfl
@[simp] theorem pnb_blockNo : S.prepareNewBlock.blockNo = S.blockNo + 1 := rfl
theorem pnb_inUse (i : Nat) (hi : i < 256) : S.prepareNewBlock.rl.inUse[i]! = false := by
  simp [State.prepareNewBlock, Compress.Blocks.State.next, getElem!_pos, hi]

end oracle

section
variable {m : Mem} {sb so : Nat} {os : Obj} {S : State}
variable (E : Env)

/-! ## The blocks -/

/-- The entry block `bb` (`bzlib.c:120-123`). -/
theorem run_bb (h : Hyps m sb so os S) :
    (step E (.bb (.mem sb so))).run (cur m sb os os.bytes) =
      .ok (.jump (.bb4 (Bits.ofBitVec (BitVec.ofNat 32 0)) (.mem sb so)),
        cur m sb os (entryBytes os.bytes so)) := by
  have hs := h.s_size
  have ha := h.s_align
  simp (disch := first | rfl | omega | (simp [writeBytes_size]; done) |
      (simp [inbounds]; omega) | (simp; omega)) only
    [step, bb, run_bind, run_pure, gep_cur h, store_cur h, List.sum_cons, List.sum_nil,
      add_zero]
  rw [show ((so : Int) + 108).toNat = so + 108 by omega,
    show ((so : Int) + 116).toNat = so + 116 by omega,
    show ((so : Int) + 120).toNat = so + 120 by omega,
    show ((so : Int) + 648).toNat = so + 648 by omega]
  rfl

/-- The loop `for (i = 0; i < 256; i++) s->inUse[i] = False` (`bzlib.c:124`): from its head
`bb4` with `i = j` and `inUse[0 .. j-1]` cleared, the run reaches its exit `bb12` with all 256
cleared, having spent `2 * (256 - j) + 1` blocks. -/
theorem loop (h : Hyps m sb so os S) {B : Array Byte} (hB : B.size = os.bytes.size) :
    ∀ r j, j + r = 256 → ∀ fuel,
      (Step.run (step E) (fuel + (2 * r + 1)) (.bb4 (Bits.ofBitVec (BitVec.ofNat 32 j))
          (.mem sb so))).run (cur m sb os (zeroed B so j)) =
        (Step.run (step E) fuel (.bb12 (.mem sb so))).run (cur m sb os (zeroed B so 256)) := by
  have hs := h.s_size
  have ha := h.s_align
  intro r
  induction r with
  | zero =>
    intro j hj fuel
    rw [Nat.add_zero] at hj
    subst hj
    rw [show fuel + (2 * 0 + 1) = fuel + 1 by rfl, run_step_succ]
    simp only [bits_simp, Bits.run_branch, step, bb4, run_bind, c256,
      slt_ofNat32 256 256 (by omega) (by omega), lt_irrefl, decide_false, Bool.false_eq_true,
      ↓reduceIte, run_pure]
  | succ r ih =>
    intro j hj fuel
    have hj' : j < 256 := by omega
    rw [show fuel + (2 * (r + 1) + 1) = fuel + (2 * r + 1) + 1 + 1 by omega, run_step_succ]
    simp only [bits_simp, Bits.run_branch, step, bb4, run_bind, c256,
      slt_ofNat32 j 256 (by omega) (by omega), hj', decide_true, ↓reduceIte, run_pure]
    rw [run_step_succ]
    simp (disch := first | rfl | omega | (simp [inbounds]; omega) | (simp; omega)) only
      [bits_simp, Bits.run_index, step, bb6, run_bind, run_pure,
        gep_cur h (B := zeroed B so j) (by simpa using hB),
        store_cur h (B := zeroed B so j) (by simpa using hB), List.sum_cons, List.sum_nil, add_zero,
        toInt_signExtend_ofNat32 j (by omega),
        run_add_nsw (by rw [saddOverflow_one j (by omega)]; simp), ofNat_add_one32,
        write_zeroed _ rfl]
    exact ih (j + 1) (by omega) fuel

/-- The exit block `bb12`, `s->blockNo++` (`bzlib.c:125`). -/
theorem run_bb12 (h : Hyps m sb so os S) :
    (step E (.bb12 (.mem sb so))).run (cur m sb os (zeroed (entryBytes os.bytes so) so 256)) =
      .ok (.ret (), cur m sb os (writeBytes (zeroed (entryBytes os.bytes so) so 256) (so + 660)
        (encode 32 (BitVec.ofNat 32 (S.blockNo + 1))))) := by
  have hs := h.s_size
  have ha := h.s_align
  have hr : readBytes (entryBytes os.bytes so) (so + 660) 4 = readBytes os.bytes (so + 660) 4 :=
    readBytes_congr _ _ _ _ (by simp; omega) (by omega) fun i hi => by
      rw [entryBytes, writeBytes_get! _ _ _ _ (by simp [writeBytes_size]; omega),
        writeBytes_get! _ _ _ _ (by simp [writeBytes_size]; omega),
        writeBytes_get! _ _ _ _ (by simp [writeBytes_size]; omega),
        writeBytes_get! _ _ _ _ (by omega)]
      simp only [encode32_length]
      rw [ite_neg (by omega), ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]
  simp (disch := first | rfl | omega | (simp [inbounds]; omega) | (simp; omega)) only
    [step, bb12, run_bind, run_pure, gep_cur h (by simp : (zeroed (entryBytes os.bytes so) so
      256).size = os.bytes.size), List.sum_cons, List.sum_nil, add_zero,
      load_blockNo h (entryBytes_size os.bytes so) hr,
      run_add_nsw (by rw [saddOverflow_one S.blockNo h.blockNo_lt]; simp), ofNat_add_one32,
      store_cur h (by simp : (zeroed (entryBytes os.bytes so) so 256).size = os.bytes.size)]
  rw [show ((so : Int) + 660).toNat = so + 660 by omega]

/-! ## The memory it leaves -/

/-- The bytes the run leaves are `est os.bytes so S.prepareNewBlock`. -/
theorem final_bytes (h : Hyps m sb so os S) :
    writeBytes (zeroed (entryBytes os.bytes so) so 256) (so + 660)
        (encode 32 (BitVec.ofNat 32 (S.blockNo + 1))) = est os.bytes so S.prepareNewBlock := by
  have hs := h.s_size
  apply ext!
  · simp [writeBytes_size]
  · intro p hp
    have hp' : p < os.bytes.size := by simpa [writeBytes_size] using hp
    have hw : ∀ (bs : Array Byte), bs.size = os.bytes.size → ∀ o (v : BitVec 32),
        (writeBytes bs o (encode 32 v))[p]! =
          if o ≤ p ∧ p < o + 4 then fieldByte o v p else bs[p]! := by
      intro bs hb o v
      rw [writeBytes_get! _ _ _ _ (by omega), encode32_length]
      by_cases hc : o ≤ p ∧ p < o + 4
      · rw [ite_pos hc, ite_pos hc, encode32_get! _ _ (by omega), fieldByte]
      · rw [ite_neg hc, ite_neg hc]
    simp only [entryBytes]
    rw [hw _ (by simp [writeBytes_size]) _ _, zeroed_get! (by simp [writeBytes_size]; omega),
      hw _ (by simp [writeBytes_size]) _ _, hw _ (by simp [writeBytes_size]) _ _,
      hw _ (by simp [writeBytes_size]) _ _, hw _ rfl _ _, est_get! hp', estByte]
    simp only [pnb_nblock, pnb_numZ, pnb_outPos, pnb_crc, pnb_blockNo, ← crc_init]
    by_cases c1 : so + 660 ≤ p ∧ p < so + 660 + 4
    · rw [ite_pos c1, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
    rw [ite_neg c1]
    by_cases c2 : so + 128 ≤ p ∧ p < so + 128 + 256
    · rw [ite_pos c2, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_pos (by omega), pnb_inUse S _ (by omega)]
      rfl
    rw [ite_neg c2]
    by_cases c3 : so + 648 ≤ p ∧ p < so + 648 + 4
    · rw [ite_pos c3, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
        ite_neg (by omega), ite_pos (by omega)]
    rw [ite_neg c3]
    by_cases c4 : so + 120 ≤ p ∧ p < so + 120 + 4
    · rw [ite_pos c4, ite_neg (by omega), ite_neg (by omega), ite_pos (by omega)]
      rfl
    rw [ite_neg c4]
    by_cases c5 : so + 116 ≤ p ∧ p < so + 116 + 4
    · rw [ite_pos c5, ite_neg (by omega), ite_pos (by omega)]
      rfl
    rw [ite_neg c5]
    by_cases c6 : so + 108 ≤ p ∧ p < so + 108 + 4
    · rw [ite_pos c6, ite_pos (by omega), zero32]
    rw [ite_neg c6, ite_neg (by omega), ite_neg (by omega), ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

/-! ## The theorem -/

/-- **`prepare_new_block` refines the Oracle's `State.prepareNewBlock`.** In any `Env` `E`, from
a memory `m` with room for the function's stack objects (it has none) and an `EState` at byte
`so` of object `sb` (`os = m[sb]`) whose `blockNo` holds `S.blockNo` for the Oracle state `S`
(`Hyps`), the run of `prepare_new_block (s)` with `fuelBound = 515` blocks of fuel, or more,
returns, with no undefined behaviour, and leaves `after m sb so os S.prepareNewBlock`: `m` with
`nblock`, `numZ`, `state_out_pos`, `inUse[0 .. 255]`, `blockCRC` and `blockNo` holding those of
the Oracle's `S.prepareNewBlock` (its block's size, the size of its `zbits`, its `stateOutPos`,
its flags, its CRC and its block number), every other byte of every object as it was. -/
theorem prepare_new_block_refines (E : Env) {m : Mem} {sb so : Nat} {os : Obj} {S : State}
    (_hroom : StackRoom E m 0) (h : Hyps m sb so os S) (fuel : Nat) :
    (lifted E (fuel + fuelBound) (.mem sb so)).run m =
      .ok ((), after m sb so os S.prepareNewBlock) := by
  unfold lifted
  conv_lhs => rw [← cur_self h]
  rw [show fuel + fuelBound = (fuel + 1) + (2 * 256 + 1) + 1 by rfl, run_step_succ,
    run_bb E h, ← zeroed_zero (bs := entryBytes os.bytes so) (so := so)]
  simp only
  rw [loop E h (entryBytes_size os.bytes so) 256 0 rfl (fuel + 1), run_step_succ, run_bb12 E h]
  simp only [cur, after, final_bytes h]

end

end Bzip2.Bridge.Fn.prepare_new_block
