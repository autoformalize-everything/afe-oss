import fn.BZ2_compressBlock.Closed
import fn.BZ2_compressBlock.Finish
import fn.BZ2_hbCreateDecodeTables.Mem

/-! # The end of `BZ2_compressBlock`

From the test of `is_last_block` (`compress.c:657`) to the return. `finish_call` is the call of
`bsFinishWrite` (`compress.c:665`), and `run_end` covers both values of `is_last_block`.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32)
open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Stream.Compress.Block (closeBlock)
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (WF view)

section
variable {E : Env} {L : Layout} {s : State} {m : Mem} {os ob : Obj} {p : Phase}

/-- The address of a field of the state. -/
theorem field_gep (hs : m[L.state.block]? = some os) (hr : Region L.state 8 55768 os) (d : Nat)
    (hd : d ≤ 55768) :
    (gep L.state.ptr [(d : Int)]).run m = .ok (.mem L.state.block (L.state.offset + d : Nat), m) := by
  have := hr.fits
  have e := run_gep (o := (L.state.offset : Int)) (ds := [(d : Int)]) hs hr.live
    (by simp [inbounds]; omega)
  simpa [BZ2_bzCompressEnd.Address.ptr] using e

/-- The load of a 32-bit field of the state. -/
theorem field_load (hs : m[L.state.block]? = some os) (hr : Region L.state 8 55768 os)
    (d al : Nat) (hd : d + 4 ≤ 55768) (ha : al ∣ 8) (ha' : al ∣ d) {v : BitVec 32}
    (hv : readBytes os.bytes (L.state.offset + d) 4 = encode 32 v) :
    (load 32 (.mem L.state.block (L.state.offset + d : Nat)) al).run m =
      .ok (Bits.ofBitVec v, m) := by
  have := hr.fits
  have h8 := hr.aligned
  apply run_load hs hr.live (by omega) (by simp; omega)
  · have : al ∣ L.state.offset + d :=
      (Nat.dvd_add_right (ha.trans (Nat.dvd_of_mod_eq_zero h8))).mpr ha'
    exact_mod_cast Nat.mod_eq_zero_of_dvd this
  · rw [Int.toNat_natCast]
    simp only [Nat.reduceDiv, hv]
    exact decode_encode32 v

end

section
variable {E : Env} {L : Layout} {s : State} {m : Mem}

/-- A shift by at least the live bits leaves no bit of the buffer. -/
theorem shifted_out {buff : BitVec 32} {live n : Nat} (h : buff.toNat % 2 ^ (32 - live) = 0)
    (hn : live ≤ n) : buff <<< n = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
  obtain ⟨d, hd⟩ : ∃ d, 32 - live + n = 32 + d := ⟨32 - live + n - 32, by omega⟩
  rw [hq, show 2 ^ (32 - live) * q * 2 ^ n = 2 ^ 32 * (2 ^ d * q) by
    rw [Nat.mul_right_comm, ← Nat.pow_add, hd, Nat.pow_add, Nat.mul_assoc]]
  simp

/-- The trailer is 80 bits (`compress.c:659-662`). -/
theorem trailer_bits {s : State} (hw : WF (body s).1) :
    (closingWriter s true).bitLen = (body s).1.bitLen + 80 := by
  have w1 := Bzip2.Proofs.Compress.Writer.writes_writeBytes
    #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90] _ hw
  have w2 := (Bzip2.Proofs.Compress.Writer.writes_writeUInt32 (combined s) _ w1.1).2
  have l1 := congrArg List.length w1.2
  have l2 := congrArg List.length w2
  rw [List.length_append, view_length, view_length] at l1 l2
  simp only [List.flatMap_cons, List.flatMap_nil, List.length_append, bsW.length_written,
    List.length_nil] at l1 l2
  simp only [closingWriter, ↓reduceIte]
  omega

/-- `bsFinishWrite (s)` (`compress.c:665`). -/
theorem finish_call (hc : bsFinishWrite.Spec E (E.call "bsFinishWrite")) {k : Nat}
    (h : Inv s) (hwf : WF (body s).1) (a : At E L s m (closingWriter s true) k) :
    ∃ m', (E.call "bsFinishWrite" [.ptr L.state.ptr]).run m = .ok (.void, m') ∧
      Wrote L s m m' ∧ (∃ os ob, Closed E.glob L s true m' os ob) := by
  obtain ⟨hs, os, ob, Z, buff, live, r, -⟩ := a
  have x : Writing L s os.bytes ob.bytes (closingWriter s true) Z buff live := r.contents
  have hyp1 := r.bsW_hyps h (last := true) List.prefix_rfl (n := 1) (v := 0) (by omega)
    (by omega) (by decide)
  have room := h.prefix_room (last := true) (w := closingWriter s true) List.prefix_rfl
  rw [← x.writer, writer_length] at room
  have hem : 8 * bsFinishWrite.emitted live = live + (8 - live % 8) % 8 :=
    bsFinishWrite.eight_emitted live
  have hyp : bsFinishWrite.Hyps m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff
      live := {
    layout := hyp1
    room := by unfold Layout.z; have := r.broom.fits; omega
    count := by omega }
  obtain ⟨y, m', hrun, post⟩ := hc _ m (by unfold StackRoom at *; omega)
    ⟨_, _, _, _, _, _, _, _, _, rfl, hyp⟩
  obtain ⟨rfl, rfl⟩ := post _ _ _ _ _ _ _ _ _ rfl hyp
  have hltS := bsW.lt_size_of_get? r.state
  have hltB := bsW.lt_size_of_get? r.block
  have hne := r.apart.arrays
  have hs' : L.state.offset + 668 ≤ os.bytes.size := by have := r.sroom.fits; omega
  have fin : bsFinishWrite.finalZ Z buff live = Z ++ bsW.topBytes buff (bsFinishWrite.emitted live) :=
    bsFinishWrite.finish_writer Z buff live x.buffer.bound x.buffer.low
  have hfl : (bsFinishWrite.finalZ Z buff live).length = Z.length + bsFinishWrite.emitted live := by
    rw [fin, List.length_append, bsW.length_topBytes]
  have gS : (bsFinishWrite.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff
      live)[L.state.block]? = some { os with bytes := (bsW.est os.bytes L.state.offset
        (BitVec.ofNat 32 (bsFinishWrite.finalZ Z buff live).length)
        (buff <<< (8 * bsFinishWrite.emitted live))
        (BitVec.ofInt 32 ((live : Int) - ((8 * bsFinishWrite.emitted live : Nat) : Int)))) } := by
    simp only [bsFinishWrite.after, Array.set!]
    rw [Array.getElem?_setIfInBounds_ne hne]
    simp [hltS]
  have gB : (bsFinishWrite.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff
      live)[L.arr2.block]? = some { ob with bytes := (bsW.zbk ob.bytes (L.z s) Z.length
        (bsFinishWrite.finalZ Z buff live)) } := by
    simp [bsFinishWrite.after, Array.set!, hltB]
  have gO (b : Nat) (h1 : b ≠ L.state.block) (h2 : b ≠ L.arr2.block) :
      (bsFinishWrite.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff
        live)[b]? = m[b]? := by
    simp only [bsFinishWrite.after, Array.set!, Array.getElem?_setIfInBounds_ne (Ne.symm h1),
      Array.getElem?_setIfInBounds_ne (Ne.symm h2)]
  have hw : Wrote L s m (bsFinishWrite.after m L.state.block L.state.offset L.arr2.block (L.z s) os
      ob Z buff live) := {
    size := by simp [bsFinishWrite.after]
    other := gO
    state := fun o ho => by
      rw [r.state] at ho; cases ho
      refine ⟨_, gS, by simp, fun i h1 h2 => ?_⟩
      by_cases hi : i < os.bytes.size
      · rw [bsW.est_get! hi, bsW.estByte, ite_neg h1, ite_neg (by omega), ite_neg (by omega)]
      · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]
    block := fun o ho => by
      rw [r.block] at ho; cases ho
      refine ⟨_, gB, by simp, fun i h1 => ?_⟩
      by_cases hi : i < ob.bytes.size
      · rw [bsW.zbk_get! hi, bsW.zbkByte, ite_neg (by omega)]
      · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi]
    tail := fun o1 o2 n e1 e2 c => by
      rw [r.state] at e1
      rw [r.block] at e2
      cases e1
      cases e2
      have hct := hyp.count
      have hn : n = Z.length := c.unique ⟨by omega, x.numZ⟩
      refine ⟨_, _, _, gS, gB, ⟨by omega, bsW.readBytes_est_nz (by omega)⟩, by omega,
        fun i h1 => ?_⟩
      by_cases hi : i < ob.bytes.size
      · rw [bsW.zbk_get! hi, bsW.zbkByte, ite_neg (by omega)]
      · rw [getElem!_neg _ i (by simpa using hi), getElem!_neg _ i hi] }
  have keep (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 116 ∨ (120 ≤ d ∧ d + n ≤ 640) ∨ 648 ≤ d) (nz bb bl : BitVec 32) :
      readBytes (bsW.est os.bytes L.state.offset nz bb bl) (L.state.offset + d) n =
        readBytes os.bytes (L.state.offset + d) n :=
    writerRead hs' d n hn hd
  have hz : (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
      true).zbits.data.toList = bsFinishWrite.finalZ Z buff live := by
    rw [closing_eq]
    simp only [↓reduceIte, bsFinishWrite.finalZ, x.writer]
  have hsz : (closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl
      true).zbits.size = (bsFinishWrite.finalZ Z buff live).length := by
    rw [← hz]; simp
  refine ⟨_, hrun, hw, ⟨_, _, ({
    others := r.others.frame r.apart gO
    state := gS
    block := gB
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by simp [r.sroom.fits]⟩
    broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by simp [r.broom.fits]⟩
    fixed := by
      rw [closed_crc]
      exact Fixed.frame r.fixed (fun d n hn hd => keep d n hn (by omega) _ _ _)
    nblock := (keep 108 4 (by decide) (by decide) _ _ _).trans r.nblock
    ptr := (keep 80 8 (by decide) (by decide) _ _ _).trans x.ptr
    numZ := by rw [hsz]; exact bsW.readBytes_est_nz (by omega)
    data := by
      rw [hsz, hz]
      intro i hi
      have hr : L.z s + i < ob.bytes.size := by
        have := hyp.room
        omega
      rw [bsW.zbk_get! hr, bsW.zbkByte]
      split
      · rw [Nat.add_sub_cancel_left]
      · have hi' : i < Z.length := by omega
        rw [x.data i hi', fin, getElem!_pos Z i hi',
          getElem!_pos (Z ++ _) i (by rw [List.length_append]; omega), List.getElem_append_left hi']
    bits := fun h => absurd h (by decide)
    drained := fun _ => by
      refine ⟨(8 - live % 8) % 8, by omega, ?_, ?_, ?_⟩
      · rw [← shifted_out x.buffer.low (show live ≤ 8 * bsFinishWrite.emitted live by omega)]
        exact bsW.readBytes_est_bb (by omega)
      · rw [show -(((8 - live % 8) % 8 : Nat) : Int) =
          (live : Int) - ((8 * bsFinishWrite.emitted live : Nat) : Int) by omega]
        exact bsW.readBytes_est_bl (by omega)
      · rw [hsz, hfl, plain_bits hwf]
        have e1 := congrArg BitWriter.bitLen x.writer
        rw [writer_length] at e1
        have e2 := trailer_bits hwf
        omega } : Closed _ _ _ _ _ _ _)⟩⟩

/-- **From `compress.c:657` to the return**, for either value of `is_last_block`: with the body
written, the function returns within four blocks and leaves `Closed`. -/
theorem run_end (hq : L.verbosity.toInt < 2) (h : Inv s)
    (hc : bsPutUChar.Spec E (E.call "bsPutUChar")) (hu : PutUInt32 E (E.call "bsPutUInt32"))
    (hf : bsFinishWrite.Spec E (E.call "bsFinishWrite"))
    (a : At E L s m (body s).1 (body s).2) (v : BitVec 8) :
    ∃ m', Wrote L s m m' ∧ (∃ os ob, Closed E.glob L s (v != 0) m' os ob) ∧
      ∀ fuel, (Step.run (step E) (fuel + 4) (.bb69 L.state.ptr (Bits.ofBitVec v))).run m =
        .ok ((), m') := by
  by_cases hv : v = 0
  · subst hv
    exact ⟨m, Wrote.refl L s m, closed_plain a, fun fuel => nonfinal_return E _ m (fuel + 2)⟩
  · have hb : (v != 0) = true := by simpa using hv
    rw [hb]
    have hcl : closingWriter s true = Bzip2.Oracle.Compress.Stream.writeUInt32
        (Bzip2.Oracle.Compress.Stream.writeBytes (body s).1 #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90])
        (combined s) := by simp only [closingWriter, ↓reduceIte]
    have hw := (Bzip2.Proofs.Compress.Writer.writes_writeBytes
      #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90] _ a.wf).1
    have hp : view (Bzip2.Oracle.Compress.Stream.writeBytes (body s).1
        #[0x17, 0x72, 0x45, 0x38, 0x50, 0x90]) <+: view (closingWriter s true) := by
      rw [hcl]; exact prefix_uint hw _
    obtain ⟨m1, m2, m3, m4, m5, m6, r1, r2, r3, r4, r5, r6, a6, k6⟩ :=
      put6 hc a h 0x17 0x72 0x45 0x38 0x50 0x90 hp
    obtain ⟨m7, r7, a7, k7⟩ := putUInt32_call hu a6 h (last := true) (combined s)
      (by rw [hcl])
    rw [← hcl] at a7
    obtain ⟨m8, r8, k8, c8⟩ := finish_call hf h a.wf a7
    obtain ⟨-, os6, ob6, Z6, b6, l6, rep6, -⟩ := a6
    obtain ⟨-, os7, ob7, Z7, b7, l7, rep7, -⟩ := a7
    have g6 := field_gep rep6.state rep6.sroom 652 (by decide)
    have l6 := field_load rep6.state rep6.sroom 652 4 (by decide) (by decide) (by decide)
      rep6.fixed.combined
    have g7 := field_gep rep7.state rep7.sroom 656 (by decide)
    have l7 := field_load rep7.state rep7.sroom 656 8 (by decide) (by decide) (by decide)
      rep7.fixed.verbosity
    have hs : BitVec.sle (2 : BitVec 32) L.verbosity = false := by simp [BitVec.sle, hq]
    refine ⟨m8, (k6.trans k7).trans k8, c8, fun fuel => ?_⟩
    have e69 : (Step.run (step E) (fuel + 3 + 1) (.bb69 L.state.ptr (Bits.ofBitVec v))).run m =
        (Step.run (step E) (fuel + 3) (.bb71 L.state.ptr)).run m := by
      rw [run_step_succ]
      simp only [step, bb69, bits_simp, Bits.run_branch, run_bind, hb, ↓reduceIte, run_pure]
    rw [show fuel + 4 = fuel + 3 + 1 by rfl, e69, show fuel + 3 = fuel + 2 + 1 by rfl, run_step_succ]
    simp only [bsPutUChar.callArgs] at r1 r2 r3 r4 r5 r6
    have e : (bb71 E L.state.ptr).run m = .ok (.jump (.bb82 L.state.ptr), m7) := by
      unfold bb71
      simp only [run_bind]
      erw [r1]; dsimp only
      erw [r2]; dsimp only
      erw [r3]; dsimp only
      erw [r4]; dsimp only
      erw [r5]; dsimp only
      erw [r6]; dsimp only
      erw [g6]; dsimp only
      erw [l6]; dsimp only
      erw [r7]; dsimp only
      erw [g7]; dsimp only
      erw [l7]
      simp only [bits_simp, Bits.run_branch, hs]
      rfl
    simp only [step, e]
    exact final_return E _ m7 m8 .void fuel r8

end

end Bzip2.Bridge.Fn.BZ2_compressBlock
