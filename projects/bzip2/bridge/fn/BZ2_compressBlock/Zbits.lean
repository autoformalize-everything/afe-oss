import fn.BZ2_compressBlock.Entry
import Bzip2.Bridge.Proofs.Ops
import fn.BZ2_hbCreateDecodeTables.Mem

/-! # Installing the output pointer

The block at `compress.c:619-623` computes `zbits` from `arr2` and `nblock`,
stores it in EState, then selects the optional first-block header.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Bridge
open Bzip2.Bridge.Fn.BZ2_hbCreateDecodeTables (decode_encode32 slt_ofNat32)

private theorem index_block (j : Nat) (hj : j < 2 ^ 31) (m : Mem) :
    (Bits.index ((Bits.ofBitVec (BitVec.ofNat 32 j)).signExtend 64)).run m =
      .ok ((j : Int), m) := by
  rw [Bits.signExtend_ofBitVec, Bits.run_index]
  congr 2
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]

/-- The exact state-object update made by the `zbits` store. -/
def installZbits (m : Mem) (L : Layout) (s : Bzip2.Oracle.Stream.Compress.State)
    (os : Obj) : Mem :=
  m.set! L.state.block { os with bytes :=
    (writeBytes os.bytes (L.state.offset + 80)
      (encodePtr (.mem L.arr2.block (L.z s)))) }

/-- The zbits pointer store leaves every state field outside bytes 80–87 intact.
This is the frame fact needed to resume the payload and trailer proofs after `bb43`. -/
theorem installZbits_read {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {os : Obj} (hsize : L.state.offset + 55768 ≤ os.bytes.size)
    (d n : Nat) (hbound : d + n ≤ 55768)
    (hdisj : d + n ≤ 80 ∨ 88 ≤ d) :
    readBytes (writeBytes os.bytes (L.state.offset + 80)
      (encodePtr (.mem L.arr2.block (L.z s)))) (L.state.offset + d) n =
      readBytes os.bytes (L.state.offset + d) n := by
  apply bsW.readBytes_congr
  · rw [bsW.writeBytes_size]
    omega
  · omega
  · intro i hi
    rw [bsW.writeBytes_get! os.bytes _ _ _ (by omega)]
    rw [ite_neg]
    simp [encodePtr] at *
    omega

/-- Installing `zbits` preserves every fixed EState field. The header,
payload, and trailer paths can use the same field representation after `bb43`. -/
theorem installZbits_fixed {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {os : Obj} (f : Fixed L s os.bytes)
    (hsize : L.state.offset + 55768 ≤ os.bytes.size) :
    Fixed L s (writeBytes os.bytes (L.state.offset + 80)
      (encodePtr (.mem L.arr2.block (L.z s)))) := by
  have keep (d n : Nat) (hn : d + n ≤ 55768)
      (hd : d + n ≤ 80 ∨ 88 ≤ d) :
      readBytes (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) (L.state.offset + d) n =
        readBytes os.bytes (L.state.offset + d) n :=
    installZbits_read hsize d n hn hd
  constructor <;> simp (disch := decide) only [keep]
  · exact f.back
  · exact f.mode
  · exact f.state
  · exact f.expect
  · exact f.arr1
  · exact f.arr2
  · exact f.ftab
  · exact f.ptr
  · exact f.block
  · exact f.mtfv
  · exact f.factor
  · exact f.ch
  · exact f.len
  · exact f.limit
  · exact f.pos
  · exact f.combined
  · exact f.verbosity
  · exact f.number
  · exact f.level

/-- The block length used by `bb60` survives installation of `zbits`. -/
theorem installZbits_nblock {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) :
    readBytes (writeBytes os.bytes (L.state.offset + 80)
      (encodePtr (.mem L.arr2.block (L.z s)))) (L.state.offset + 108) 4 =
      encode 32 (BitVec.ofNat 32 s.rl.block.size) := by
  rw [installZbits_read r.sroom.fits 108 4 (by decide) (by decide)]
  exact r.nblock

/-- The pointer store leaves the input representation available for the
first-block header and the subsequent block writers. -/
theorem installZbits_input {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj}
    (r : Rep E.glob L s m os ob) (hi : s.outputting = false) :
    Input L s
      (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) ob.bytes := by
  let a := writeBytes os.bytes (L.state.offset + 80)
    (encodePtr (.mem L.arr2.block (L.z s)))
  have x := r.input hi
  have hf := r.sroom.fits
  have keep (d n : Nat) (hn : d + n ≤ 55768) (hd : d + n ≤ 80 ∨ 88 ≤ d) :
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    installZbits_read hf d n hn hd
  refine {
    numZ := (keep 116 4 (by decide) (by decide)).trans x.numZ
    crc := (keep 648 4 (by decide) (by decide)).trans x.crc
    flags := ?_
    data := x.data
    bits := ?_ }
  · intro i hi'
    change a[L.state.offset + 128 + i]! = _
    rw [bsW.writeBytes_get! _ _ _ _ (by omega)]
    rw [ite_eq_right (by simp [encodePtr]; omega)]
    exact x.flags i hi'
  · intro hn
    obtain ⟨buff, live, hb, hw⟩ := x.bits hn
    exact ⟨buff, live,
      ⟨(keep 640 4 (by decide) (by decide)).trans hb.buff_bytes,
       (keep 644 4 (by decide) (by decide)).trans hb.live_bytes,
       hb.bound, hb.low⟩, hw⟩

/-- The `zbits` pointer store leaves the four other objects, including the
coding table's memory witness, unchanged. -/
theorem installZbits_others {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) :
    Others E.glob L s.level (installZbits m L s os) := by
  have hkeep (i : Nat) (hne : i ≠ L.state.block) :
      (installZbits m L s os)[i]? = m[i]? := by
    simp only [installZbits, Array.set!, Array.getElem?_setIfInBounds_ne hne.symm]
  obtain ⟨t, ht⟩ := r.others.table
  refine ⟨?_, ?_, ?_, t, { ht with obj := ?_ }⟩
  · rw [hkeep _ (r.apart.other L.stream.block (by simp)).1]
    exact r.others.stream
  · rw [hkeep _ (r.apart.other L.arr1.block (by simp)).1]
    exact r.others.arr1
  · rw [hkeep _ (r.apart.other L.ftab.block (by simp)).1]
    exact r.others.ftab
  · rw [hkeep _ (r.apart.other L.table.block (by simp)).1]
    exact ht.obj

/-- The pointer store keeps the state object live, writable, aligned and
large enough for all subsequent EState field accesses. -/
theorem installZbits_region {L : Layout} {s : Bzip2.Oracle.Stream.Compress.State}
    {os : Obj} (hr : Region L.state 8 55768 os) :
    Region L.state 8 55768
      { os with bytes := (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) } := by
  exact ⟨hr.live, hr.writable, hr.aligned,
    by simpa only [bsW.writeBytes_size] using hr.fits⟩

/-- The store replaces precisely the EState object and leaves arr2 in place. -/
theorem installZbits_objects {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) :
    (installZbits m L s os)[L.state.block]? =
      some { os with bytes := (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) } ∧
    (installZbits m L s os)[L.arr2.block]? = some ob := by
  constructor
  · have hb := bsW.lt_size_of_get? r.state
    simp [installZbits, Array.set!, hb]
  · simpa only [installZbits, Array.set!,
      Array.getElem?_setIfInBounds_ne r.apart.arrays.symm] using r.block

/-- `bb43` installs the output pointer and selects the header path using
the represented block number. This holds for an empty or nonempty block. -/
theorem zbits_to_header {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s) (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb43 L.state.ptr last)).run m =
      (Step.run (step E) fuel
        (if s.blockNo = 1 then .bb55 L.state.ptr last else .bb60 L.state.ptr last)).run
          (installZbits m L s os) := by
  have hf := r.sroom.fits
  have ha := r.sroom.aligned
  have gb : (gep L.state.ptr [32]).run m =
      .ok (.mem L.state.block (L.state.offset + 32), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]; omega
  have lb : (loadPtr (.mem L.state.block (L.state.offset + 32)) 8).run m =
      .ok (L.arr2.ptr, m) := by
    apply run_loadPtr r.state r.sroom.live
    · omega
    · omega
    · omega
    · rw [show ((L.state.offset : Int) + 32).toNat = L.state.offset + 32 by omega]
      rw [r.fixed.arr2]
      exact bsW.decodePtr_encodePtr _
  have gn : (gep L.state.ptr [108]).run m =
      .ok (.mem L.state.block (L.state.offset + 108), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]; omega
  have ln : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run m =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.rl.block.size), m) := by
    apply run_load r.state r.sroom.live
    · omega
    · omega
    · omega
    · rw [show ((L.state.offset : Int) + 108).toNat = L.state.offset + 108 by omega]
      norm_num
      rw [r.nblock]
      exact decode_encode32 _
  have small : s.rl.block.size < 2 ^ 31 := by
    have hs := h.blockSize
    have hv := h.level.2
    omega
  have ix := index_block s.rl.block.size small m
  have ga : (gep L.arr2.ptr [(s.rl.block.size : Int)]).run m =
      .ok (.mem L.arr2.block (L.z s), m) := by
    simpa [BZ2_bzCompressEnd.Address.ptr, Layout.z] using
      (run_gep r.block r.broom.live (by
        simp [inbounds]
        have hr := r.broom.fits
        unfold capacity at hr
        have hb := h.blockSize
        omega : inbounds ob.bytes.size (L.arr2.offset : Int)
          [(s.rl.block.size : Int)] = true))
  have gz : (gep L.state.ptr [80]).run m =
      .ok (.mem L.state.block (L.state.offset + 80), m) := by
    apply run_gep r.state r.sroom.live
    simp [inbounds]; omega
  have sz : (storePtr (.mem L.arr2.block (L.z s))
      (.mem L.state.block (L.state.offset + 80)) 8).run m =
      .ok ((), installZbits m L s os) := by
    have ht := run_storePtr (q := .mem L.arr2.block (L.z s)) r.state
      r.sroom.live r.sroom.writable (by omega) (by omega) (by omega)
      (o := ((L.state.offset : Int) + 80)) (align := 8)
    rw [show ((L.state.offset : Int) + 80).toNat = L.state.offset + 80 by omega] at ht
    exact ht
  have hs : (installZbits m L s os)[L.state.block]? =
      some { os with bytes := (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) } := by
    have hi := bsW.lt_size_of_get? r.state
    simp [installZbits, Array.set!, hi]
  have hn : readBytes (writeBytes os.bytes (L.state.offset + 80)
      (encodePtr (.mem L.arr2.block (L.z s)))) (L.state.offset + 660) 4 =
      encode 32 (BitVec.ofNat 32 s.blockNo) := by
    have he : readBytes (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) (L.state.offset + 660) 4 =
        readBytes os.bytes (L.state.offset + 660) 4 := by
      apply bsW.readBytes_congr
      · rw [bsW.writeBytes_size]; omega
      · omega
      · intro i hi
        rw [bsW.writeBytes_get! _ _ _ _ (by omega)]
        rw [ite_eq_right (by simp [encodePtr]; omega)]
    rw [he]
    cases p <;> simpa using r.fixed.number
  have gnum : (gep L.state.ptr [660]).run (installZbits m L s os) =
      .ok (.mem L.state.block (L.state.offset + 660), installZbits m L s os) := by
    apply run_gep hs r.sroom.live
    simp [inbounds, bsW.writeBytes_size]; omega
  have lnum : (load 32 (.mem L.state.block (L.state.offset + 660)) 4).run
      (installZbits m L s os) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.blockNo), installZbits m L s os) := by
    apply run_load hs r.sroom.live
    · omega
    · rw [bsW.writeBytes_size]; omega
    · omega
    · rw [show ((L.state.offset : Int) + 660).toNat = L.state.offset + 660 by omega]
      norm_num
      rw [hn]
      exact decode_encode32 _
  have hno : (BitVec.ofNat 32 s.blockNo = (1 : BitVec 32)) ↔ s.blockNo = 1 := by
    constructor
    · intro he
      have he' := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at he'
      have hb := h.number.2
      norm_num at he'
      omega
    · intro he
      rw [he]
      rfl
  rw [run_step_succ]
  simp only [step, bb43, run_bind, gb, lb, gn, ln, ix,
    ga, gz, sz, gnum, lnum]
  simp only [bits_simp, Bits.run_branch]
  by_cases hc : s.blockNo = 1
  · have hv : (BitVec.ofNat 32 s.blockNo == (1 : BitVec 32)) = true := by
      simp [hno.mpr hc]
    rw [hv]
    simp [hc]
    rfl
  · have hv : (BitVec.ofNat 32 s.blockNo == (1 : BitVec 32)) = false := by
      have hb : BitVec.ofNat 32 s.blockNo ≠ (1 : BitVec 32) :=
        fun he => hc (hno.mp he)
      apply Bool.eq_false_iff.mpr
      intro he
      exact hb (beq_iff_eq.mp he)
    rw [hv]
    simp [hc]
    rfl

/-- An empty block still takes the skip edge at `bb60` after the zbits store.
The store cannot change the represented `nblock` word at offset 108. -/
theorem empty_payload_after_zbits {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (he : s.rl.block.size = 0)
    (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb60 L.state.ptr last)).run
        (installZbits m L s os) =
      (Step.run (step E) fuel (.bb69 L.state.ptr last)).run
        (installZbits m L s os) := by
  have hs : (installZbits m L s os)[L.state.block]? =
      some { os with bytes := (writeBytes os.bytes (L.state.offset + 80)
        (encodePtr (.mem L.arr2.block (L.z s)))) } := by
    have hi := bsW.lt_size_of_get? r.state
    simp [installZbits, Array.set!, hi]
  have hg : (gep L.state.ptr [108]).run (installZbits m L s os) =
      .ok (.mem L.state.block (L.state.offset + 108), installZbits m L s os) := by
    apply run_gep hs r.sroom.live
    simp [inbounds, bsW.writeBytes_size]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run
      (installZbits m L s os) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 0), installZbits m L s os) := by
    apply run_load hs r.sroom.live
    · omega
    · rw [bsW.writeBytes_size]; have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · rw [show ((L.state.offset : Int) + 108).toNat = L.state.offset + 108 by omega]
      norm_num
      rw [installZbits_nblock r, he]
      exact decode_encode32 _
  rw [run_step_succ]
  simp only [step, bb60, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rfl

/-- A nonempty block reaches its payload writer after installing `zbits`.
This uses the unchanged nblock word rather than rebuilding all of `Rep`. -/
theorem nonempty_payload_after_zbits {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (hne : 0 < s.rl.block.size) (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 1) (.bb60 L.state.ptr last)).run
        (installZbits m L s os) =
      (Step.run (step E) fuel (.bb64 L.state.ptr last)).run
        (installZbits m L s os) := by
  have hs := (installZbits_objects r).1
  have hg : (gep L.state.ptr [108]).run (installZbits m L s os) =
      .ok (.mem L.state.block (L.state.offset + 108), installZbits m L s os) := by
    apply run_gep hs r.sroom.live
    simp [inbounds, bsW.writeBytes_size]
    have := r.sroom.fits
    omega
  have hl : (load 32 (.mem L.state.block (L.state.offset + 108)) 4).run
      (installZbits m L s os) =
      .ok (Bits.ofBitVec (BitVec.ofNat 32 s.rl.block.size), installZbits m L s os) := by
    apply run_load hs r.sroom.live
    · omega
    · rw [bsW.writeBytes_size]; have := r.sroom.fits; omega
    · have := r.sroom.aligned; omega
    · rw [show ((L.state.offset : Int) + 108).toNat = L.state.offset + 108 by omega]
      norm_num
      rw [installZbits_nblock r]
      exact decode_encode32 _
  have hsmall : s.rl.block.size < 2 ^ 31 := by
    have hs := h.blockSize
    have hv := h.level.2
    omega
  rw [run_step_succ]
  simp only [step, bb60, run_bind, hg, hl, bits_simp, Bits.run_branch]
  rw [show (0 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    slt_ofNat32 0 s.rl.block.size (by omega) hsmall]
  simp [hne]
  rfl

/-- For a later nonempty block, the zbits store and header decision lead
directly to the first payload marker call. -/
theorem nonfirst_nonempty_to_payload {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (hne : 0 < s.rl.block.size) (hn : s.blockNo ≠ 1)
    (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb43 L.state.ptr last)).run m =
      (Step.run (step E) fuel (.bb64 L.state.ptr last)).run
        (installZbits m L s os) := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega,
    zbits_to_header r h last (fuel + 1), ite_eq_right hn,
    nonempty_payload_after_zbits r h hne last fuel]

/-- For every later block, the pointer store and header selection reach the
payload marker exactly when the represented block is nonempty. This is the
common entry point for composing the two later-block paths with their writers. -/
theorem nonfirst_zbits_payload_split {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s) (hn : s.blockNo ≠ 1)
    (last : Bits 8) (fuel : Nat) :
    (Step.run (step E) (fuel + 2) (.bb43 L.state.ptr last)).run m =
      (Step.run (step E) fuel
        (if s.rl.block.size = 0 then .bb69 L.state.ptr last else .bb64 L.state.ptr last)).run
          (installZbits m L s os) := by
  rw [show fuel + 2 = (fuel + 1) + 1 by omega,
    zbits_to_header r h last (fuel + 1), ite_eq_right hn]
  by_cases he : s.rl.block.size = 0
  · rw [empty_payload_after_zbits r he last fuel]
    simp only [he, ↓reduceIte]
  · rw [nonempty_payload_after_zbits r h (by omega) last fuel]
    simp only [he, ↓reduceIte]

/-- For an empty block after the first, `bb43` installs zbits, skips the
header and payload, then returns on the nonfinal path. -/
theorem empty_nonfirst_nonfinal_from_zbits {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (he : s.rl.block.size = 0) (hn : s.blockNo ≠ 1) (fuel : Nat) :
    (Step.run (step E) (fuel + 4)
      (.bb43 L.state.ptr (Bits.ofBitVec (0 : BitVec 8)))).run m =
      .ok ((), installZbits m L s os) := by
  rw [show fuel + 4 = (fuel + 3) + 1 by omega,
    zbits_to_header r h (Bits.ofBitVec (0 : BitVec 8)) (fuel + 3),
    ite_eq_right hn]
  rw [show fuel + 3 = (fuel + 2) + 1 by omega,
    empty_payload_after_zbits r he (Bits.ofBitVec (0 : BitVec 8)) (fuel + 2),
    nonfinal_return]

/-- The whole lifted function returns for an empty, nonfirst, nonfinal
block, after only the zbits pointer store. -/
theorem empty_nonfirst_nonfinal_run {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (he : s.rl.block.size = 0) (hn : s.blockNo ≠ 1) (fuel : Nat) :
    (lifted E (fuel + 5) L.state.ptr (Bits.ofBitVec (0 : BitVec 8))).run m =
      .ok ((), installZbits m L s os) := by
  rw [show fuel + 5 = (fuel + 4) + 1 by omega,
    empty_entry_skip r he (Bits.ofBitVec (0 : BitVec 8)) (fuel + 4),
    empty_nonfirst_nonfinal_from_zbits r h he hn fuel]

/-- An empty block after the first reaches the trailer writer after the
`zbits` store, without running the header or payload writers. -/
theorem empty_nonfirst_final_from_zbits {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (he : s.rl.block.size = 0) (hn : s.blockNo ≠ 1) (fuel : Nat) :
    (Step.run (step E) (fuel + 3)
      (.bb43 L.state.ptr (Bits.ofBitVec (1 : BitVec 8)))).run m =
      (Step.run (step E) fuel (.bb71 L.state.ptr)).run (installZbits m L s os) := by
  rw [show fuel + 3 = (fuel + 2) + 1 by omega,
    zbits_to_header r h (Bits.ofBitVec (1 : BitVec 8)) (fuel + 2),
    ite_eq_right hn]
  rw [show fuel + 2 = (fuel + 1) + 1 by omega,
    empty_payload_after_zbits r he (Bits.ofBitVec (1 : BitVec 8)) (fuel + 1),
    final_to_trailer]

/-- The full lifted function reaches the trailer writer for an empty,
nonfirst final block, with exactly the `zbits` pointer store in memory. -/
theorem empty_nonfirst_final_to_trailer {E : Env} {L : Layout}
    {s : Bzip2.Oracle.Stream.Compress.State} {m : Mem} {os ob : Obj} {p : Phase}
    (r : Rep E.glob L s m os ob p) (h : Inv s)
    (he : s.rl.block.size = 0) (hn : s.blockNo ≠ 1) (fuel : Nat) :
    (lifted E (fuel + 4) L.state.ptr (Bits.ofBitVec (1 : BitVec 8))).run m =
      (Step.run (step E) fuel (.bb71 L.state.ptr)).run (installZbits m L s os) := by
  rw [show fuel + 4 = (fuel + 3) + 1 by omega,
    empty_entry_skip r he (Bits.ofBitVec (1 : BitVec 8)) (fuel + 3),
    empty_nonfirst_final_from_zbits r h he hn fuel]

end Bzip2.Bridge.Fn.BZ2_compressBlock
