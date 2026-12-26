import fn.BZ2_compressBlock.StateMem

/-! # The compressor state at the two mutating calls

Use `Rep.addPair_hyps` while filling a block and `Rep.bsW_hyps` on a
prefix of `closingWriter`. The corresponding `after` lemmas take the
exact memories from the callee specs back to the same relation.
-/

namespace Bzip2.Bridge.Fn.BZ2_compressBlock

open Bzip2.Oracle.Stream.Compress (State)
open Bzip2.Oracle.Compress.Blocks (addPairToBlock)
open Bzip2.Oracle.BitIO (BitWriter)
open Bzip2.Proofs.Compress.Writer (view)
open Bzip2.Proofs.Rle

variable {glob : String → Ptr} {L : Layout} {s : State} {m : Mem} {os ob : Obj}
  {c : UInt8} {w : BitWriter} {Z : List UInt8} {buff : BitVec 32} {live n : Nat} {v : UInt32}

private theorem Others.frame {m' : Mem} {level : Nat}
    (h : Others glob L level m) (ha : Apart L)
    (he : ∀ i, i ≠ L.state.block → i ≠ L.arr2.block → m'[i]? = m[i]?) :
    Others glob L level m' := by
  have keep (i) (hi : i ∈ [L.stream.block, L.arr1.block, L.ftab.block, L.table.block]) :=
    he i (ha.other i hi).1 (ha.other i hi).2
  obtain ⟨t, ht⟩ := h.table
  refine ⟨?_, ?_, ?_, t, { ht with obj := ?_ }⟩
  · rw [keep _ (by simp)]
    exact h.stream
  · rw [keep _ (by simp)]
    exact h.arr1
  · rw [keep _ (by simp)]
    exact h.ftab
  · rw [keep _ (by simp), ht.obj]

/-- Neither callee writes any fixed field. -/
private theorem Fixed.frame {a a' : Array Byte} (h : Fixed L s a)
    (keep : ∀ d n : Nat, d + n ≤ 668 →
      (d + n ≤ 108 ∨ (112 ≤ d ∧ d + n ≤ 116) ∨ (120 ≤ d ∧ d + n ≤ 128) ∨ 652 ≤ d) →
      readBytes a' (L.state.offset + d) n = readBytes a (L.state.offset + d) n) :
    Fixed L s a' := by
  constructor <;> simp (disch := decide) only [keep]
  · exact h.back
  · exact h.mode
  · exact h.state
  · exact h.expect
  · exact h.arr1
  · exact h.arr2
  · exact h.ftab
  · exact h.ptr
  · exact h.block
  · exact h.mtfv
  · exact h.factor
  · exact h.ch
  · exact h.len
  · exact h.limit
  · exact h.pos
  · exact h.combined
  · exact h.verbosity
  · exact h.number
  · exact h.level

theorem Rep.addPair_hyps (r : Rep glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hc : s.rl.ch = some c) :
    add_pair_to_block.Hyps glob m L.state.block L.state.offset L.arr2.block L.arr2.offset
      os ob s.rl c := by
  have x := r.input hi
  have hs := r.sroom.fits
  have hb := r.broom.fits
  unfold capacity at hb
  have hd := h.blockSize
  have hl := h.level
  have hr : add_pair_to_block.runBytes s.rl.len ≤ 5 := by
    unfold add_pair_to_block.runBytes
    split <;> omega
  obtain ⟨t, ht⟩ := r.others.table
  have f : Fixed L s os.bytes := r.fixed
  exact {
    s_obj := r.state, s_live := r.sroom.live, s_writable := r.sroom.writable
    s_align := r.sroom.aligned, s_size := by omega
    ch_eq := hc, ch_bytes := by rw [f.ch, hc]; rfl
    len_bytes := f.len, len_pos := h.len_pos hc, len_le := h.len
    nblock_bytes := r.nblock, crc_bytes := x.crc, inUse_size := h.flags, inUse_bytes := x.flags
    block_ptr := f.block, b_obj := r.block, b_live := r.broom.live
    b_writable := r.broom.writable, b_ne := r.apart.arrays
    b_room := by omega
    nblock_lt := by omega
    table := ⟨_, _, t, ht⟩ }

private theorem pairRead {a : Array Byte} {so : Nat} {nb crc : BitVec 32} {u : Nat → Bool}
    (hs : so + 668 ≤ a.size) (d n : Nat) (hn : d + n ≤ 668)
    (hd : d + n ≤ 108 ∨ (112 ≤ d ∧ d + n ≤ 128) ∨ (384 ≤ d ∧ d + n ≤ 648) ∨ 652 ≤ d) :
    readBytes (add_pair_to_block.est a so nb u crc) (so + d) n =
      readBytes a (so + d) n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp; omega) (by omega)
  intro i hi
  rw [add_pair_to_block.est_get! (by omega), add_pair_to_block.estByte,
    ite_neg (by omega), ite_neg (by omega), ite_neg (by omega)]

private theorem pairData (r : Rep glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hc : s.rl.ch = some c) :
    let d := (addPairToBlock s.rl).block.data.toList
    ∀ i < (addPairToBlock s.rl).block.size,
      (add_pair_to_block.blk ob.bytes L.arr2.offset s.rl.block.size d)[L.arr2.offset + i]! =
        .val d[i]!.toBitVec := by
  have hr := (r.addPair_hyps h hi hc).b_room
  dsimp only
  intro i hi'
  rw [add_pair_to_block.apb_size _ _ hc] at hi'
  rw [add_pair_to_block.blk_get! (by omega), add_pair_to_block.blkByte,
    Nat.add_sub_cancel_left, Split.length_data, add_pair_to_block.apb_size _ _ hc]
  split
  · rfl
  · have hib : i < s.rl.block.size := by omega
    have hil : i < s.rl.block.data.toList.length := by rw [Split.length_data]; exact hib
    rw [(r.input hi).data i hib, Split.addPairToBlock_block _ _ hc,
      getElem!_pos s.rl.block.data.toList i hil,
      getElem!_pos (s.rl.block.data.toList ++ _) i (by rw [List.length_append]; omega),
      List.getElem_append_left hil]

/-- No assumption on the old bytes beyond nblock. The pair is appended
and the existing prefix and buffer are preserved. -/
theorem Rep.addPair_after (r : Rep glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hc : s.rl.ch = some c) :
    let t := addPairToBlock s.rl
    let a := add_pair_to_block.est os.bytes L.state.offset (BitVec.ofNat 32 t.block.size)
      (fun i => t.inUse[i]!) t.crc.toBitVec
    let b := add_pair_to_block.blk ob.bytes L.arr2.offset s.rl.block.size t.block.data.toList
    Rep glob L { s with rl := t }
      (add_pair_to_block.after m L.state.block L.state.offset L.arr2.block L.arr2.offset os ob s.rl)
      { os with bytes := a } { ob with bytes := b } := by
  intro t a b
  have hyp := r.addPair_hyps h hi hc
  have x := r.input hi
  have hs : L.state.offset + 668 ≤ os.bytes.size := by have := r.sroom.fits; omega
  have keep (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 108 ∨ (112 ≤ d ∧ d + n ≤ 128) ∨ (384 ≤ d ∧ d + n ≤ 648) ∨ 652 ≤ d) :
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    pairRead hs _ _ hn hd
  refine {
    apart := r.apart
    others := r.others.frame r.apart (fun _ => add_pair_to_block.after_ne)
    state := add_pair_to_block.after_sb hyp
    block := add_pair_to_block.after_bk hyp
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by simp [a, r.sroom.fits]⟩
    broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by simp [b, r.broom.fits]⟩
    fixed := ?_
    nblock := add_pair_to_block.readBytes_est_nb hyp.s_size
    contents := ?_ }
  · have f : Fixed L s os.bytes := r.fixed
    have f' := f.frame (a' := a) (fun d n hn hd => keep d n hn (by omega))
    change Fixed L { s with rl := t } a
    obtain ⟨ch, len⟩ := Split.addPairToBlock_ch s.rl
    exact { f' with
      ch := by dsimp only [t]; rw [ch]; exact f'.ch
      len := by dsimp only [t]; rw [len]; exact f'.len }
  · simp only [Contents, hi, Bool.false_eq_true, ↓reduceIte]
    refine ⟨(keep 116 4 (by decide) (by decide)).trans x.numZ,
      add_pair_to_block.readBytes_est_crc hyp.s_size,
      fun _ hi' => add_pair_to_block.est_u hi' hyp.s_size, pairData r h hi hc, ?_⟩
    intro hno
    obtain ⟨buf, l, hb, hw⟩ := x.bits hno
    exact ⟨buf, l, ⟨(keep 640 4 (by decide) (by decide)).trans hb.buff_bytes,
      (keep 644 4 (by decide) (by decide)).trans hb.live_bytes, hb.bound, hb.low⟩, hw⟩

/-- Enter the writing phase after the CRC updates (`compress.c:604-609`),
the zbits store (`compress.c:619`) and, on the first closing only, buffer
initialisation (`compress.c:623`, `compress.c:37-40`). The block CRC slot
may now hold the finalised CRC. Other closings reuse the pending bits. -/
theorem Rep.startWriting {crc : UInt32}
    (r : Rep glob L { s with combinedCRC := combined s, rl := { s.rl with crc := crc } } m os ob)
    (h : Inv s) (hi : s.outputting = false)
    (hz : readBytes os.bytes (L.state.offset + 80) 8 =
      encodePtr (.mem L.arr2.block (L.z s)))
    (init : s.blockNo = 1 →
      readBytes os.bytes (L.state.offset + 640) 4 = encode 32 (BitVec.ofNat 32 0) ∧
      readBytes os.bytes (L.state.offset + 644) 4 = encode 32 (BitVec.ofNat 32 0)) :
    ∃ buf l, Rep glob L s m os ob (.writing s.bits [] buf l) := by
  have x := r.input hi
  have pending : Pending L os.bytes s.bits := by
    by_cases hno : s.blockNo = 1
    · obtain ⟨hb, hl⟩ := init hno
      rw [h.first hi hno]
      exact ⟨0, 0, ⟨hb, hl, by decide, by decide⟩, rfl⟩
    · exact x.bits hno
  obtain ⟨buf, l, hb, hw⟩ := pending
  exact ⟨buf, l, r.apart, r.others, r.state, r.block, r.sroom, r.broom,
    { r.fixed with ch := r.fixed.ch, len := r.fixed.len }, r.nblock,
    ⟨hz, x.numZ, by simp, hb, hw⟩⟩

/-- Once zbits and the writer are installed, the prefix theorem supplies
both room and the signed increment bound for any admissible bsW arguments. -/
theorem Rep.bsW_hyps (r : Rep glob L s m os ob (.writing w Z buff live)) (h : Inv s)
    {last : Bool} (hp : view w <+: view (closingWriter s last))
    (hn : 1 ≤ live % 8 + n) (hn' : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    bsW.Hyps m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff live n v := by
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  rw [← x.writer] at hp
  obtain ⟨hr, hl⟩ := h.bsW_room hp
  exact {
    s_obj := r.state, s_live := r.sroom.live, s_writable := r.sroom.writable
    s_align := r.sroom.aligned, s_size := by have := r.sroom.fits; omega
    zbits_ptr := x.ptr, z_obj := r.block, z_live := r.broom.live
    z_writable := r.broom.writable, z_ne := r.apart.arrays
    numZ_bytes := x.numZ, z_bytes := x.data
    z_room := by unfold Layout.z; have := r.broom.fits; omega
    numZ_lt := hl, buff_bytes := x.buffer.buff_bytes, live_bytes := x.buffer.live_bytes
    live_le := x.buffer.bound, buff_low := x.buffer.low
    n_pos := hn, n_le := hn', v_lt := hv }

private theorem writerRead {a : Array Byte} {so : Nat} {nz bb bl : BitVec 32}
    (hs : so + 668 ≤ a.size) (d n : Nat) (hn : d + n ≤ 668)
    (hd : d + n ≤ 116 ∨ (120 ≤ d ∧ d + n ≤ 640) ∨ 648 ≤ d) :
    readBytes (bsW.est a so nz bb bl) (so + d) n = readBytes a (so + d) n := by
  apply bsW.readBytes_congr _ _ _ _ (by simp; omega) (by omega)
  intro i hi
  rw [bsW.est_get! (by omega), bsW.estByte, ite_neg (by omega),
    ite_neg (by omega), ite_neg (by omega)]

/-- Re-establish the writing phase with the Oracle's writeBits result. -/
theorem Rep.bsW_after (r : Rep glob L s m os ob (.writing w Z buff live))
    (h : Inv s) {last : Bool} (hp : view w <+: view (closingWriter s last))
    (hn : 1 ≤ live % 8 + n) (hn' : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n) :
    let Z' := bsW.newZ Z buff live
    let buff' := bsW.newBuff buff live n v
    let live' := live % 8 + n
    let a := bsW.est os.bytes L.state.offset (BitVec.ofNat 32 Z'.length) buff'
      (BitVec.ofNat 32 live')
    let b := bsW.zbk ob.bytes (L.z s) Z.length Z'
    Rep glob L s (bsW.after m L.state.block L.state.offset L.arr2.block (L.z s)
      os ob Z buff live n v) { os with bytes := a } { ob with bytes := b }
      (.writing (w.writeBits n v) Z' buff' live') := by
  intro Z' buff' live' a b
  have hyp := r.bsW_hyps h hp hn hn' hv
  have x : Writing L s os.bytes ob.bytes w Z buff live := r.contents
  have hs : L.state.offset + 668 ≤ os.bytes.size := by have := r.sroom.fits; omega
  have keep (d n : Nat) (hn : d + n ≤ 668)
      (hd : d + n ≤ 116 ∨ (120 ≤ d ∧ d + n ≤ 640) ∨ 648 ≤ d) :
      readBytes a (L.state.offset + d) n = readBytes os.bytes (L.state.offset + d) n :=
    writerRead hs _ _ hn hd
  refine {
    apart := r.apart
    others := r.others.frame r.apart (fun _ => bsW.after_ne)
    state := bsW.after_sb hyp
    block := bsW.after_zb hyp
    sroom := ⟨r.sroom.live, r.sroom.writable, r.sroom.aligned, by simp [a, r.sroom.fits]⟩
    broom := ⟨r.broom.live, r.broom.writable, r.broom.aligned, by simp [b, r.broom.fits]⟩
    fixed := r.fixed.frame (a' := a) (fun d k hk hd => keep d k hk (by omega))
    nblock := (keep 108 4 (by decide) (by decide)).trans r.nblock
    contents := ?_ }
  obtain ⟨⟨os', hos, _, ptr, nz, bb, bl⟩, ⟨ob', hob, _, data⟩⟩ := bsW.holds_after hyp
  rw [bsW.after_sb hyp] at hos
  rw [bsW.after_zb hyp] at hob
  cases Option.some.inj hos
  cases Option.some.inj hob
  refine ⟨ptr, nz, data, ⟨bb, bl, hyp.n_le, ?_⟩, ?_⟩
  · exact bsW.low_or _ _ _ _ hyp.n_le (bsW.low_loop buff live hyp.live_le hyp.buff_low)
  · rw [← x.writer]
    exact bsW.writer_after hyp

/-- The lifted call on input with a pending run. -/
theorem Rep.addPair_entry {E : Env} (r : Rep E.glob L s m os ob) (h : Inv s)
    (hi : s.outputting = false) (hc : s.rl.ch = some c)
    (hs : StackRoom E m 0) {fuel : Nat} (hf : add_pair_to_block.fuelBound ≤ fuel) :
    let m' := add_pair_to_block.after m L.state.block L.state.offset L.arr2.block L.arr2.offset
      os ob s.rl
    (add_pair_to_block.entry E fuel
      (add_pair_to_block.callArgs L.state.block L.state.offset)).run m = .ok (.void, m') ∧
    ∃ os' ob', Rep E.glob L { s with rl := addPairToBlock s.rl } m' os' ob' :=
  ⟨add_pair_to_block.entry_run E (r.addPair_hyps h hi hc) hs _ hf, _, _,
    r.addPair_after h hi hc⟩

/-- The lifted call at an arbitrary prefix, including the initial writer
by `Inv.closing_bound`. -/
theorem Rep.bsW_entry {E : Env} (r : Rep E.glob L s m os ob (.writing w Z buff live))
    (h : Inv s) {last : Bool} (hp : view w <+: view (closingWriter s last))
    (hn : 1 ≤ live % 8 + n) (hn' : live % 8 + n ≤ 32) (hv : v.toNat < 2 ^ n)
    (hs : StackRoom E m 0) {fuel : Nat} (hf : bsW.fuelBound ≤ fuel) :
    let m' := bsW.after m L.state.block L.state.offset L.arr2.block (L.z s) os ob Z buff live n v
    (bsW.entry E fuel (bsW.callArgs L.state.block L.state.offset n v)).run m = .ok (.void, m') ∧
    ∃ os' ob', Rep E.glob L s m' os' ob' (.writing (w.writeBits n v)
      (bsW.newZ Z buff live) (bsW.newBuff buff live n v) (live % 8 + n)) :=
  ⟨bsW.entry_run E (r.bsW_hyps h hp hn hn' hv) hs _ hf, _, _,
    r.bsW_after h hp hn hn' hv⟩

end Bzip2.Bridge.Fn.BZ2_compressBlock
