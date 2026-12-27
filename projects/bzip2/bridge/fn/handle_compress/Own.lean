import fn.handle_compress.State

/-!
# The calls that work on the compressor's memory alone

`isempty_RL` (`bzlib.c:374`, `379`), `prepare_new_block` with the store of `s->state` after it
(`bzlib.c:375-376`), `flush_RL` (`bzlib.c:385`), and `BZ2_compressBlock` with the store after it
(`bzlib.c:386-387`, `391-392`). For each, the state meets the callee's precondition, and the memory
it leaves is `Good` for the Oracle's step.
-/

namespace Bzip2.Bridge.Fn.handle_compress

open Bzip2.Bridge
open Bzip2.Oracle.Stream.Compress (State Mode)
open Bzip2.Oracle.Compress.Blocks (nblockMax addPairToBlock)
open Bzip2.Bridge.Fn.BZ2_compressBlock (Layout Rep Inv Fixed Others Pending Region Reshaped modeCode
  charCode PairRoom)

section
variable {E : Env} {L : Layout} {B : Buffers} {input : ByteArray} {A : Nat} {m0 m : Mem}
  {s : State} {used : Nat} {out : ByteArray} {os ob : Obj}

/-- `isempty_RL`'s precondition. -/
theorem empty_hyps {n k : Nat} (r : Rep E.glob (L.moved n k) s m os ob) (h : Inv s) :
    isempty_RL.Hyps m L.state.block L.state.offset os s := by
  have hf := r.sroom.fits
  have ha := r.sroom.aligned
  change L.state.offset + 55768 ≤ _ at hf
  change L.state.offset % 8 = 0 at ha
  have f : Fixed (L.moved n k) s os.bytes := r.fixed
  have hl := h.len
  exact {
    object := r.state
    live := r.sroom.live
    chSize := by omega
    chAlign := by omega
    ch := by
      rw [show L.state.offset + 92 = (L.moved n k).state.offset + 92 from rfl, f.ch,
        bsW.decode_encode32]
      cases s.rl.ch <;> rfl
    len := fun _ => ⟨by omega, ha, by omega, by
      rw [show L.state.offset + 96 = (L.moved n k).state.offset + 96 from rfl, f.len,
        bsW.decode_encode32]⟩ }

/-- `prepare_new_block`'s precondition. -/
theorem prepare_hyps {n k : Nat} (r : Rep E.glob (L.moved n k) s m os ob)
    (hn : s.blockNo + 1 < 2 ^ 31) :
    prepare_new_block.Hyps m L.state.block L.state.offset os s := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ _ at hf
  have f : Fixed (L.moved n k) s os.bytes := r.fixed
  exact ⟨r.state, r.sroom.live, r.sroom.writable, r.sroom.aligned, by omega, f.number, hn⟩

/-- The state's bytes after `prepare_new_block` and `s->state = BZ_S_INPUT` (`bzlib.c:376`). -/
def freshBytes (L : Layout) (s : State) (a : Array Byte) : Array Byte :=
  writeBytes (prepare_new_block.est a L.state.offset s.prepareNewBlock) (L.state.offset + 12)
    (encode 32 (2 : BitVec 32))

/-- A new block. -/
theorem good_prepare (g : Good E L B input A m0 s used out m) (W : Windows E.glob L B input A m0)
    (r : Rep E.glob (L.moved used out.size) s m os ob) (ho : s.outputting = true)
    (hn : s.blockNo + 1 < 2 ^ 31)
    (hne : ¬ (s.mode = .finishing ∧ s.availInExpect = 0 ∧ s.rlEmpty = true)) :
    Good E L B input A m0 s.prepareNewBlock used out
      (m.set! L.state.block { os with bytes := freshBytes L s os.bytes }) := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ _ at hf
  have hsr : m[L.state.block]? = some os := r.state
  have f : Fixed (L.moved used out.size) s os.bytes := r.fixed
  have x := r.output ho
  have za : (freshBytes L s os.bytes).size = os.bytes.size := by
    simp [freshBytes, bsW.writeBytes_size]
  have l4 (v : BitVec 32) : (encode 32 v).length = 4 := bsW.encode32_length v
  have ke (d k : Nat) (hd : d + k ≤ 668) (h : d + k ≤ 12 ∨ 16 ≤ d) :
      readBytes (freshBytes L s os.bytes) (L.state.offset + d) k =
        readBytes (prepare_new_block.est os.bytes L.state.offset s.prepareNewBlock)
          (L.state.offset + d) k := by
    apply BZ2_compressBlock.read_apart _ _ _ _ _ (by simp; omega)
    rw [l4]; omega
  have rs (d k : Nat) (hd : d + k ≤ 668) (h : d + k ≤ 12 ∨ (16 ≤ d ∧ d + k ≤ 108) ∨
      (112 ≤ d ∧ d + k ≤ 116) ∨ (384 ≤ d ∧ d + k ≤ 648) ∨ (652 ≤ d ∧ d + k ≤ 660) ∨ 664 ≤ d) :
      readBytes (freshBytes L s os.bytes) (L.state.offset + d) k =
        readBytes os.bytes (L.state.offset + d) k := by
    rw [ke d k hd (by omega)]
    apply bsW.readBytes_congr _ _ _ _ (by simp; omega) (by omega)
    intro i hi
    exact prepare_new_block.est_other (by omega)
  have hsb : (m.set! L.state.block { os with bytes := freshBytes L s os.bytes })[L.state.block]? =
      some { os with bytes := freshBytes L s os.bytes } :=
    copy_input_until_stop.get?_set!_eq hsr
  have hot (b : Nat) (hb : b ≠ L.state.block) :
      (m.set! L.state.block { os with bytes := freshBytes L s os.bytes })[b]? = m[b]? :=
    copy_input_until_stop.get?_set!_ne hb
  have ap := apart_of r.apart
  have hb := (hot _ ap.arrays).trans r.block
  refine g.own W (rep_input (s' := s.prepareNewBlock) (n' := used) (k' := out.size) r hsb za hb rfl
    (r.others.frame r.apart fun i h1 _ => hot i h1) ⟨rfl, rfl, rfl, rfl⟩ rfl
    (fun d k hd h => rs d k hd (by omega)) ?_
    (fun hm => (rs 16 4 (by omega) (by omega)).trans (f.expect hm))
    ((rs 92 4 (by omega) (by omega)).trans f.ch) ((rs 96 4 (by omega) (by omega)).trans f.len)
    ((ke 120 4 (by omega) (by omega)).trans
      (prepare_new_block.readBytes_est_outPos (by omega)))
    ((ke 660 4 (by omega) (by omega)).trans
      (prepare_new_block.readBytes_est_blockNo (by omega)))
    ((ke 108 4 (by omega) (by omega)).trans
      (prepare_new_block.readBytes_est_nblock (by omega)))
    ((ke 116 4 (by omega) (by omega)).trans
      (prepare_new_block.readBytes_est_numZ (by omega)))
    ((ke 648 4 (by omega) (by omega)).trans
      (prepare_new_block.readBytes_est_crc (by omega)))
    (fun i hi => ?_) (fun i hi => absurd hi (Nat.not_lt_zero i))
    (fun _ => pending_of (x.bits g.mode hne))) (Inv.prepare g.inv hn) g.mode
    ⟨by simp, fun b o hbo => ?_⟩ fun b h1 _ => hot b h1
  · exact BZ2_compressBlock.read_store _ _ _ (by simp; omega)
  · refine (BZ2_compressBlock.get_apart _ _ _ _ (by rw [l4]; omega)).trans ?_
    exact prepare_new_block.est_u hi (by omega)
  · by_cases h1 : b = L.state.block
    · subst h1
      rw [hsr] at hbo
      cases hbo
      exact ⟨_, hsb, za⟩
    · exact ⟨o.bytes, (hot b h1).trans hbo, rfl⟩

/-- `flush_RL`'s precondition. -/
theorem flush_hyps {n k : Nat} (r : Rep E.glob (L.moved n k) s m os ob) (h : Inv s)
    (hi : s.outputting = false) :
    flush_RL.Hyps E.glob m L.state.block L.state.offset L.arr2.block L.arr2.offset os ob s := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ _ at hf
  have f : Fixed (L.moved n k) s os.bytes := r.fixed
  have x := r.input hi
  exact {
    init := ⟨r.state, r.sroom.live, r.sroom.writable, r.sroom.aligned, by omega⟩
    pending := fun c hc => r.addPair_hyps h hi hc
    empty := fun hc => ⟨by
      rw [show L.state.offset + 92 = (L.moved n k).state.offset + 92 from rfl, f.ch, hc]
      rfl, by omega, r.nblock, x.crc, x.flags⟩ }

/-- The memory `flush_RL` leaves: the state's object and the block's, with the run-length state
`T`. -/
def flushed (m : Mem) (L : Layout) (os ob : Obj) (n : Nat)
    (T : Bzip2.Oracle.Compress.Blocks.State) : Mem :=
  (m.set! L.state.block { os with bytes := flush_RL.estBytes os.bytes L.state.offset T }).set!
    L.arr2.block
    { ob with bytes := add_pair_to_block.blk ob.bytes L.arr2.offset n T.block.data.toList }

/-- The pending run is in the block. -/
theorem good_flush (g : Good E L B input A m0 s used out m) (W : Windows E.glob L B input A m0)
    (r : Rep E.glob (L.moved used out.size) s m os ob) (hi : s.outputting = false)
    (hs : PairRoom (nblockMax s.level) s.rl) :
    Good E L B input A m0 s.flushRL used out
      (flush_RL.after m L.state.block L.state.offset L.arr2.block L.arr2.offset
        s.rl.block.size s.flushRL.rl) := by
  have hf := r.sroom.fits
  change L.state.offset + 55768 ≤ _ at hf
  have hsr : m[L.state.block]? = some os := r.state
  have hbr : m[L.arr2.block]? = some ob := r.block
  have f : Fixed (L.moved used out.size) s os.bytes := r.fixed
  have x := r.input hi
  have ap := apart_of r.apart
  have l4 (v : BitVec 32) : (encode 32 v).length = 4 := bsW.encode32_length v
  have I := Inv.flush g.inv hs
  generalize hT : s.flushRL.rl = T
  have za : (flush_RL.estBytes os.bytes L.state.offset T).size = os.bytes.size := by
    simp [flush_RL.estBytes, bsW.writeBytes_size]
  have hm : flush_RL.after m L.state.block L.state.offset L.arr2.block L.arr2.offset
      s.rl.block.size T = flushed m L os ob s.rl.block.size T := by
    rw [flushed, flush_RL.after, flush_RL.modify_of_get? hsr, flush_RL.modify_of_get?
      ((copy_input_until_stop.get?_set!_ne ap.arrays).trans hbr)]
  rw [hm]
  have hot (b : Nat) (h1 : b ≠ L.state.block) (h2 : b ≠ L.arr2.block) :
      (flushed m L os ob s.rl.block.size T)[b]? = m[b]? := by
    rw [flushed, copy_input_until_stop.get?_set!_ne h2, copy_input_until_stop.get?_set!_ne h1]
  have hsb : (flushed m L os ob s.rl.block.size T)[L.state.block]? =
      some { os with bytes := flush_RL.estBytes os.bytes L.state.offset T } := by
    rw [flushed, copy_input_until_stop.get?_set!_ne (Ne.symm ap.arrays),
      copy_input_until_stop.get?_set!_eq hsr]
  have hbb : (flushed m L os ob s.rl.block.size T)[L.arr2.block]? =
      some { ob with bytes :=
        add_pair_to_block.blk ob.bytes L.arr2.offset s.rl.block.size T.block.data.toList } :=
    copy_input_until_stop.get?_set!_eq
      ((copy_input_until_stop.get?_set!_ne ap.arrays).trans hbr)
  have hsz : (flushed m L os ob s.rl.block.size T).size = m.size := by simp [flushed]
  generalize (flushed m L os ob s.rl.block.size T) = m' at hot hsb hbb hsz ⊢
  -- the bytes of the state
  have ke (d k : Nat) (hd : d + k ≤ 668) (h : d + k ≤ 92 ∨ 100 ≤ d) :
      readBytes (flush_RL.estBytes os.bytes L.state.offset T) (L.state.offset + d) k =
        readBytes (add_pair_to_block.est os.bytes L.state.offset (BitVec.ofNat 32 T.block.size)
          (fun i => T.inUse[i]!) T.crc.toBitVec) (L.state.offset + d) k := by
    unfold flush_RL.estBytes
    rw [BZ2_compressBlock.read_apart _ _ _ _ _ (by simp [bsW.writeBytes_size]; omega)
        (by rw [l4]; omega),
      BZ2_compressBlock.read_apart _ _ _ _ _ (by simp; omega) (by rw [l4]; omega)]
  have rs (d k : Nat) (hd : d + k ≤ 668) (h : d + k ≤ 92 ∨ (100 ≤ d ∧ d + k ≤ 108) ∨
      (112 ≤ d ∧ d + k ≤ 128) ∨ (384 ≤ d ∧ d + k ≤ 648) ∨ 652 ≤ d) :
      readBytes (flush_RL.estBytes os.bytes L.state.offset T) (L.state.offset + d) k =
        readBytes os.bytes (L.state.offset + d) k := by
    rw [ke d k hd (by omega)]
    apply bsW.readBytes_congr _ _ _ _ (by simp; omega) (by omega)
    intro i hi
    rw [add_pair_to_block.est_get! (by omega), add_pair_to_block.estByte, ite_neg (by omega),
      ite_neg (by omega), ite_neg (by omega)]
  have hTc : T.ch = none := by rw [← hT]; rfl
  have hTl : T.len = 0 := by rw [← hT]; rfl
  have hTb : T.block = (addPairToBlock s.rl).block := by rw [← hT]; rfl
  have hpre : s.rl.block.data.toList <+: T.block.data.toList := by
    rw [hTb]
    cases hc : s.rl.ch with
    | none => rw [Bzip2.Proofs.Rle.Split.addPairToBlock_none _ hc]
    | some c =>
      rw [Bzip2.Proofs.Rle.Split.addPairToBlock_block _ _ hc]
      exact List.prefix_append _ _
  have tl : T.block.size + 14 ≤ 100000 * s.level := by
    have := I.blockSize
    rw [hT] at this
    exact this
  have hR : Reshaped m m' := ⟨hsz, fun b o hbo => by
    by_cases h1 : b = L.state.block
    · subst h1
      rw [hsr] at hbo
      cases hbo
      exact ⟨_, hsb, za⟩
    by_cases h2 : b = L.arr2.block
    · subst h2
      rw [hbr] at hbo
      cases hbo
      exact ⟨_, hbb, by simp⟩
    · exact ⟨o.bytes, (hot b h1 h2).trans hbo, rfl⟩⟩
  refine g.own W (rep_input (s' := s.flushRL) (n' := used) (k' := out.size) r hsb za hbb
    (by simp) (r.others.frame r.apart hot) ⟨rfl, rfl, rfl, rfl⟩ hi
    (fun d k hd h => rs d k hd (by omega))
    ((rs 12 4 (by omega) (by omega)).trans (by have := f.state; rw [hi] at this; exact this))
    (fun hm => (rs 16 4 (by omega) (by omega)).trans (f.expect hm)) ?_ ?_
    ((rs 120 4 (by omega) (by omega)).trans f.pos)
    ((rs 660 4 (by omega) (by omega)).trans f.number)
    ((ke 108 4 (by omega) (by omega)).trans ?_)
    ((rs 116 4 (by omega) (by omega)).trans x.numZ)
    ((ke 648 4 (by omega) (by omega)).trans ?_)
    (fun i hi => ?_) (fun i hi' => ?_)
    (fun hb => pending_of (x.bits hb))) I g.mode hR hot
  · rw [hT]
    unfold flush_RL.estBytes
    rw [BZ2_compressBlock.read_apart _ _ _ _ _ (by simp [bsW.writeBytes_size]; omega)
        (by rw [l4]; omega), BZ2_compressBlock.read_store _ _ _ (by simp; omega), hTc]
    rfl
  · rw [hT]
    exact BZ2_compressBlock.read_store _ _ _ (by simp [bsW.writeBytes_size]; omega)
  · rw [hT]
    exact add_pair_to_block.readBytes_est_nb (by omega)
  · rw [hT]
    exact add_pair_to_block.readBytes_est_crc (by omega)
  · rw [hT]
    unfold flush_RL.estBytes
    rw [BZ2_compressBlock.get_apart _ _ _ _ (by rw [l4]; omega),
      BZ2_compressBlock.get_apart _ _ _ _ (by rw [l4]; omega)]
    exact add_pair_to_block.est_u hi (by omega)
  · rw [hT] at hi' ⊢
    have hc : L.arr2.offset + BZ2_compressBlock.capacity s.level ≤ ob.bytes.size := r.broom.fits
    unfold BZ2_compressBlock.capacity at hc
    rw [add_pair_to_block.blk_get! (by omega), add_pair_to_block.blkByte,
      Nat.add_sub_cancel_left, Bzip2.Proofs.Rle.Split.length_data]
    split
    · rfl
    · have hib : i < s.rl.block.size := by omega
      refine (x.data i hib).trans ?_
      have h1 : i < s.rl.block.data.toList.length := by
        rw [Bzip2.Proofs.Rle.Split.length_data]; exact hib
      have h2 : i < T.block.data.toList.length := by
        rw [Bzip2.Proofs.Rle.Split.length_data]; exact hi'
      rw [getElem!_pos _ i h1, getElem!_pos _ i h2, hpre.getElem h1]

end

end Bzip2.Bridge.Fn.handle_compress
