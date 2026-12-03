import Bzip2.Proofs.StreamInvariance.Roundtrip.Inv

/-!
# Stream invariance, roundtrip: the steps of `handle_compress` keep the invariant

Each thing `handle_compress` (`bzlib.c:360-403`) does to the state, outside of taking input,
keeps `Inv.SInv`:
* copying out bytes of the closed block (`copy_output_until_stop`, `bzlib.c:334-356`): the bytes
  move from `zbits` to the bytes reported (`sInv_copyOut`);
* `prepare_new_block` (`bzlib.c:116-126`), once all is copied out (`sInv_prepare`);
* closing a full block under `BZ_RUN`, the run pending kept for the next block
  (`bzlib.c:390-393`, `sInv_closeFull`): `Rle.Split.inv_close` and `Closing.closeBlock_spec`;
* closing the block at a flush or a finish, after `flush_RL` (`bzlib.c:384-388`,
  `sInv_closeFlush`): `Rle.Split.inv_flush`; at a finish this is the last block, and the stream is
  finished;
* the changes of mode of `BZ2_bzCompress` (`bzlib.c:428-438`, `bzlib.c:448`, `bzlib.c:459`,
  `sInv_setMode`).
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.Ops

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Split
  Bzip2.Proofs.Rle.SplitFacts Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Compress.StreamBits
  Bzip2.Proofs.StreamInvariance.BlockBits Bzip2.Proofs.StreamInvariance.Roundtrip.Inv
  Bzip2.Proofs.StreamInvariance.Closing

/-- Copying out `n` bytes of `zbits` moves them to the bytes reported. -/
theorem append_extract_drop (O : List UInt8) (z : ByteArray) (p n : Nat) :
    (O ++ (z.extract p (p + n)).data.toList) ++ z.data.toList.drop (p + n) =
      O ++ z.data.toList.drop p := by
  rw [List.append_assoc, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left, ← List.drop_drop, List.take_append_drop]

/-- Copying out `n` bytes of the closed block keeps the invariant, the bytes reported growing by
them. -/
theorem sInv_copyOut {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (n : Nat) (hn : n ≤ s.zbits.size - s.stateOutPos) :
    SInv wf lv { s with stateOutPos := s.stateOutPos + n } bs P
      (O ++ (s.zbits.extract s.stateOutPos (s.stateOutPos + n)).data.toList) fin := by
  have hpend : (O ++ (s.zbits.extract s.stateOutPos (s.stateOutPos + n)).data.toList) ++
      pend { s with stateOutPos := s.stateOutPos + n } = O ++ pend s :=
    append_extract_drop O s.zbits s.stateOutPos n
  by_cases hout : s.outputting = true
  · exact
    { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor, rle := h.rle
      drained := fun h' => by simp only at h'; rw [h'] at hout; simp at hout
      outPos := by simp only; have := h.outPos; omega
      blockNo := h.blockNo, first := h.first, crc := h.crc, flushing := h.flushing
      idle := h.idle
      bitsLive := fun hf => by rw [hpend]; exact h.bitsLive hf
      bitsFin := fun hf => by rw [hpend]; exact h.bitsFin hf }
  · have hz := (h.drained (by simpa using hout)).2
    have hn0 : n = 0 := by omega
    subst hn0
    have hnil : (s.zbits.extract s.stateOutPos s.stateOutPos).data.toList = [] := by simp
    simp only [Nat.add_zero, hnil, List.append_nil]
    exact h

/-- `prepare_new_block` once the closed block is all copied out, the stream not finished, keeps
the invariant: the block being filled was already the empty one with the run pending. -/
theorem sInv_prepare {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = true)
    (hdone : s.zbits.size ≤ s.stateOutPos) :
    SInv wf lv s.prepareNewBlock bs P O false := by
  have hpend : pend s = [] := List.drop_eq_nil_of_le (by rw [length_data]; exact hdone)
  have hcur : cur s.prepareNewBlock = cur s := by simp [cur, State.prepareNewBlock, hout]
  have hhdr : hdr lv s.prepareNewBlock = hdr lv s := by
    simp only [hdr, State.prepareNewBlock, hout]
    have := h.blockNo
    simp
    omega
  exact
    { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor
      rle := by rw [hcur]; exact h.rle
      drained := fun _ => ⟨rfl, rfl⟩
      outPos := Nat.le_refl _
      blockNo := by simp [State.prepareNewBlock]
      first := fun _ hb => absurd hb (by simp [State.prepareNewBlock]; have := h.blockNo; omega)
      crc := h.crc
      flushing := fun h' => by simp [State.prepareNewBlock] at h'
      idle := h.idle
      bitsLive := fun _ => by
        obtain ⟨hwf, hbits⟩ := h.bitsLive rfl
        refine ⟨hwf, ?_⟩
        rw [hhdr, ← hbits, hpend]
        rfl
      bitsFin := fun h' => by simp at h' }

/-- Setting the mode and `avail_in_expect` keeps the invariant when the control facts hold
after it. -/
theorem sInv_setMode {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    {fin : Bool} (h : SInv wf lv s bs P O fin) (m : Mode) (n : Nat)
    (hflush : s.outputting = true → s.rlEmpty = true → fin = false → m = .flushing ∧ n = 0)
    (hidle : m = .idle → fin = true)
    (hfin : fin = true → n = 0 ∧ (m = .finishing ∨ m = .idle)) :
    SInv wf lv { s with mode := m, availInExpect := n } bs P O fin :=
  { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor, rle := h.rle
    drained := h.drained, outPos := h.outPos, blockNo := h.blockNo, first := h.first
    crc := h.crc, flushing := hflush, idle := hidle, bitsLive := h.bitsLive
    bitsFin := fun hf => by
      obtain ⟨h1, h2, -, h4, -, h6⟩ := h.bitsFin hf
      exact ⟨h1, h2, (hfin hf).1, h4, (hfin hf).2, h6⟩ }

/-- The combined CRC of the blocks `bs` and then `b`. -/
theorem combinedCrc_append (bs : List Blocks.Block) (b : Blocks.Block) :
    combinedCrc (bs ++ [b]) = Crc.combine (combinedCrc bs) b.crc := by
  simp [combinedCrc, List.foldl_append]

/-- The header and the blocks so far, then what a closing appends (not the last). -/
theorem hdr_append (wf lv blockNo : Nat) (hb : 1 ≤ blockNo) (bs : List Blocks.Block)
    (hfirst : blockNo = 1 → bs = []) (blk : List Bool) (bs' : List Blocks.Block)
    (hbs' : bs'.flatMap (blockBitsW wf) = bs.flatMap (blockBitsW wf) ++ blk) :
    (if 1 < blockNo then headerBits lv else []) ++ bs.flatMap (blockBitsW wf) ++
        ((if blockNo = 1 then headerBits lv else []) ++ blk) =
      headerBits lv ++ bs'.flatMap (blockBitsW wf) := by
  rw [hbs']
  by_cases h1 : blockNo = 1
  · rw [hfirst h1, ite_eq_right (by omega), ite_eq_left h1]
    simp
  · rw [ite_eq_left (by omega), ite_eq_right h1]
    simp

/-- The bits that the bytes reported, the bytes still to copy out and the bit buffer hold
before a closing, while input is taken. -/
theorem bits_before {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = false) :
    Spec.Format.bits O ++ view s.bits =
      (if 1 < s.blockNo then headerBits lv else []) ++ bs.flatMap (blockBitsW wf) := by
  have hb := (h.bitsLive rfl).2
  have hpend : pend s = [] := by
    unfold pend
    rw [(h.drained hout).1, List.drop_zero]
    apply List.eq_nil_of_length_eq_zero
    rw [length_data]
    exact (h.drained hout).2
  rw [hpend, List.append_nil] at hb
  rw [hb, hdr]
  simp [hout]

/-- Closing a full block in `handle_compress` (`bzlib.c:390-393`), as under `BZ_RUN`: the block
joins the closed ones, the run pending stays, and its bits are written after the header (if it is
the first closing). -/
theorem sInv_closeFull {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = false)
    (hfull : Blocks.nblockMax lv ≤ s.rl.block.size) :
    SInv wf lv (s.compressBlock false) (bs ++ [s.rl.toBlock]) P O false := by
  have hmax : 0 < Blocks.nblockMax lv := by
    have := h.levelOk
    unfold Blocks.nblockMax
    omega
  have hcur : cur s = s.rl := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  obtain ⟨hinv, hfacts, hpendRun⟩ := hrle
  have hinv' : Inv (bs.toArray.push s.rl.toBlock, s.rl.next) P := inv_close _ _ _ hinv
  have hfacts' : Facts (Blocks.nblockMax lv) (bs.toArray.push s.rl.toBlock, s.rl.next) :=
    facts_close _ hmax _ _ hfull hfacts
  rw [List.push_toArray] at hinv' hfacts'
  have hmem : s.rl.toBlock ∈ (bs ++ [s.rl.toBlock]).toArray.toList := by simp
  have hgood : GoodW wf lv s.rl.toBlock :=
    goodW_of_blockOk wf lv h.levelOk _ (hfacts'.1 _ hmem) (hinv'.2.1 _ hmem)
  have hpos : 0 < s.rl.block.size := by omega
  obtain ⟨hwf, -⟩ := h.bitsLive rfl
  have hc := closeBlock_spec lv wf s.blockNo h.levelOk s.combinedCRC s.bits hwf s.rl false
    (fun _ => hgood)
  have hcl : Block.closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits s.rl false =
      Block.closeBlock lv wf s.blockNo s.combinedCRC s.bits s.rl false := by
    rw [h.level, h.workFactor]
  have hbefore := bits_before h hout
  have hrl : s.rlEmpty = false := by
    have hch := hpendRun hpos
    have hrun : RunOk s.rl := hinv.2.2
    unfold RunOk at hrun
    unfold State.rlEmpty
    cases hc' : s.rl.ch with
    | none => rw [hc'] at hch; simp at hch
    | some c =>
      rw [hc'] at hrun
      simp only [Option.isNone_some, Bool.false_or, beq_eq_false_iff_ne]
      omega
  unfold State.compressBlock
  rw [hcl]
  generalize Block.closeBlock lv wf s.blockNo s.combinedCRC s.bits s.rl false = c at hc
  obtain ⟨hcrc, hlive, -⟩ := hc
  obtain ⟨hwf', hbits'⟩ := hlive rfl
  dsimp only
  exact
    { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor
      rle := ⟨hinv', hfacts', fun h' => by simp [cur, Blocks.State.next] at h'⟩
      drained := fun h' => by simp at h'
      outPos := by simp only; rw [(h.drained hout).1]; omega
      blockNo := h.blockNo
      first := fun h' => by simp at h'
      crc := by rw [hcrc, ite_eq_left hpos, h.crc, combinedCrc_append]
      flushing := fun _ h' => by simp only [State.rlEmpty] at h' hrl; rw [h'] at hrl; simp at hrl
      idle := h.idle
      bitsLive := fun _ => by
        refine ⟨hwf', ?_⟩
        simp only [pend, hdr, true_or, ite_true]
        rw [(h.drained hout).1, List.drop_zero, Spec.Format.bits, List.flatMap_append,
          ← Spec.Format.bits, ← Spec.Format.bits, List.append_assoc, hbits', ← List.append_assoc,
          hbefore, appended, ite_eq_left hpos]
        simp only [Bool.false_eq_true, ite_false, List.append_nil]
        exact hdr_append wf lv s.blockNo h.blockNo bs (h.first hout) _ _ (by simp)
      bitsFin := fun h' => by simp at h' }

/-- The blocks a closing after `flush_RL` adds: the block with the run written to it, if it holds
bytes (`compress.c:604`). -/
def flushed (r : Blocks.State) : List Blocks.Block :=
  if 0 < (Blocks.addPairToBlock r).block.size then [(Blocks.addPairToBlock r).toBlock] else []

/-- The run-length stage after `flush_RL` and the closing: the closed blocks with the flushed one
decode to the input, and the block being filled is empty, with no run pending. -/
theorem rInv_flushed (lv : Nat) (bs : List Blocks.Block) (r : Blocks.State) (P : List UInt8)
    (h : RInv lv bs r P) :
    RInv lv (bs ++ flushed r) {} P ∧
      (0 < (Blocks.addPairToBlock r).block.size →
        BlockOk (Blocks.nblockMax lv) (Blocks.addPairToBlock r).toBlock ∧
        ¬ Spec.Rle1.Truncated (Blocks.addPairToBlock r).block.data.toList) := by
  obtain ⟨hinv, hfacts, -⟩ := h
  obtain ⟨hdec, htr⟩ := inv_flush _ P hinv
  have hrun : RunOk r := hinv.2.2
  obtain ⟨hcrc, hsz, hin, hlen⟩ := hfacts.2
  obtain ⟨hcrc', hsz', hin', hlen'⟩ := stateOk_addPair r hrun ⟨hcrc, hsz, hin⟩
  have hok : 0 < (Blocks.addPairToBlock r).block.size →
      BlockOk (Blocks.nblockMax lv) (Blocks.addPairToBlock r).toBlock := fun hpos =>
    ⟨by simp [Blocks.State.toBlock, hcrc'], hsz', hin', hpos,
      by simp only [Blocks.State.toBlock]; dsimp only at hlen; omega⟩
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, (facts_init _).2⟩, fun h' => by simp at h'⟩,
    fun hpos => ⟨hok hpos, htr⟩⟩
  · rw [← hdec]
    unfold flushed
    split
    · simp [pendingOf, Spec.Rle1.decodeRle1, Spec.Rle1.decState, Blocks.State.toBlock]
    · rename_i hpos
      have hnil : (Blocks.addPairToBlock r).block.data.toList = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [length_data]
        omega
      simp [hnil, pendingOf, Spec.Rle1.decodeRle1, Spec.Rle1.decState]
  · intro b hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hinv.2.1 b (by simpa using hb)
    · unfold flushed at hb
      split at hb
      · simp only [List.mem_singleton] at hb
        subst hb
        exact htr
      · simp at hb
  · exact inv_init.2.2
  · intro b hb
    simp only [List.mem_append] at hb
    rcases hb with hb | hb
    · exact hfacts.1 b (by simpa using hb)
    · unfold flushed at hb
      split at hb
      · rename_i hpos
        simp only [List.mem_singleton] at hb
        subst hb
        exact hok hpos
      · simp at hb

/-- The bits of the blocks a closing after `flush_RL` adds. -/
theorem flatMap_flushed (wf : Nat) (r : Blocks.State) :
    (flushed r).flatMap (blockBitsW wf) =
      if 0 < (Blocks.addPairToBlock r).block.size then
        blockBitsW wf (Blocks.addPairToBlock r).toBlock else [] := by
  unfold flushed
  split <;> simp

/-- The combined CRC after a closing after `flush_RL`. -/
theorem combinedCrc_flushed (bs : List Blocks.Block) (r : Blocks.State) :
    combinedCrc (bs ++ flushed r) =
      if 0 < (Blocks.addPairToBlock r).block.size then
        Crc.combine (combinedCrc bs) (Blocks.addPairToBlock r).toBlock.crc
      else combinedCrc bs := by
  unfold flushed
  split
  · exact combinedCrc_append _ _
  · simp

/-- Closing the block at a flush or a finish once all the input promised is taken
(`bzlib.c:384-388`): `flush_RL` writes the run pending to the block, which is closed, the last
one at a finish; then no run is pending, and at a finish the stream is finished. -/
theorem sInv_closeFlush {wf lv : Nat} {s : State} {bs : List Blocks.Block} {P O : List UInt8}
    (h : SInv wf lv s bs P O false) (hout : s.outputting = false) (hrun : s.mode ≠ .running)
    (hidle : s.mode ≠ .idle) (haie : s.availInExpect = 0) (isLast : Bool)
    (hlast : isLast = (s.mode == .finishing)) :
    SInv wf lv (s.flushRL.compressBlock isLast) (bs ++ flushed s.rl) P O isLast := by
  have hcur : cur s = s.rl := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  obtain ⟨hrle', hblock⟩ := rInv_flushed lv bs s.rl P hrle
  obtain ⟨hwf, -⟩ := h.bitsLive rfl
  have hbefore := bits_before h hout
  have hc := closeBlock_spec lv wf s.blockNo h.levelOk s.combinedCRC s.bits hwf
    { Blocks.addPairToBlock s.rl with ch := none, len := 0 } isLast
    (fun hpos => goodW_of_blockOk wf lv h.levelOk _ (hblock hpos).1 (hblock hpos).2)
  have hcl : Block.closeBlock s.level s.workFactor s.blockNo s.combinedCRC s.bits
      { Blocks.addPairToBlock s.rl with ch := none, len := 0 } isLast =
      Block.closeBlock lv wf s.blockNo s.combinedCRC s.bits
        { Blocks.addPairToBlock s.rl with ch := none, len := 0 } isLast := by
    rw [h.level, h.workFactor]
  have hcrc' : ∀ c : UInt32, c = (if 0 < (Blocks.addPairToBlock s.rl).block.size then
      Crc.combine s.combinedCRC (Blocks.addPairToBlock s.rl).toBlock.crc else s.combinedCRC) →
      c = combinedCrc (bs ++ flushed s.rl) := by
    intro c hc
    rw [hc, combinedCrc_flushed, h.crc]
  unfold State.compressBlock State.flushRL
  dsimp only
  rw [hcl]
  generalize Block.closeBlock lv wf s.blockNo s.combinedCRC s.bits
    { Blocks.addPairToBlock s.rl with ch := none, len := 0 } isLast = c at hc
  obtain ⟨hcrc, hlive, hfin⟩ := hc
  have hcrcEq := hcrc' _ hcrc
  have hpos0 : s.stateOutPos = 0 := (h.drained hout).1
  have hzb : ∀ z : ByteArray, Spec.Format.bits (O ++ z.data.toList.drop s.stateOutPos) =
      Spec.Format.bits O ++ Spec.Format.bits z.data.toList := by
    intro z
    rw [hpos0, List.drop_zero, Spec.Format.bits, List.flatMap_append]
    rfl
  have hmain : Spec.Format.bits O ++ view s.bits ++
      ((if s.blockNo = 1 then headerBits lv else []) ++
        (if 0 < (Blocks.addPairToBlock s.rl).block.size then
          blockBitsW wf (Blocks.addPairToBlock s.rl).toBlock else [])) =
      headerBits lv ++ (bs ++ flushed s.rl).flatMap (blockBitsW wf) := by
    rw [hbefore]
    exact hdr_append wf lv s.blockNo h.blockNo bs (h.first hout) _ _
      (by rw [List.flatMap_append, flatMap_flushed])
  exact
    { level := h.level, levelOk := h.levelOk, workFactor := h.workFactor
      rle := hrle'
      drained := fun h' => by simp at h'
      outPos := by simp only; rw [hpos0]; omega
      blockNo := h.blockNo
      first := fun h' => by simp at h'
      crc := hcrcEq
      flushing := fun _ _ hf => by
        refine ⟨?_, haie⟩
        rw [hf] at hlast
        cases hm : s.mode with
        | running => exact absurd hm hrun
        | idle => exact absurd hm hidle
        | flushing => rfl
        | finishing => rw [hm] at hlast; exact absurd hlast (by decide)
      idle := fun h' => absurd h' hidle
      bitsLive := fun hf => by
        obtain ⟨hwf', hbits'⟩ := hlive hf
        refine ⟨hwf', ?_⟩
        simp only [pend, hdr, true_or, ite_true]
        rw [hzb, List.append_assoc, hbits', ← List.append_assoc, appended]
        have e := hmain
        simp only [List.append_assoc, Bool.false_eq_true, ite_false, List.append_nil] at e ⊢
        exact e
      bitsFin := fun hf => by
        obtain ⟨hbits0, pad, hpad, hbits'⟩ := hfin hf
        refine ⟨hbits0, rfl, haie, rfl, ?_, pad, hpad, ?_⟩
        · left
          rw [hf] at hlast
          cases hm : s.mode with
          | finishing => rfl
          | _ => rw [hm] at hlast; exact absurd hlast (by decide)
        · simp only [pend]
          rw [hzb, hbits', appended, ite_eq_left (rfl : true = true), streamBitsW, ← hcrcEq]
          have e := congrArg
            (· ++ (trailerMagic ++ Huffman.Tables.written 32 c.combinedCRC.toNat) ++
              List.replicate pad false) hmain
          simp only [List.append_assoc] at e ⊢
          exact e }

end Bzip2.Proofs.StreamInvariance.Roundtrip.Ops
