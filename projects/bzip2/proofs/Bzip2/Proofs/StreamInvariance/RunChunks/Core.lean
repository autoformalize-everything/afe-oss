import Bzip2.Proofs.StreamInvariance.RunChunks.Close

/-!
# Stream invariance, `BZ_RUN` then `BZ_FINISH`: what the compressor's state holds

`Inv level s P O` says what the state `s` of the resumable compressor holds after it has
consumed the bytes `P` and handed out the bytes `O`, as long as the last block is not closed:
the blocks it closed are those of the eager loop over `P` (`Eager.efold`), the block being filled
(or, while a closed block is copied out, the one closed last) is the eager loop's, and the bytes
handed out, then the closed block's bytes not handed out yet (`pending`), then the bit buffer
are the one-shot writer after the header and the closed blocks (`Close.Emits`).

Each part of `handle_compress` (`bzlib.c:360-403`) keeps it: copying out
(`copy_output_until_stop`, `bzlib.c:334-356`; `core_copyOut`), `prepare_new_block`
(`bzlib.c:116-126`; `core_prepare`), taking input into a block that does not get full
(`core_noClose`) or that gets full and is closed (`bzlib.c:390-393`; `core_closeMid`), while the
stream runs under `BZ_RUN` (`bzlib.c:423-425`). The last closing, `flush_RL` then
`BZ2_compressBlock` with `isLast` (`bzlib.c:385-387`), hands out the rest of
`Compress.Stream.compress` (`core_last`).
-/

namespace Bzip2.Proofs.StreamInvariance.RunChunks.Core

open Bzip2.Oracle Bzip2.Oracle.BitIO Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Compress.Writer
  Bzip2.Proofs.StreamInvariance.RunChunks.Writer Bzip2.Proofs.StreamInvariance.RunChunks.Eager
  Bzip2.Proofs.StreamInvariance.RunChunks.Close
open Bzip2.Oracle.Compress.Blocks (Block addCharToBlock addPairToBlock nblockMax)
open Bzip2.Proofs.Compress.StreamBits (combinedCrc streamWriter)

/-- The bytes of the closed block not handed out yet (`s->zbits[state_out_pos .. numZ-1]`). -/
def pending (s : State) : ByteArray := s.zbits.extract s.stateOutPos s.zbits.size

/-- The blocks the eager loop closes over the bytes `P`. -/
abbrev blocks (level : Nat) (P : List UInt8) : List Block :=
  (efold (nblockMax level) P).1.toList

/-- The block the eager loop fills after the bytes `P`, with the run pending. -/
abbrev filling (level : Nat) (P : List UInt8) : Compress.Blocks.State :=
  (efold (nblockMax level) P).2

/-- The state `s` of a stream of level `level` and work factor 30 that has consumed `P` and
handed out `O`, before its last closing. -/
structure Inv (level : Nat) (s : State) (P : List UInt8) (O : ByteArray) : Prop where
  /-- The level is one of the library's (`bzlib.c:159-161`). -/
  levelOk : 1 ≤ level ∧ level ≤ 9
  /-- `s->blockSize100k`. -/
  levelEq : s.level = level
  /-- `s->workFactor`: 0 was replaced by 30 (`bzlib.c:164`). -/
  wfEq : s.workFactor = 30
  /-- The bit buffer is well formed. -/
  wf : WF s.bits
  /-- `state_out_pos ≤ numZ`. -/
  outPos : s.stateOutPos ≤ s.zbits.size
  /-- The combined CRC is that of the closed blocks. -/
  crc : s.combinedCRC = combinedCrc (blocks level P)
  /-- What is handed out, then what is pending, then the bit buffer: the one-shot writer. -/
  emits : Emits level (blocks level P) (O ++ pending s) s.bits
  /-- While a closed block is copied out: it is the last block closed, and the eager loop goes
  on with its pending run. -/
  out : s.outputting = true → filling level P = s.rl.next ∧
    s.blockNo = (blocks level P).length ∧ blocks level P ≠ []
  /-- While input is taken: the block is the eager loop's, not full, and nothing is pending. -/
  inp : s.outputting = false → filling level P = s.rl ∧ s.rl.block.size < nblockMax level ∧
    s.blockNo = (blocks level P).length + 1 ∧ s.zbits = .empty ∧ s.stateOutPos = 0

/-- The largest block is not empty. -/
theorem nblockMax_pos (level : Nat) (hl : 1 ≤ level) : 0 < nblockMax level := by
  unfold nblockMax
  omega

/-- The state after `BZ2_bzCompressInit` (`bzlib.c:189-209`). -/
theorem core_init (level : Nat) (hl : 1 ≤ level ∧ level ≤ 9) :
    Inv level ({ level, workFactor := 30 } : State) [] .empty where
  levelOk := hl
  levelEq := rfl
  wfEq := rfl
  wf := wf_empty
  outPos := Nat.le_refl _
  crc := rfl
  emits := ⟨fun _ => ⟨rfl, by simp [pending]⟩, fun h => absurd rfl h⟩
  out := fun h => absurd h Bool.false_ne_true
  inp := fun _ => ⟨rfl, nblockMax_pos level hl.1, rfl, rfl, rfl⟩

/-- `Core` does not look at the mode nor at `avail_in_expect`. -/
theorem Inv.mode {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (m : Mode) (a : Nat) :
    Inv level { s with mode := m, availInExpect := a } P O :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩

/-- While a closed block is copied out, a run is pending: `isempty_RL` is false
(`bzlib.c:139-144`). -/
theorem Inv.rlEmpty {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = true) : s.rlEmpty = false := by
  obtain ⟨h1, -, h3⟩ := h.out ho
  have hP : P ≠ [] := ne_nil_of_efold _ P h3
  obtain ⟨hc, hl⟩ := efold_pending (nblockMax level) P hP
  rw [show (efold (nblockMax level) P).2 = s.rl.next from h1] at hc hl
  simp only [State.rlEmpty, Bool.or_eq_false_iff]
  simp only [Compress.Blocks.State.next] at hc hl
  refine ⟨?_, by simpa using hl⟩
  cases hch : s.rl.ch <;> simp_all

/-- `copy_output_until_stop` (`bzlib.c:334-356`) hands out `n` more bytes of the closed
block. -/
theorem core_copyOut {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = true) (n : Nat)
    (hn : n ≤ s.zbits.size - s.stateOutPos) :
    Inv level { s with stateOutPos := s.stateOutPos + n } P
      (O ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n)) := by
  have hp : O ++ s.zbits.extract s.stateOutPos (s.stateOutPos + n) ++
      pending { s with stateOutPos := s.stateOutPos + n } = O ++ pending s := by
    have h5 := h.outPos
    simp only [pending, ByteArray.append_assoc, ByteArray.extract_append_extract]
    congr 2
    · omega
    · omega
  refine ⟨h.1, h.2, h.3, h.4, by simp only; have := h.outPos; omega, h.6, ?_, h.8, ?_⟩
  · rw [hp]
    exact h.emits
  · intro h'
    exact absurd ho (by simp only at h'; simp [h'])

/-- `prepare_new_block` (`bzlib.c:116-126`) after the closed block is all handed out: input is
taken again, into an empty block. -/
theorem core_prepare {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = true) (hall : s.zbits.size ≤ s.stateOutPos) :
    Inv level s.prepareNewBlock P O := by
  have hp : pending s = .empty := by
    simp only [pending, ByteArray.extract_eq_empty_iff]
    omega
  obtain ⟨h1, h2, -⟩ := h.out ho
  refine ⟨h.1, h.2, h.3, h.4, by simp [State.prepareNewBlock], h.6, ?_, fun h' => ?_, ?_⟩
  · have he := h.emits
    rw [hp] at he
    simpa [State.prepareNewBlock, pending] using he
  · simp [State.prepareNewBlock] at h'
  · intro _
    refine ⟨h1, ?_, ?_, rfl, rfl⟩
    · simp only [State.prepareNewBlock, Compress.Blocks.State.next]
      exact nblockMax_pos level h.levelOk.1
    · simp only [State.prepareNewBlock]
      omega

/-- The eager loop over bytes added to a block that does not get full until the last of them. -/
theorem efold_run {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = false) (cs : List UInt8)
    (hk : ∀ k < cs.length, ((cs.take k).foldl addCharToBlock s.rl).block.size < nblockMax level) :
    efold (nblockMax level) (P ++ cs) =
      if (cs.foldl addCharToBlock s.rl).block.size ≥ nblockMax level then
        ((efold (nblockMax level) P).1.push (cs.foldl addCharToBlock s.rl).toBlock,
          (cs.foldl addCharToBlock s.rl).next)
      else ((efold (nblockMax level) P).1, cs.foldl addCharToBlock s.rl) := by
  obtain ⟨h1, h2, -⟩ := h.inp ho
  rw [efold_append, show efold (nblockMax level) P =
    ((efold (nblockMax level) P).1, s.rl) from Prod.ext rfl h1]
  exact foldl_estep_run _ cs _ s.rl h2 hk

/-- Bytes taken into a block that is not full after them (`bzlib.c:296-307`). -/
theorem core_noClose {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = false) (cs : List UInt8)
    (hk : ∀ k < cs.length, ((cs.take k).foldl addCharToBlock s.rl).block.size < nblockMax level)
    (hnot : (cs.foldl addCharToBlock s.rl).block.size < nblockMax level) :
    Inv level { s with rl := cs.foldl addCharToBlock s.rl } (P ++ cs) O := by
  have he := efold_run h ho cs hk
  rw [ite_eq_right (by omega)] at he
  have hb : blocks level (P ++ cs) = blocks level P := by simp only [blocks, he]
  obtain ⟨-, -, h3, h4, h5⟩ := h.inp ho
  refine ⟨h.1, h.2, h.3, h.4, h.5, by rw [hb]; exact h.6, by rw [hb]; exact h.7,
    fun h' => absurd h' (by simp only; simp [ho]), fun _ => ⟨by simp only [filling, he], hnot,
      by rw [hb]; exact h3, h4, h5⟩⟩

/-- Bytes taken into a block that gets full with the last of them, which `BZ_RUN` then closes
without the pending run (`bzlib.c:390-393`). -/
theorem core_closeMid {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = false) (cs : List UInt8)
    (hk : ∀ k < cs.length, ((cs.take k).foldl addCharToBlock s.rl).block.size < nblockMax level)
    (hfull : nblockMax level ≤ (cs.foldl addCharToBlock s.rl).block.size) :
    Inv level ({ s with rl := cs.foldl addCharToBlock s.rl }.compressBlock false) (P ++ cs) O ∧
      ({ s with rl := cs.foldl addCharToBlock s.rl }.compressBlock false).outputting = true := by
  have he := efold_run h ho cs hk
  rw [ite_eq_left hfull] at he
  set r := cs.foldl addCharToBlock s.rl with hr
  have hb : blocks level (P ++ cs) = blocks level P ++ [r.toBlock] := by
    simp only [blocks, he, Array.toList_push]
  obtain ⟨-, -, h3, h4, h5⟩ := h.inp ho
  have hpos : 0 < r.block.size := Nat.lt_of_lt_of_le (nblockMax_pos level h.levelOk.1) hfull
  have hmem : r.toBlock ∈ Compress.Blocks.split level ⟨⟨P ++ cs⟩⟩ := by
    apply mem_split_of_mem_efold level h.levelOk.1
    show r.toBlock ∈ (efold (nblockMax level) (P ++ cs)).1
    rw [he]
    exact Array.mem_push_self
  have hgood := good_of_mem_split level h.levelOk _ _ hmem
  have hE : Emits level (blocks level P) O s.bits := by
    have := h.emits
    simpa [pending, h4, h5] using this
  obtain ⟨c1, c2, c3⟩ := closeBlock_mid level (blocks level P) O s.bits h.wf hE r hpos hgood
  set c := Block.closeBlock level 30 ((blocks level P).length + 1)
    (combinedCrc (blocks level P)) s.bits r false with hc
  have hcl : ({ s with rl := r }.compressBlock false) =
      { s with rl := r, zbits := c.zbits, bits := c.bits, combinedCRC := c.combinedCRC,
               outputting := true } := by
    simp only [State.compressBlock, h.levelEq, h.wfEq, h3, h.crc, hc]
  rw [hcl]
  refine ⟨⟨h.1, h.2, h.3, c2, by simp [h5], by rw [hb]; exact c1, ?_, fun _ => ?_,
    fun h' => absurd h' (by simp)⟩, rfl⟩
  · rw [hb]
    refine ⟨fun h' => absurd h' (by simp), fun _ => ?_⟩
    simpa [pending, h5] using c3
  · refine ⟨by simp only [filling, he], ?_, by rw [hb]; simp⟩
    simp only [hb, List.length_append, List.length_singleton]
    exact h3

/-- `flush_RL` (`bzlib.c:252-256`) then the last `BZ2_compressBlock` (`bzlib.c:385-387`): all
handed out is `Compress.Stream.compress` of the bytes consumed, and no run is pending. -/
theorem core_last {level : Nat} {s : State} {P : List UInt8} {O : ByteArray}
    (h : Inv level s P O) (ho : s.outputting = false) :
    (s.flushRL.compressBlock true).outputting = true ∧
      (s.flushRL.compressBlock true).rlEmpty = true ∧
      (s.flushRL.compressBlock true).stateOutPos = 0 ∧
      O ++ (s.flushRL.compressBlock true).zbits = Compress.Stream.compress level ⟨⟨P⟩⟩ := by
  obtain ⟨h1, -, h3, h4, h5⟩ := h.inp ho
  refine ⟨rfl, by simp [State.compressBlock, State.flushRL, State.rlEmpty], h5, ?_⟩
  have hE : Emits level (blocks level P) O s.bits := by
    have := h.emits
    simpa [pending, h4, h5] using this
  set rl' : Compress.Blocks.State := { addPairToBlock s.rl with ch := none, len := 0 }
  have hsplit : (Compress.Blocks.split level ⟨⟨P⟩⟩).toList = blocks level P ++
      (if 0 < rl'.block.size then [rl'.toBlock] else []) := by
    rw [split_efold level h.levelOk.1, flushLast_toList]
    simp only [blocks, rl']
    rw [show (efold (nblockMax level) P).2 = s.rl from h1]
    rfl
  have hgood : 0 < rl'.block.size → Compress.Block.Good level rl'.toBlock := by
    intro hn
    apply good_of_mem_split level h.levelOk ⟨⟨P⟩⟩
    rw [← Array.mem_toList_iff, hsplit, ite_eq_left hn]
    simp
  have hl := closeBlock_last level (blocks level P) O s.bits h.wf hE rl' hgood
  rw [Bzip2.Proofs.Compress.StreamBits.compress_eq, hsplit, ← hl]
  simp only [State.compressBlock, State.flushRL, h.levelEq, h.wfEq, h3, h.crc, rl']

end Bzip2.Proofs.StreamInvariance.RunChunks.Core
