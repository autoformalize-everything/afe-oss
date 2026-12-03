import Bzip2.Oracle.Stream.Compress
import Bzip2.Oracle.Decompress
import Bzip2.Proofs.StreamInvariance.Closing

/-!
# Stream invariance, roundtrip: the invariant of the resumable compressor

What holds of the state of `Bzip2.Oracle.Stream.Compress` between and inside the calls, given
three ghost values: the blocks closed so far that hold bytes (`bs`), the input consumed (`P`)
and the bytes reported (`O`), and whether the last block has been closed (`fin`).

* The run-length stage (`RInv`): the closed blocks, the block being filled and the run pending
  are those of `Blocks.split` (`Rle.Split.Inv`, `Rle.SplitFacts.Facts`) for the input consumed.
  While a closed block is copied out (`s->state` is `BZ_S_OUTPUT`) the block being filled is the
  empty one `prepare_new_block` (`bzlib.c:116-126`) will make, with the run pending (`cur`).
* The bits (`SInv.bitsLive`, `SInv.bitsFin`): the bytes reported, then those of `zbits` still to
  be copied out (`pend`), then the bits the bit buffer keeps are the header (once a block has
  been closed, `hdr`) and the bits of the closed blocks; after the last block, the bytes are the
  whole stream with its padding (`BlockBits.streamBitsW`).
* The control: a closing that leaves no run pending is a flush (`flush_RL`, `bzlib.c:385`), so
  while its block is copied out the stream is flushing or finishing (`SInv.flushing`).

`decompressStream_of_fin` is the end: a finished stream whose bytes are all reported
decompresses to the input consumed.
-/

namespace Bzip2.Proofs.StreamInvariance.Roundtrip.Inv

open Bzip2.Oracle Bzip2.Oracle.Compress Bzip2.Oracle.Stream.Compress Bzip2.Proofs.Rle.Split
  Bzip2.Proofs.Rle.SplitFacts Bzip2.Proofs.Compress.Writer Bzip2.Proofs.Compress.StreamBits
  Bzip2.Proofs.StreamInvariance.BlockBits

/-- The block being filled: the state's own while input is taken, and while a closed block is
copied out the empty block that comes next, with the run pending. -/
def cur (s : State) : Blocks.State := if s.outputting then s.rl.next else s.rl

/-- The bytes of `zbits` not copied out yet. -/
def pend (s : State) : List UInt8 := s.zbits.data.toList.drop s.stateOutPos

/-- The header bits written so far: those of the header once a block has been closed. -/
def hdr (lv : Nat) (s : State) : List Bool :=
  if s.outputting = true ∨ 1 < s.blockNo then headerBits lv else []

/-- The run-length invariant of `Blocks.split` for the closed blocks `bs`, the block being filled
`r` and the input `P`, with the facts of the closed blocks, and: a block that holds bytes has a
run pending. -/
def RInv (lv : Nat) (bs : List Blocks.Block) (r : Blocks.State) (P : List UInt8) : Prop :=
  Inv (bs.toArray, r) P ∧ Facts (Blocks.nblockMax lv) (bs.toArray, r) ∧
    (0 < r.block.size → r.ch.isSome)

/-- The invariant of the resumable compressor of level `lv` and work factor `wf` (after the
replacement of 0, `bzlib.c:164`), for the closed blocks `bs`, the input consumed `P`, the bytes
reported `O` and whether the last block has been closed (`fin`). -/
structure SInv (wf lv : Nat) (s : State) (bs : List Blocks.Block) (P O : List UInt8)
    (fin : Bool) : Prop where
  /-- The level. -/
  level : s.level = lv
  /-- The level is one of the library's. -/
  levelOk : 1 ≤ lv ∧ lv ≤ 9
  /-- The work factor. -/
  workFactor : s.workFactor = wf
  /-- The run-length stage. -/
  rle : RInv lv bs (cur s) P
  /-- While input is taken, there is nothing to copy out. -/
  drained : s.outputting = false → s.stateOutPos = 0 ∧ s.zbits.size = 0
  /-- What is copied out is in `zbits`. -/
  outPos : s.stateOutPos ≤ s.zbits.size
  /-- Block numbers count from 1. -/
  blockNo : 1 ≤ s.blockNo
  /-- Before the first closing no block has been closed. -/
  first : s.outputting = false → s.blockNo = 1 → bs = []
  /-- The combined CRC is that of the closed blocks. -/
  crc : s.combinedCRC = combinedCrc bs
  /-- A closed block copied out with no run pending was closed by a flush that is not done. -/
  flushing : s.outputting = true → s.rlEmpty = true → fin = false →
    s.mode = .flushing ∧ s.availInExpect = 0
  /-- An idle stream has ended. -/
  idle : s.mode = .idle → fin = true
  /-- Before the last block: the bits written so far, with the bit buffer well formed. -/
  bitsLive : fin = false → WF s.bits ∧
    Spec.Format.bits (O ++ pend s) ++ view s.bits = hdr lv s ++ bs.flatMap (blockBitsW wf)
  /-- After the last block: the whole stream, padded, and nothing else to do. -/
  bitsFin : fin = true → s.bits = {} ∧ s.outputting = true ∧ s.availInExpect = 0 ∧
    s.rlEmpty = true ∧ (s.mode = .finishing ∨ s.mode = .idle) ∧
    ∃ pad, pad < 8 ∧
      Spec.Format.bits (O ++ pend s) = streamBitsW wf lv bs ++ List.replicate pad false

/-- The derived `==` of modes is equality. -/
theorem mode_beq (a b : Mode) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- The derived `!=` of modes is disequality. -/
theorem mode_bne (a b : Mode) : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- `Blocks.State.next` keeps the run pending. -/
theorem next_ch (r : Blocks.State) : r.next.ch = r.ch ∧ r.next.len = r.len := ⟨rfl, rfl⟩

/-- `rlEmpty` is about the run pending of `cur`. -/
theorem rlEmpty_eq (s : State) : s.rlEmpty = ((cur s).ch.isNone || (cur s).len == 0) := by
  unfold cur State.rlEmpty
  split <;> rfl

/-- The state Init makes satisfies the invariant, with nothing closed, consumed or reported. -/
theorem sInv_init (lv wf : Nat) (hl : 1 ≤ lv ∧ lv ≤ 9) :
    SInv wf lv { level := lv, workFactor := wf } [] [] [] false where
  level := rfl
  levelOk := hl
  workFactor := rfl
  rle := ⟨inv_init, facts_init _, fun h => by simp [cur] at h⟩
  first := fun _ _ => rfl
  drained := fun _ => ⟨rfl, rfl⟩
  outPos := Nat.le_refl _
  blockNo := Nat.le_refl _
  crc := rfl
  flushing := fun h => by simp at h
  idle := fun h => by simp at h
  bitsLive := fun _ => ⟨wf_empty, by simp [pend, hdr, Spec.Format.bits]; rfl⟩
  bitsFin := fun h => by simp at h

/-- The bytes a finished run-length state decodes to: with an empty block and no run pending,
the closed blocks decode to the input. -/
theorem flatten_of_fin (lv : Nat) (bs : List Blocks.Block) (r : Blocks.State) (P : List UInt8)
    (h : RInv lv bs r P) (hblock : r.block.size = 0) (hrl : (r.ch.isNone || r.len == 0) = true) :
    (bs.map fun b => Spec.Rle1.decodeRle1 b.data.data.toList).flatten = P := by
  have hdec := h.1.1
  have hnil : r.block.data.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [length_data]
    exact hblock
  have hpend : pendingOf r = [] := by
    unfold pendingOf
    split
    · rfl
    · rename_i c hc
      rw [hc] at hrl
      simp only [Option.isNone_some, Bool.false_or, beq_iff_eq] at hrl
      rw [hrl, List.replicate_zero]
  rw [hnil, hpend] at hdec
  simpa [Spec.Rle1.decodeRle1, Spec.Rle1.decState] using hdec

/-- Every closed block is good for the work factor: what the run-length stage gives each block
(`Rle.SplitFacts.BlockOk`, not cut off after four equal bytes) is what the block lemmas ask. -/
theorem goodW_of_rInv (wf lv : Nat) (hl : 1 ≤ lv ∧ lv ≤ 9) (bs : List Blocks.Block)
    (r : Blocks.State) (P : List UInt8) (h : RInv lv bs r P) :
    ∀ b ∈ bs, GoodW wf lv b := by
  intro b hb
  have hb' : b ∈ (bs.toArray, r).1.toList := by simpa using hb
  exact goodW_of_blockOk wf lv hl b (h.2.1.1 b hb') (h.1.2.1 b hb')

/-- The end: when the last block has been closed and all its bytes reported, the bytes reported
decompress to the input consumed, and are all of one stream. -/
theorem decompressStream_of_fin (wf lv : Nat) (s : State) (bs : List Blocks.Block)
    (P O : List UInt8) (h : SInv wf lv s bs P O true) (hpend : pend s = []) :
    decompressStream (ByteArray.mk O.toArray) = .ok (ByteArray.mk P.toArray, O.length) := by
  obtain ⟨-, hout, -, hrl, -, pad, hpad, hbits⟩ := h.bitsFin rfl
  rw [hpend, List.append_nil] at hbits
  have hcur : cur s = s.rl.next := by simp [cur, hout]
  have hrle := h.rle
  rw [hcur] at hrle
  have hflat := flatten_of_fin lv bs s.rl.next P hrle rfl (by
    rw [rlEmpty_eq, hcur] at hrl
    exact hrl)
  have hdec := decompressStream_stream wf lv h.levelOk bs
    (goodW_of_rInv wf lv h.levelOk bs _ P hrle) (ByteArray.mk O.toArray) pad hpad
    (by simpa using hbits)
  rw [hdec, hflat]
  simp [ByteArray.size]

end Bzip2.Proofs.StreamInvariance.Roundtrip.Inv
